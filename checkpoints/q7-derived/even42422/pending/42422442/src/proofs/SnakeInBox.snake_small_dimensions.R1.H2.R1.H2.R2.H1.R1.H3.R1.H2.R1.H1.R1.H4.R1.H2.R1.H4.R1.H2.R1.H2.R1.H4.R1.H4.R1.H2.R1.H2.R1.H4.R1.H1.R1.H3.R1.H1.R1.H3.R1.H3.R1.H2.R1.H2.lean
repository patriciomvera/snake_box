import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s9508 : Store4 := (node (node (node (node (node (lf 1106053) (lf 1990819) (lf 1106053) (lf 1106053)) (node (lf 963870385950048390) (lf 3342697) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11611177100) (lf 819749694476828716) (lf 11611177100) (lf 11611177100)) (node (lf 175926223028284) (lf 1605700) (lf 175926223028284) (lf 175926223028284))) (node (node (lf 7231862348606289805445) (lf 2023543) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466531) (lf 10939269136) (lf 1466531) (lf 1466531)) (node (lf 12148170901) (lf 963869282075672628) (lf 12148170901) (lf 12148170901)) (lf 4899528713)) (node (node (lf 13624270987) (lf 3424537) (lf 13624270987) (lf 13624270987)) (node (lf 127005875314855) (lf 5637767235) (lf 127005875314855) (lf 127005875314855)) (node (lf 1515577) (lf 6443073600) (lf 1515577) (lf 1515577)) (lf 1531270608053633044)) (node (node (lf 149534722342924) (lf 3522881) (lf 149534722342924) (lf 149534722342924)) (node (lf 101166412513416) (lf 6443139088) (lf 101166412513416) (lf 101166412513416)) (node (lf 1564843) (lf 91268860657676) (lf 1564843) (lf 1564843)) (lf 6510321741))) (node (node (node (lf 1597573) (lf 16577781959) (lf 1597573) (lf 1597573)) (node (lf 153935386165256) (lf 3449251) (lf 153935386165256) (lf 153935386165256)) (node (lf 104465350082702) (lf 963864884029161516) (lf 104465350082702) (lf 104465350082702)) (node (lf 614467) (lf 135252279214136) (lf 614467) (lf 614467))) (node (node (lf 13355786375) (lf 135805928259798) (lf 13355786375) (lf 13355786375)) (node (lf 95119098552453) (lf 92369916002344) (lf 95119098552453) (lf 95119098552453)) (node (lf 828761849185206420) (lf 100060390490166) (lf 828761849185206420) (lf 828761849185206420)) (lf 5167947789)) (node (node (lf 11610988683) (lf 3457325) (lf 11610988683) (lf 11610988683)) (node (lf 8486285992611741450374) (lf 94564442800144) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362543157) (lf 6443073608) (lf 4362543157) (lf 4362543157)) (lf 135804116066455)) (node (node (lf 1220629) (lf 3424599) (lf 1220629) (lf 1220629)) (node (lf 11745468587) (lf 810740296198815784) (lf 11745468587) (lf 11745468587)) (node (lf 4362575917) (lf 91268994875406) (lf 4362575917) (lf 4362575917)) (lf 778327))) (node (node (node (lf 1335435) (lf 24159780904) (lf 1335435) (lf 1335435)) (node (lf 1237135) (lf 3416479) (lf 1237135) (lf 1237135)) (node (lf 12148170899) (lf 819750793988456494) (lf 12148170899) (lf 12148170899)) (lf 1663171)) (node (node (lf 4899086345) (lf 974905) (lf 4899086345) (lf 4899086345)) (node (lf 8412490009117514285188) (lf 98962489499700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 93696104730989123407757334) (lf 100062001102902) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 13624729743)) (node (node (lf 11745222795) (lf 3424567) (lf 11745222795) (lf 11745222795)) (node (lf 22542605918217) (lf 100059853537296) (lf 22542605918217) (lf 22542605918217)) (node (lf 101717107974313) (lf 90169080578056) (lf 101717107974313) (lf 101717107974313)) (lf 135254360244374)) (node (node (lf 98966046916740) (lf 3440993) (lf 98966046916740) (lf 98966046916740)) (node (lf 15772016811) (lf 92364614402088) (lf 15772016811) (lf 15772016811)) (node (lf 532543) (lf 1228822) (lf 532543) (lf 532543)) (lf 23623114844))) (node (node (node (lf 9463472261) (lf 1990835) (lf 9463472261) (lf 9463472261)) (node (lf 303139) (lf 3506559) (lf 303139) (lf 303139)) (node (lf 1482805) (lf 95663954591790) (lf 1482805) (lf 1482805)) (lf 15503909063)) (node (node (lf 11275411590) (lf 3547567) (lf 11275411590) (lf 11275411590)) (node (lf 100617059377319) (lf 10939433024) (lf 100617059377319) (lf 100617059377319)) (node (lf 7010591510958326464662) (lf 117653516124224) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16309215443)) (node (node (lf 1171591) (lf 3408193) (lf 1171591) (lf 1171591)) (node (lf 3825541129) (lf 6442975248) (lf 3825541129) (lf 3825541129)) (node (lf 516157) (lf 101164197019656) (lf 516157) (lf 516157)) (lf 1558297154291384394)) (node (node (lf 118209782145171) (lf 3539297) (lf 118209782145171) (lf 118209782145171)) (node (lf 95119232770189) (lf 963862685677174824) (lf 95119232770189) (lf 95119232770189)) (node (lf 1564855) (lf 101166210285606) (lf 1564855) (lf 1564855)) (lf 1876131)))) (node (node (node (node (lf 1138821) (lf 8929278100447367282850) (lf 1138821) (lf 1138821)) (node (lf 1543675913) (lf 3482023) (lf 1543675913) (lf 1543675913)) (node (lf 11142112669538808283150) (lf 819749695282135084) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 175926223028280) (lf 1622086) (lf 175926223028280) (lf 175926223028280))) (node (node (lf 1543577607) (lf 974935) (lf 1543577607) (lf 1543577607)) (node (lf 1351717) (lf 10939531280) (lf 1351717) (lf 1351717)) (node (lf 12416622757) (lf 98962489475124) (lf 12416622757) (lf 12416622757)) (lf 4899512329)) (node (node (lf 909820592747806859) (lf 3195173) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 127005875364007) (lf 6443073603) (lf 127005875364007) (lf 127005875364007)) (node (lf 3825655849) (lf 117653516222528) (lf 3825655849) (lf 3825655849)) (lf 1531274456545656852)) (node (node (lf 149534722342920) (lf 3391829) (lf 149534722342920) (lf 149534722342920)) (node (lf 101166412497032) (lf 117654187327504) (lf 101166412497032) (lf 101166412497032)) (node (lf 1466539) (lf 101164465455116) (lf 1466539) (lf 1466539)) (lf 6241820749))) (node (node (node (lf 1138823) (lf 16577781927) (lf 1138823) (lf 1138823)) (node (lf 153935386148872) (lf 3473785) (lf 153935386148872) (lf 153935386148872)) (node (lf 104465350049934) (lf 94564442964012) (lf 104465350049934) (lf 104465350049934)) (node (lf 680003) (lf 108864805060676) (lf 680003) (lf 680003))) (node (node (lf 13356032135) (lf 135805928259766) (lf 13356032135) (lf 13356032135)) (node (lf 99517145063557) (lf 92369916100648) (lf 99517145063557) (lf 99517145063557)) (node (lf 65424633159703) (lf 100060658925622) (lf 65424633159703) (lf 65424633159703)) (lf 1663175)) (node (node (lf 11610988677) (lf 3359023) (lf 11610988677) (lf 11610988677)) (node (lf 8486322024707295297670) (lf 95661806960656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 466997) (lf 117654187327560) (lf 466997) (lf 466997)) (lf 135254360342726)) (node (node (lf 5704687637) (lf 3391835) (lf 5704687637) (lf 5704687637)) (node (lf 11611234443) (lf 819747495453573160) (lf 11611234443) (lf 11611234443)) (node (lf 1564735) (lf 101164599672846) (lf 1564735) (lf 1564735)) (lf 193520556818524))) (node (node (node (lf 7158066364012550996100) (lf 15772237994) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564823) (lf 3359103) (lf 1564823) (lf 1564823)) (node (lf 12282388627) (lf 819750796135940142) (lf 12282388627) (lf 12282388627)) (lf 1728707)) (node (node (lf 79791760605864921497911300) (lf 25233899576) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526040113556504708) (lf 100059853537315) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 135802102669491) (lf 100062001168438) (lf 135802102669491) (lf 135802102669491)) (lf 13557612686)) (node (node (lf 1171595) (lf 3391803) (lf 1171595) (lf 1171595)) (node (lf 2751782949) (lf 100062001020944) (lf 2751782949) (lf 2751782949)) (node (lf 12416630964) (lf 91268592222216) (lf 12416630964) (lf 12416630964)) (lf 1108003719927611542)) (node (node (lf 1237015) (lf 3473761) (lf 1237015) (lf 1237015)) (node (lf 8633859947400709554314) (lf 92365419708456) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 516151) (lf 101165136543766) (lf 516151) (lf 516151)) (lf 194621209067554))) (node (node (node (lf 10000343173) (lf 1990837) (lf 10000343173) (lf 10000343173)) (node (lf 1351843) (lf 92369915805712) (lf 1351843) (lf 1351843)) (node (lf 11363464596172608667668) (lf 963865984212058158) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14430036103)) (node (node (lf 11275411588) (lf 3326217) (lf 11275411588) (lf 11275411588)) (node (lf 96218610196615) (lf 10939531328) (lf 96218610196615) (lf 96218610196615)) (node (lf 9076653869361651925158) (lf 6443040832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14430134419)) (node (node (lf 1433743) (lf 3440961) (lf 1433743) (lf 1433743)) (node (lf 10920724715757726105608) (lf 6443040784) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 499763) (lf 107761266884616) (lf 499763) (lf 499763)) (lf 1728715)) (node (node (lf 12282159239) (lf 3162467) (lf 12282159239) (lf 12282159239)) (node (lf 95119165653132) (lf 783720897457799212) (lf 95119165653132) (lf 95119165653132)) (node (lf 1564847) (lf 101166210285606) (lf 1564847) (lf 1564847)) (lf 1925351)))) (node (node (node (node (lf 1204357) (lf 1876165) (lf 1204357) (lf 1204357)) (node (lf 3825377289) (lf 3375481) (lf 3825377289) (lf 3825377289)) (node (lf 104465350082726) (lf 819749696624312364) (lf 104465350082726) (lf 104465350082726)) (node (lf 175926223011896) (lf 2015350) (lf 175926223011896) (lf 175926223011896))) (node (node (lf 9597689991) (lf 974903) (lf 9597689991) (lf 9597689991)) (node (lf 10773132748219717271556) (lf 6442999824) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12416622741) (lf 98962489540660) (lf 12416622741) (lf 12416622741)) (lf 1925323)) (node (node (lf 1155085) (lf 3457321) (lf 1155085) (lf 1155085)) (node (lf 127005338427527) (lf 6443139139) (lf 127005338427527) (lf 127005338427527)) (node (lf 466999) (lf 6443139136) (lf 466999) (lf 466999)) (lf 12618104422856248672278)) (node (node (lf 149534722326536) (lf 3490133) (lf 149534722326536) (lf 149534722326536)) (node (lf 1400875) (lf 783718698434543656) (lf 1400875) (lf 1400875)) (node (lf 12752142506) (lf 101164465455116) (lf 12752142506) (lf 12752142506)) (lf 6510338135))) (node (node (node (lf 1335431) (lf 15503777959) (lf 1335431) (lf 1335431)) (node (lf 1220749) (lf 3187075) (lf 1220749) (lf 1220749)) (node (lf 1466419) (lf 963864884700430380) (lf 1466419) (lf 1466419)) (node (lf 1614019) (lf 135253084520516) (lf 1614019) (lf 1614019))) (node (node (lf 1122313) (lf 135805928128694) (lf 1122313) (lf 1122313)) (node (lf 125906229469349) (lf 92369916264488) (lf 125906229469349) (lf 125906229469349)) (node (lf 93696104730989123407855638) (lf 100061195796534) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1663119)) (node (node (lf 94567463469188) (lf 3391797) (lf 94567463469188) (lf 94567463469188)) (node (lf 1384489) (lf 95663954444304) (lf 1384489) (lf 1384489)) (node (lf 532537) (lf 76974940848136) (lf 532537) (lf 532537)) (lf 118211594469526)) (node (node (lf 12147925139) (lf 3375457) (lf 12147925139) (lf 12147925139)) (node (lf 15772000427) (lf 819747497601056808) (lf 15772000427) (lf 15772000427)) (node (lf 4362592311) (lf 1212436) (lf 4362592311) (lf 4362592311)) (lf 193520556818524))) (node (node (node (lf 2483101701) (lf 2023667) (lf 2483101701) (lf 2483101701)) (node (lf 1564815) (lf 3383707) (lf 1564815) (lf 1564815)) (node (lf 16308953267) (lf 95662612414510) (lf 16308953267) (lf 16308953267)) (lf 46734412161093)) (node (node (lf 92368171745412) (lf 210014640521278) (lf 92368171745412) (lf 92368171745412)) (node (lf 1368103) (lf 100066497396790) (lf 1368103) (lf 1368103)) (node (lf 135802505339063) (lf 100061195894838) (lf 135802505339063) (lf 135802505339063)) (lf 5839167571)) (node (node (lf 11745222795) (lf 3350935) (lf 11745222795) (lf 11745222795)) (node (lf 2751782921) (lf 5637668880) (lf 2751782921) (lf 2751782921)) (node (lf 12416630952) (lf 101164197019656) (lf 12416630952) (lf 12416630952)) (lf 778333)) (node (node (lf 12282159251) (lf 3490145) (lf 12282159251) (lf 12282159251)) (node (lf 3020201997) (lf 92364614467624) (lf 3020201997) (lf 3020201997)) (node (lf 516143) (lf 91270471270436) (lf 516143) (lf 516143)) (lf 1892581))) (node (node (node (lf 11074117765) (lf 1876149) (lf 11074117765) (lf 11074117765)) (node (lf 1368227) (lf 94568939094032) (lf 1368227) (lf 1368227)) (node (lf 12416622771) (lf 819754092523339828) (lf 12416622771) (lf 12416622771)) (lf 1035945575395639430)) (node (node (lf 13624254603) (lf 3457297) (lf 13624254603) (lf 13624254603)) (node (lf 127005338443943) (lf 6442999872) (lf 127005338443943) (lf 127005338443943)) (node (lf 9076653869361651925142) (lf 5637767232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1089988771729391762)) (node (node (lf 9346855575561) (lf 3473729) (lf 9346855575561) (lf 9346855575561)) (node (lf 101166412513444) (lf 6443073552) (lf 101166412513444) (lf 101166412513444)) (node (lf 516147) (lf 108860778528776) (lf 516147) (lf 516147)) (lf 1720522)) (node (node (lf 14429642887) (lf 3178857) (lf 14429642887) (lf 14429642887)) (node (lf 11611226276) (lf 783720899605282860) (lf 11611226276) (lf 11611226276)) (node (lf 1441187619047702584) (lf 1507384) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990887)))) (node (node (node (node (lf 1335429) (lf 1876133) (lf 1335429) (lf 1335429)) (node (lf 153935386165268) (lf 3424633) (lf 153935386165268) (lf 153935386165268)) (node (lf 96218677297294) (lf 94563637657644) (lf 96218677297294) (lf 96218677297294)) (node (lf 565315) (lf 107764488110136) (lf 565315) (lf 565315))) (node (node (lf 10134560903) (lf 7986667575) (lf 10134560903) (lf 10134560903)) (node (lf 99517413531813) (lf 774711505823563816) (lf 99517413531813) (lf 99517413531813)) (node (lf 12148056213) (lf 963869282746941492) (lf 12148056213) (lf 12148056213)) (lf 1663115)) (node (node (lf 42334217707533) (lf 3391789) (lf 42334217707533) (lf 42334217707533)) (node (lf 8486322024707362447522) (lf 92365419511824) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362543157) (lf 117654187327552) (lf 4362543157) (lf 4362543157)) (lf 118211661586583)) (node (node (lf 945853788350218387) (lf 3359063) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3154485291) (lf 783718700582027304) (lf 3154485291) (lf 3154485291)) (node (lf 4362575925) (lf 90169483231246) (lf 4362575925) (lf 4362575925)) (lf 794719))) (node (node (node (lf 1204363) (lf 598057) (lf 1204363) (lf 1204363)) (node (lf 1212556) (lf 3219847) (lf 1212556) (lf 1212556)) (node (lf 12282405043) (lf 810743594733699118) (lf 12282405043) (lf 12282405043)) (lf 1630403)) (node (node (lf 2751602697) (lf 135805122822326) (lf 2751602697) (lf 2751602697)) (node (lf 99517413499013) (lf 107213658783784) (lf 99517413499013) (lf 99517413499013)) (node (lf 93696104703966975552176150) (lf 963870381587300406) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1630351)) (node (node (lf 1171471) (lf 3359031) (lf 1171471) (lf 1171471)) (node (lf 31338833174565) (lf 98962489376784) (lf 31338833174565) (lf 31338833174565)) (node (lf 466985) (lf 78074452492296) (lf 466985) (lf 466985)) (lf 135254360342678)) (node (node (lf 12147925125) (lf 3408225) (lf 12147925125) (lf 12147925125)) (node (lf 11745452171) (lf 92363809095720) (lf 11745452171) (lf 11745452171)) (node (lf 4362592303) (lf 101165002326036) (lf 4362592303) (lf 4362592303)) (lf 23623114846))) (node (node (node (lf 4630585349) (lf 1990867) (lf 4630585349) (lf 4630585349)) (node (lf 12751913102) (lf 3441023) (lf 12751913102) (lf 12751913102)) (node (lf 8929043885775664726162) (lf 95663149285422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 15302435010)) (node (node (lf 9195012228) (lf 3449251) (lf 9195012228) (lf 9195012228)) (node (lf 30239724216359) (lf 107214598307894) (lf 30239724216359) (lf 30239724216359)) (node (lf 135802102669479) (lf 963870382258569270) (lf 135802102669479) (lf 135802102669479)) (lf 7718215763)) (node (node (lf 11745222791) (lf 3375425) (lf 11745222791) (lf 11745222791)) (node (lf 2751766537) (lf 117653516058640) (lf 2751766537) (lf 2751766537)) (node (lf 12416614568) (lf 1114120) (lf 12416614568) (lf 12416614568)) (lf 761939)) (node (node (lf 14429642899) (lf 3514795) (lf 14429642899) (lf 14429642899)) (node (lf 11068316684945203691532) (lf 92365419773992) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12819292335) (lf 101166076067876) (lf 12819292335) (lf 12819292335)) (lf 1925349))) (node (node (node (lf 11074183301) (lf 16242213044) (lf 11074183301) (lf 11074183301)) (node (lf 1400995) (lf 100066497314832) (lf 1400995) (lf 1400995)) (node (lf 12148170917) (lf 98961684168756) (lf 12148170917) (lf 12148170917)) (lf 4899528773)) (node (node (lf 11476787339) (lf 3408153) (lf 11476787339) (lf 11476787339)) (node (lf 100616656707719) (lf 13087014976) (lf 100616656707719) (lf 100616656707719)) (node (lf 9076653868811560468630) (lf 117653516156992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1531274456545771540)) (node (node (lf 1224988445433233416) (lf 3506497) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 92919873962120) (lf 117653516222480) (lf 92919873962120) (lf 92919873962120)) (node (lf 1414164371881738282) (lf 90169349013516) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 6510321749)) (node (node (lf 14429905047) (lf 3211625) (lf 14429905047) (lf 14429905047)) (node (lf 11611226252) (lf 810742495222071340) (lf 11611226252) (lf 11611226252)) (node (lf 1441187619047702584) (lf 135252279214136) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990891)))))
set_option maxRecDepth 524288 in
private def p9508 : Prog := (q (q (ReplayFast.packedGroup 6 0x494047804504660a2c059c1bd00c902c6016802502820c2c1828265044a018e143825a8083009417e831902d200b40a0817102fa09740de80b102a205e4173802f03060c6c020804f00c502c60168141004a0bf418c816902e205f412d823701b5009e0138288805b02fc076802501f2039c10d821d005a05bc0b480c104b20534059402d82ea0df41a282bf02f2043c06380f5005a0d1c0f4822304ee06d414b8269016207141148238816307ec058402d82f20a34020802d022206ec0ee40f580de09d205fc02501da05d407c811d018209640a6816901ce02ce123815f021a02fc0478363016603d41bb411d866205141be40f9804a0c2c0c18265029a0c3412d8237046608841128305021e05e409e40ed804a0bf418c8171029a03040c1825b063608dc06d810f02f201fc10c8232818305a40c0401d8182007409440c1840e04a2058c0c7028a0cc40878179018202c409d83af01e6082404881a7036502fe022808d073102d60bc80be8147043c1ce406181ce03da020c07f012d00b602081a503fd009601280a7044e087410d8025014e084c07e8045009601240b0809f01da03e4051814102a2056412b825d04b606740de8237005a0adc101818304660cdc110829503320742016c06100ca013c016809701be01cc05a8225025d03e601280a701fa027c0b082130092012c09882bf0632028c0a08151024a0cc41128233050a07bc1d58347052a019c1d640a3804a029c07e8213026203e2012c0a30496009405180ff04360874091811d0096055407e809f01da047c0a0815904b608dc0bc8137055e080c0c1823305f20eb411081990376074a09bc14102b2096c11b8179041e04fc1068137028507660278060828707440c1834a827f04fc110823281ab0ec406a80d706e9047e03d807507250096051815502f203fc02582f3005e00941ab40db81b60c4a051c11f02f6028c08fc0ff06fe058c08f80fc81ff0404093808e818f05340a782f2814705e40b080a2816f01741aa40a3816e03f407f814d014601140ac825b046e031c17680db844a08ca063c15904ba076406380b5005e036a063c15904ba06f41bc80d500c902de1798331063202dc0a180c6804b09ac012803487630d44069835281f701cc1b340af815e03ea1d7c10f027102260188088875b044404b4027804e00921d5c17504ed0ea6057806f025109ee018833a847f09ec11d823e874f001404040bf80f602fa1c7c17b071d03ee02580fa827b01fc09e43a58062022a012c025012d0bde017803105ed0e8e074812301f90dfe07c8164818f0de411280c706fd0e661cc80f68427029c08040f184c603c41094275815604a211cc0730279044602c827480af044411c405180ae01421ccc0a3025103e607c8398874301b4037801284eb014c009419182c609d2028c0510025063e0c8818e8427069410940bb8176015c0834275851a09d40b2439384fa0e4a1cfc00f010100fe01f80f2873b05e40b2439b83e60992056c0ad01c50e660468128844f03a407e41fd808e07f20dfc1df037d02960b98226805700ac052425581720952113c1e9044d060e0f481710446060c132436982d205f21b3c17b00b6025a147c1e703d509960a68158846b01fc132415d83d60a3c11a413182c6029c07e412f82620574097434f86ce0da4068834e841b00ac1064135826a0972059c01f0165063e0c781b2852b01dc03e80128167049c059429181de0422131c21b043a080a117c1e70416085e14781ea83fb00bc03241f583fa07d410f420b82e608ba0c2c2630365042e0c282108167081c0594107821605840834193842e064a0c1c1830469031e10580c680cf06ec0334043834e010a117c1e7045d09de0f48276850705c411a40bf817e04e213bc2230469089e1138234845f089411a4219844204f2058c21f021e059200ec01d0161028610c80a083ff03cc0b241f783fe07dc10f4033845e00ca0d8c1b103b9083610680c8832f07ac0cb826e84eb03c410140cb8196025a125c24b02a909ae013803484cb05e404b4253805200da127c11100cd0296106811681330264052424584ee09d211ec27704c907661418244837b0a0c11e41978522065a0afc29102bd067614a824e832f09ac0ec415f84a6057a065c09d019503ce04f80f28193027406440c7813a031a059c09b016502c604d80b0822f063c0ce40a18142045a0c9c193037906360c68196852700ac149424b82ee092a1c8c01b0721098e0ed81d2826f027409b820b018d08ee1488262845f08ec1178210872f006c01b4395803600d2144c01900690a0600c80368493024c0b2413585060922099c13502660592065c17902f6032a12ac177027108be12a8280845b08b40fe822e84a3027410580ca825b04b414b828904a10e4e04f80eb00250a1e1198237846e0a1a1c8c027006d085e10b81dc807707b40c0827504ee097a01cc03b000200e201ec03d00990a3e0f7826c84830a241204115822a0592121c28f04850e3e02d81088527027410680ca84cf0a5413342478522091a134c23704d10a3604f80a102c90936148824c84fb06440c981dc84f706d40df4261836a0712125c10f047303a40b241f3847209820f8c295049507be14a8292830b07cc13e828d04f5060e149829504ad05660c28159030507560f881d503dd) (ReplayFast.packedGroup 6 0x5bc06040298032094a00dc007011d001603b8049000a006c02c809a8037006401480368033006400d404982a601241be4077812201f403b8005006e0e4400c808e80ef01dc0048095012606ca04ac1c703560772049c1a7034a03cc050824880f301e40e840298052025203cc1b90455009603c80248103076411a4049829a010e0a2814b063900ee040828e805f03ec043401f807600bc1654009803e02dc04980430092012c00480130155010e047801f016e01bc0098093003e025c0b08043000e02ae0cd8095818e0732049c01f016e003403e80930129003e0b88175001d0256047806f072604840b2400d80920032038c013037606c40e6400d8096003200dc01b011d007e0568095046a010400f80c500e102560ab81f50156025404880590192007c00981bb0362074c02081130271007e025808f003e0402056c0af046a010406280af046a010405640af815e06ec0d681dc815b02a4038c071011e0124004800d015902be00980a9809602a408040ab81d205ec0538165014201dc1b340a781d205dc08a8227040e087a04cc31f020e0c7202bc225025a082a01cc03900ae0d1a034c14700d6026202bc0b302e2005419381670302052412e825b037a0904034804500ae0d2a034c0b3011e01a41d2834a8073021419f80b300720c240288273037a011c02b8338807302cc19f805104e20784117832f00720c841a18241029601ac1d28338807300140368038813f01ac0df406d82a2029c08780a3015602d41d480eb00da0022032c09f0215015e0188064805b03a40bd80af00ae00b2059c0b303ce0b8a059c2e305ae099412f824501860b7a058c00d012d027e04f81e7016602c2056c19b0309027e04f814b0159027e15e8171013e0ac4162806b030e02660b3809902fd02de0dd807700da093a059c0b3058a078c16140b383be0784160409d84460272058c18b0312065a056c2b1013f0054152408380d6020a04ec14b0465026e1408397011d026607880838382075c0e14067802a0b6202ec10f02a203d405a800880a30784147404d80a20c92003c0070219009e0038026806b001c0594013800e02c2006c0070159002600980078012033404d809d000e003401a80d48013002404f80b68013002414d40258226019a00ec36f01060d62008c1e70131002e005801c8013027c004800700220132004c007001a037401a808f01ba027404d80db051a05ac04a800901a20d3c02e835306a2033c0124009855a0aa415382ab02d207840044025801a03741ca8155004902de06e82a1016e03640a8829f02da0a740b4814102fa095c0f7820b0545037605b80dd01be00540a0815904be038e12281d481bf036c15a82bb020e0ae206ec0db02a602da06dc179051903660fc8201043d034604e809b06c20d34068835e819708941694051802a0b6a016c109005a0142062c1bb00ee073a061c1df03d5009e13e8026816709f41d640b184fa0442028c27d00a102b613e8294802709f400940ab82c604a204cc223050502160ea8081873609e203dc08b0482096c0bf405f82e2059c05880b280ab01cc0418097009e017a01ec17102fd00ee0f38217050500be0ba80ec80430154017400f82e60c42004c1e70075001600280ff001202340424009800a04140c78141001206cc0d3809f043a048c0c680fd02c2025c0108295023e075413c81f3001d00ae1058334801f08b406d838502b208941944009800a04140c7809f0746048c07f802b01fa012402580df02c205540138096800b003c0048105000900ae14982350055001607180ab015a086c0938099011e0374002803d046a039a007c00902320df41ab838101b2068c17782f502e2077c0f3823102b90026082821d04360494091808f00f6001400781b303b606940d3803d0012030c0aa80df013209440e580810189030e06180f30145003e0d581dd01ce06640654005801e001402640cb822e08d40e381550196037a04fc09b013d0086037804b0041027e04f80fc825f04bc1ad819f06b904be0d081a3071504ae0f081df067904761178328823308140c6410d84fa0e82083c1df045d0416048805300b2025413e828d0742031207cc1e702e200ea07bc373071204ac1bd40f1847a097a004c0070012098a076c1e702b9039e0c981dc81c307940f540dd81c603840558293036600f404740db86ae06841c140c783b606ca042c37d06ae02141b640c586e20d5c041836c80c7018c0ac400b80160e7a061c0c3020d02fe03f8366817301ec1404075817201d205ec167016502de04d809d01b902ce0b8814902fd02c612b81ef04ed010610a81f5045500961b180b706d5007603d83a70099005600a801d0436087404c401d84fa0054012817b051a03c400e80c300e900760bd8155071e058c00e8041011d026613e817b071e01d405e8190803b023400e407b80160004026407580b6041a020c02d00de01b40288291020e0314009402f81de010a016c09f013a0412013c07b00ea004a00ac02d002a05e40a88141024a023c022802705ee0564059825c804f0bcc017802706ad0056058804102ea00b40a080bf04f60da412c824702d2039c0aa80cd02320494047804501ee005404c824304fe00c410840bf816201040ba802d028202fc1b4825d037a0494047804500c902fe19882250282)) (q (ReplayFast.packedGroup 5 0x1fc03880a9007e04cc03b4005809205c4000802f02ce051c01e80bd00d601a412c825b00f6093412080170236021c011800a8003000400a8047017e0d9c03e8005011e003401e8119003602e40288195071a07240974005811a008400340018022000400a80b700de004c11a805100c60122000c04d046a0094007804f00a6005402e8049009605c4013826504ae023c00081f10146011401580e5000a034c081404d802a01440248063002305340a580110059000e001804c80a3000c065404b80060b32024c00305b1011e00182dc8087000c199403d80060b8201dc003068900de001834a806b000c1a0403380060cea017c003059d00b600183228057000c164402780060b1a00fc0030691006e00182da802b000c00a40118006019a007c1790069002e0d180d70065001601b81350009002603c81cc800b05a40304003800a000c01c812b0022038c14c40038076079c00480050072038413681ef04ce088c1d5833d04c203ec18a400180060004025801a801300240f0803a801300ac00281e70072078400f805104da09cc0f781bd014a0024007817b004e02040fe82eb0176016c1b382910016006a013c05104e606f41368267014603bc01781fd004e00b41784027821e054407a802704a900be183802d844603ec130400f8056007c0288273037a09bc11d826d04ce07bc002803903ce07840078179005a011c0178317044609840da8055037d00be028826d03de0eaa016c3ab05f500260028039003e014413681ef014a09cc0de802b001200b418e82ff03fa01d4174402d80a209c411b809c803f001401c81e703c207ac136826705aa088c13080fb003d00ae0288271046e09b40f7800500720784015802d001e01b411183ab0466053c172400f8446003c076402b800a00e40288271046e00ac1118043046500ae0028039014e00260288271046e09b40f78223075608cc0a5830e800b00bc0248083029a0024002836700e600ac0ad816900ae0c0a015c0f9007a077c12b81ef005501260178005017e04ac02c402f810a07840048083000a02040f381ed04e606f404881fd009208bc175802f00b60192017c1e103ce07b41388241028200bc0f081e703da09cc0de804704e209040bd805501120472032c17b02120a440b180f5016101260f081e703da09cc0de81fd04de08ec04c822f065a0acc04f8049036e0192048c22f05a1020e05f8004810308bc180403580fe009401a405782e6015a024c195010500160428081062a07840f381ed04e606f400482fb059601240024081800a01fc11a812b02ea03b41108077835e074202cc22f065501260238080806f) (q (ReplayFast.packedGroup 2 0xcc001805f000200da004c02d000f060c002c039000304640088005000207d40038387001601041c4800900fa0034018809b06b100361128042801300440028367001200a4149835901ee00c4021400b8022001411a807f00e20dcc00c8359003a00c4046801f03520d92003c00103ee054c0ab80bf046a) (ReplayFast.packedGroup 1 0x2c0048005007600d40f18001000a004401d806b007208fc00380030115001602f8004800700c4001400b802a001e00380488007))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9508 : (runProg 5 (evenMask 217) (s9508,get4 s9508 0) p9508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  intro h12 h24 h44 h60 h63 h64 h72 h76 h80 h96 h103 h104 h106 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u112 := (R u128 (R u104 (R u80 Z2481 80) 104) 128)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u126 := (R u128 (R (R (R (R Z3313 u96 96) u112 112) u124 124) u127 127) 128)
  have u120 := (R u128 (R (R (R (R Z3315 u96 96) u112 112) u124 124) u127 127) 128)
  have u79 := (R (R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96) u112 112)
  have u78 := (R (R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96) u112 112)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u108 := (R (R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112) u124 124)
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u104 Z2874 104) 120) 128)
  have u118 := (R u128 (R u120 (R u104 Z2880 104) 120) 128)
  have u116 := (R u128 (R u120 (R u104 Z2883 104) 120) 128)
  have u88 := (R u128 (R u120 (R u104 Z2886 104) 120) 128)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u122 := (R u126 (R (R (R (R Z3209 u94 94) u110 110) u118 118) u125 125) 126)
  have u13 := (R (R (R (R Z6465 u24 24) u44 44) u88 88) u108 108)
  have u77 := (R (R (R (R Z6466 u24 24) u44 44) u88 88) u108 108)
  have u52 := (R (R (R (R (R Z7667 u24 24) u44 44) u88 88) u108 108) u116 116)
  have u54 := (R (R (R (R (R Z7668 u24 24) u44 44) u88 88) u108 108) u118 118)
  have u55 := (R (R (R (R (R Z7669 u24 24) u44 44) u88 88) u108 108) u119 119)
  have u50 := (R u54 (R u52 (R u49 Z2523 49) 52) 54)
  have u51 := (R u55 (R u52 (R u49 Z2576 49) 52) 55)
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s9508 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2519 113),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z562 u76 76),Z3800,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1147 u88 88) u94 94) u118 118),(R Z5443 u96 96),(R (R (R Z1147 u88 88) u94 94) u118 118),(R (R (R Z1147 u88 88) u94 94) u118 118)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R (R Z7645 u24 24) u44 44) u88 88) u108 108),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩⟩,⟨⟨Z87,Z2999,Z87,Z87⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4006 u72 72) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u122 Z1343 122),(R Z5602 u96 96),(R u122 Z1343 122),(R u122 Z1343 122)⟩,(R u52 Z1828 52)⟩,⟨⟨(R u65 Z233 65),Z3434,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z971,(R (R Z4595 u102 102) u106 106),Z971,Z971⟩,⟨Z1413,(R (R (R Z5720 u96 96) u102 102) u112 112),Z1413,Z1413⟩,(R (R Z2160 u44 44) u58 58)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3619,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R (R Z1040 u88 88) u116 116),(R (R (R Z4884 u72 72) u106 106) u112 112),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u93 Z1490 93),(R (R Z6959 u24 24) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2331 45)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u113 Z2615 113),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z3861,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R (R Z1198 u88 88) u119 119),(R Z5458 u96 96),(R (R Z1198 u88 88) u119 119),(R (R Z1198 u88 88) u119 119)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7716 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z3046 u124 124) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z921,(R Z4270 u96 96),Z921,Z921⟩,⟨(R Z1354 u94 94),(R (R Z5653 u96 96) u100 100),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u54 Z1943 54)⟩,⟨⟨(R u78 Z281 78),Z3531,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z985,(R (R Z4808 u72 72) u112 112),Z985,Z985⟩,⟨(R u60 Z1426 60),(R (R (R Z5756 u100 100) u102 102) u112 112),(R u60 Z1426 60),(R u60 Z1426 60)⟩,Z2235⟩,⟨⟨Z459,Z3719,Z459,Z459⟩,⟨(R u93 Z1070 93),(R Z5341 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u29 Z1502 29),(R (R Z7095 u24 24) u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R u52 (R (R Z2651 u50 50) u51 51) 52) u56 56),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u80 (R u79 Z755 79) 80),Z3875,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1286 93),(R Z5521 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 (R u65 Z1704 65) 113)⟩,⟨⟨(R u12 Z159 12),(R u60 (R u52 Z3061 52) 60),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z932,(R Z4451 u112 112),Z932,Z932⟩,⟨Z1385,(R (R Z5658 u96 96) u112 112),Z1385,Z1385⟩,(R u103 Z2016 103)⟩,⟨⟨(R u79 Z340 79),Z3575,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z992,(R (R Z4838 u72 72) u96 96),Z992,Z992⟩,⟨Z1441,(R (R Z6794 u24 24) u88 88),Z1441,Z1441⟩,(R (R Z2240 u108 108) u111 111)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3760,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1083 93),(R (R Z5366 u96 96) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R (R Z7336 u24 24) u44 44) u88 88) u108 108),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u122 (R u113 Z2928 113) 122),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3885,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1307,(R (R Z5537 u96 96) u112 112),Z1307,Z1307⟩,(R u103 Z1808 103)⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3339,(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z967,(R (R Z4526 u96 96) u106 106),Z967,Z967⟩,⟨Z1407,(R (R Z5711 u96 96) u100 100),Z1407,Z1407⟩,(R u109 Z2121 109)⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3615,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u52 Z1009 52),(R (R (R Z4854 u72 72) u96 96) u112 112),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u29 Z1468 29),(R (R Z6832 u44 44) u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨⟨Z554,Z3764,Z554,Z554⟩,⟨Z1127,(R Z5403 u112 112),Z1127,Z1127⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z7567 u24 24) u88 88),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u113 Z2510 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2521 113),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u12 Z567 12),Z3830,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1169 u24 24),(R Z5445 u102 102),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R (R Z7653 u24 24) u44 44) u88 88) u108 108),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z90 1),(R u63 (R u60 Z3005 60) 63),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z883,(R (R Z4030 u72 72) u112 112),Z883,Z883⟩,⟨(R u122 Z1348 122),(R (R Z5603 u96 96) u112 112),(R u122 Z1348 122),(R u122 Z1348 122)⟩,(R u52 Z1834 52)⟩,⟨⟨(R Z244 u77 77),Z3489,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z980,(R (R Z4603 u102 102) u112 112),Z980,Z980⟩,⟨(R u60 Z1422 60),(R (R Z5732 u96 96) u106 106),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R (R Z2162 u44 44) u58 58)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3708,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R (R Z1041 u88 88) u116 116),(R (R Z4889 u72 72) u112 112),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u93 Z1493 93),(R (R Z6971 u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2334 45)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u113 Z2616 113),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z3862,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R (R Z1199 u88 88) u119 119),(R (R Z5459 u96 96) u112 112),(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7734 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z3047 u124 124) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z923,(R Z4278 u102 102),Z923,Z923⟩,⟨Z1380,(R (R Z5654 u96 96) u102 102),Z1380,Z1380⟩,(R u104 (R u103 Z2004 103) 104)⟩,⟨⟨(R u78 Z290 78),Z3536,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z988,(R (R Z4815 u72 72) u96 96),Z988,Z988⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z5774 u100 100) u112 112),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,(R (R Z2236 u108 108) u111 111)⟩,⟨⟨(R u12 Z475 12),Z3735,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1076 93),(R Z5352 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1553,(R (R Z7107 u24 24) u88 88),Z1553,Z1553⟩,(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z2731 u118 118) u119 119) u125 125),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u80 (R u79 Z756 79) 80),Z3880,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 Z1292 93),(R Z5527 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 (R u65 Z1705 65) 113)⟩,⟨⟨Z164,(R (R u60 (R (R Z3075 u44 44) u58 58) 60) u64 64),Z164,Z164⟩,⟨Z934,(R Z4469 u96 96),Z934,Z934⟩,⟨Z1390,(R (R Z5667 u100 100) u112 112),Z1390,Z1390⟩,(R (R (R u103 Z2029 103) u111 111) u119 119)⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3591,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u52 Z993 52),(R (R Z4844 u72 72) u112 112),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R Z6806 u24 24) u88 88),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,(R Z2241 u111 111)⟩,⟨⟨Z512,Z3761,Z512,Z512⟩,⟨Z1091,(R (R Z5368 u96 96) u112 112),Z1091,Z1091⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z7346 u44 44) u108 108),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u126 (R u122 Z2979 122) 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z3986 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1333 u58 58),(R Z5572 u112 112),(R Z1333 u58 58),(R Z1333 u58 58)⟩,(R u103 Z1809 103)⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3359,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z968,(R (R Z4534 u96 96) u112 112),Z968,Z968⟩,⟨Z1408,(R (R (R Z5712 u96 96) u100 100) u112 112),Z1408,Z1408⟩,(R u109 Z2122 109)⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3616,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R Z1010 u24 24),(R (R (R Z4863 u72 72) u100 100) u112 112),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u29 Z1469 29),(R (R Z6841 u44 44) u108 108),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2322 109)⟩,⟨⟨(R u79 Z555 79),Z3765,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5420 u96 96),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z7581 u44 44) u108 108),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u113 Z2511 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u122 (R u113 Z2556 113) 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u12 Z579 12),Z3858,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1196 u88 88) u119 119),(R Z5449 u112 112),(R (R Z1196 u88 88) u119 119),(R (R Z1196 u88 88) u119 119)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R (R Z7671 u24 24) u44 44) u88 88) u108 108),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z115 65),(R u63 (R u60 Z3006 60) 63),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z907 u50 50),(R (R Z4031 u72 72) u112 112),(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u122 Z1349 122),(R (R Z5612 u100 100) u112 112),(R u122 Z1349 122),(R u122 Z1349 122)⟩,(R u109 (R u103 Z1911 103) 109)⟩,⟨⟨Z247,Z3512,Z247,Z247⟩,⟨Z981,(R (R Z4655 u106 106) u112 112),Z981,Z981⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R (R Z5733 u96 96) u106 106) u112 112),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,(R Z2212 u44 44)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3713,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1042,(R Z5329 u96 96),Z1042,Z1042⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R Z6985 u44 44) u108 108),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,(R u45 Z2383 45)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u113 Z2617 113),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u80 (R u78 Z708 78) 80),Z3866,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1254,(R Z5494 u112 112),Z1254,Z1254⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7752 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨Z141,(R (R Z3048 u124 124) u127 127),Z141,Z141⟩,⟨Z924,(R Z4294 u112 112),Z924,Z924⟩,⟨Z1383,(R (R Z5656 u96 96) u106 106),Z1383,Z1383⟩,(R u104 (R u103 Z2007 103) 104)⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3564,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z989,(R (R Z4821 u72 72) u112 112),Z989,Z989⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z6719 u24 24) u88 88),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,(R (R Z2237 u108 108) u111 111)⟩,⟨⟨(R u78 Z491 78),Z3758,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1077 93),(R Z5358 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u29 Z1554 29),(R (R (R (R Z7231 u24 24) u44 44) u88 88) u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u122 (R u113 Z2921 113) 122),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u80 (R u79 Z758 79) 80),Z3881,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 Z1293 93),(R (R Z5533 u96 96) u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z1723⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z936,(R Z4470 u96 96),Z936,Z936⟩,⟨Z1393,(R (R Z5673 u102 102) u106 106),Z1393,Z1393⟩,(R u45 Z2084 45)⟩,⟨⟨(R u103 Z342 103),Z3613,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u52 Z999 52),(R (R (R Z4852 u72 72) u96 96) u106 106),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R Z6818 u24 24) u88 88),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,(R u45 Z2297 45)⟩,⟨⟨(R u79 Z550 79),Z3762,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u54 Z1114 54),(R (R Z5375 u100 100) u106 106),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7489 u24 24) u88 88),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2506 113)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u126 (R u122 Z2990 122) 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z3990 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u122 Z1337 122),(R Z5587 u96 96),(R u122 Z1337 122),(R u122 Z1337 122)⟩,(R Z1815 u100 100)⟩,⟨⟨(R u65 Z227 65),Z3395,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z969,(R (R Z4535 u96 96) u112 112),Z969,Z969⟩,⟨Z1409,(R (R (R Z5718 u96 96) u102 102) u106 106),Z1409,Z1409⟩,(R Z2133 u106 106)⟩,⟨⟨Z354,Z3617,Z354,Z354⟩,⟨(R (R Z1037 u88 88) u116 116),(R (R (R Z4871 u72 72) u102 102) u112 112),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u29 Z1473 29),(R (R Z6849 u44 44) u108 108),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111) u125 125)⟩,⟨⟨(R u79 Z556 79),Z3793,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1143 u88 88) u94 94) u118 118),(R Z5426 u112 112),(R (R (R Z1143 u88 88) u94 94) u118 118),(R (R (R Z1143 u88 88) u94 94) u118 118)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R (R Z7636 u24 24) u44 44) u88 88) u108 108),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2512 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u122 (R u113 Z2557 113) 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z3860,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R (R Z1197 u88 88) u119 119),(R (R Z5457 u96 96) u106 106),(R (R Z1197 u88 88) u119 119),(R (R Z1197 u88 88) u119 119)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7690 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨(R u65 Z116 65),(R u63 Z3018 63),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z920,Z4254,Z920,Z920⟩,⟨(R u122 Z1353 122),(R Z5638 u112 112),(R u122 Z1353 122),(R u122 Z1353 122)⟩,(R u109 (R u103 Z1912 103) 109)⟩,⟨⟨Z263,Z3528,Z263,Z263⟩,⟨Z984,(R (R Z4794 u72 72) u112 112),Z984,Z984⟩,⟨(R u12 Z1425 12),(R (R Z5738 u96 96) u112 112),(R u12 Z1425 12),(R u12 Z1425 12)⟩,Z2230⟩,⟨⟨(R Z455 u77 77),Z3716,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1044 29),(R Z5335 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u29 Z1501 29),(R (R Z7083 u24 24) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u60 (R u52 Z2648 52) 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z3868,(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨(R u93 Z1281 93),(R Z5510 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 (R u65 Z1701 65) 113)⟩,⟨⟨(R u12 Z158 12),(R (R Z3050 u124 124) u127 127),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z926,(R Z4296 u112 112),Z926,Z926⟩,⟨Z1384,(R Z5657 u96 96),Z1384,Z1384⟩,(R u104 (R u103 Z2010 103) 104)⟩,⟨⟨Z300,Z3572,Z300,Z300⟩,⟨Z991,(R (R Z4833 u72 72) u112 112),Z991,Z991⟩,⟨(R u60 (R u12 Z1433 12) 60),(R (R Z6736 u24 24) u88 88),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,(R (R Z2238 u108 108) u111 111)⟩,⟨⟨(R u78 Z502 78),Z3759,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1082 93),(R (R Z5363 u96 96) u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u29 Z1555 29),(R (R Z7241 u44 44) u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u122 (R u113 Z2927 113) 122),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z3883,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1304,(R (R Z5535 u96 96) u106 106),Z1304,Z1304⟩,(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3333,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z941,(R Z4496 u112 112),Z941,Z941⟩,⟨Z1395,(R Z5693 u112 112),Z1395,Z1395⟩,(R u45 Z2089 45)⟩,⟨⟨(R u79 Z343 79),Z3614,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u52 Z1005 52),(R (R Z4853 u72 72) u96 96),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R (R Z6822 u24 24) u44 44) u88 88) u108 108),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,(R u45 Z2298 45)⟩,⟨⟨(R u79 Z551 79),Z3763,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1116 u24 24),(R (R Z5377 u100 100) u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u93 Z1590 93),(R (R Z7501 u24 24) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R u122 (R Z2996 u106 106) 122) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4002 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u122 Z1342 122),(R (R Z5601 u96 96) u106 106),(R u122 Z1342 122),(R u122 Z1342 122)⟩,(R u52 Z1821 52)⟩,⟨⟨(R u65 Z232 65),Z3433,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z970,(R (R Z4536 u96 96) u112 112),Z970,Z970⟩,⟨Z1412,(R (R Z5719 u96 96) u102 102),Z1412,Z1412⟩,(R (R Z2159 u44 44) u58 58)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3618,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R (R Z1038 u88 88) u116 116),(R (R Z4883 u72 72) u106 106),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z6947 u24 24) u88 88),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u45 Z2330 45)⟩,⟨⟨(R u79 Z557 79),Z3794,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1145 u88 88) u94 94) u118 118),(R Z5432 u96 96),(R (R (R Z1145 u88 88) u94 94) u118 118),(R (R (R Z1145 u88 88) u94 94) u118 118)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7641 u24 24) u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2515 113)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9508 ok9508)
