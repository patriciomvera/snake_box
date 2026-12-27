import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s36534 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457321) (lf 17181376568) (lf 57349)) (node (lf 31338833174565) (lf 1135014320561684532) (lf 31338833174565) (lf 31338833174565)) (node (lf 680003) (lf 9297942734051098345516) (lf 680003) (lf 680003)) (node (lf 141302345441489) (lf 1130504672546062372) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 2751537159) (lf 3490135) (lf 9076626837863919976486) (lf 2751537159)) (node (lf 1433647) (lf 1008923977362178134) (lf 1433647) (lf 1433647)) (node (lf 119310502109321) (lf 9298077843139431333934) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 140754334449752) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 864776894858919964) (lf 9076870049835984470086) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 9298023790048298139676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395977) (lf 9298167925027583557696) (lf 53331750395977) (lf 53331750395977)) (node (lf 13651122103080490516530) (lf 8560262102494514708488) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 10478020865789331144716) (lf 92369916166184) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564827) (lf 7527172388865490616350) (lf 1564827) (lf 1564827)) (node (lf 6510288983) (lf 1130504671069667342) (lf 6510288983) (lf 6510288983)) (node (lf 9445872513900345131196) (lf 9076734911060837531662) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1335435) (lf 3424567) (lf 127557308317776) (lf 1335435)) (node (lf 12416524455) (lf 900825483422752832) (lf 12416524455) (lf 12416524455)) (node (lf 8412634141899923931268) (lf 7379562415175108132908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 1130534359494672422) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 3195235) (lf 8560226100085774745656) (lf 13624270987)) (node (lf 12953444521) (lf 8264852999531353325596) (lf 12953444521) (lf 12953444521)) (node (lf 1053954476615417994) (lf 7896071253637961613364) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 59930564993069) (lf 76974940848136) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10537312389) (lf 1008913529384468508) (lf 9003056061838852423768) (lf 10537312389)) (node (lf 135802102669463) (lf 6420223629252828135454) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972369429) (lf 137997836312584) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664576181) (lf 107761535320076) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551816850382935736334) (lf 900814488306475052) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107765) (lf 7379472340983537303592) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 1130531059751780372) (lf 1810643) (lf 1810643)) (node (lf 3195139) (lf 135249863294996) (lf 3195139) (lf 3195139)))) (node (node (node (lf 78582687194285503361908741) (lf 3547567) (lf 135255768875116) (lf 78582687194285503361908741)) (node (lf 1400875) (lf 1135014321366990912) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 1008900880974118956) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 936856485035114564) (lf 7852564517) (lf 7852564517))) (node (node (lf 774704907278172292) (lf 3449251) (lf 8560181070686570725444) (lf 774704907278172292)) (node (lf 16308953267) (lf 7527046286976412385308) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871693) (lf 7379562420672666271798) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590573) (lf 127552476479496) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429708439) (lf 864777994168983582) (lf 14429708439) (lf 14429708439)) (node (lf 35737953542185) (lf 7895981169550786134046) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426915254295) (lf 972862740790706184) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805928259798) (lf 8707800028486463782924) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 29140078338053) (lf 819750793317302307) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592303) (lf 8264952085320225423400) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 1130538756467507222) (lf 6510321741) (lf 6510321741)) (node (lf 3457297) (lf 9076734915458884042774) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543626759) (lf 3539277) (lf 9076680879959936892964) (lf 1543626759)) (node (lf 59926403915789) (lf 963882476215304259) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 7896026214343152943150) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 140754334302278) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911367) (lf 3506559) (lf 1153051260133146692) (lf 96217938911367)) (node (lf 134702322573477) (lf 7527082315773431414812) (lf 134702322573477) (lf 134702322573477)) (node (lf 7449747527) (lf 9298122883533751631926) (lf 7449747527) (lf 7449747527)) (node (lf 2105583) (lf 7305739390291907379208) (lf 2105583) (lf 2105583))) (node (node (lf 14563844233) (lf 1008913529518686238) (lf 14563844233) (lf 14563844233)) (node (lf 499763) (lf 7896017198347805163550) (lf 499763) (lf 499763)) (node (lf 135804116164807) (lf 1130511268005314572) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693418338862825560) (lf 127552879132686) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 30239724216359) (lf 864790095440904244) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581121) (lf 7896125290236420390952) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 14496235547) (lf 15101321431) (lf 15101321431)) (node (lf 3440927) (lf 108862791794726) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 286739) (lf 3440941) (lf 127556503011396) (lf 286739)) (node (lf 57728185999399) (lf 100061195821110) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728707) (lf 7527082324569524437036) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942032) (lf 1130534359360454692) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11342520455) (lf 3473755) (lf 9003056034351061729318) (lf 11342520455)) (node (lf 11142328842320922066958) (lf 1135030262339436640) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107668906121) (lf 8265105211006091182126) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282128667113555558440) (lf 1130538761970434152) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1220629) (lf 900827138327379996) (lf 9002983999846767853648) (lf 1220629)) (node (lf 65424767508519) (lf 8265042150715703230492) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085556937) (lf 1008916274136907848) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577880275) (lf 1153049057083326472) (lf 16577880275) (lf 16577880275))) (node (node (lf 85837127663780156267462668) (lf 1008898681950724136) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 918821191039942686) (lf 2056371) (lf 2056371)) (node (lf 5973385289) (lf 1130531059349127182) (lf 5973385289) (lf 5973385289)) (node (lf 7986864191) (lf 9076897040647423164430) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 135253889826896) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 918841539252813888) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839069255) (lf 8265006130714777223212) (lf 5839069255) (lf 5839069255)) (node (lf 1925283) (lf 1130511270958104632) (lf 1925283) (lf 1925283))) (node (node (lf 3020005381) (lf 3178857) (lf 1153035866164822072) (lf 3020005381)) (node (lf 1417385) (lf 7084306414808068325404) (lf 1417385) (lf 1417385)) (node (lf 59928820162629) (lf 900818887158333492) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429788191944845590572) (lf 8559928836122088685576) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 810733704834072708) (lf 756694358199435294) (lf 9076897081329353392216) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 7379454321087469649950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327403610133) (lf 1130485978969063432) (lf 64327403610133) (lf 64327403610133)) (node (lf 138554908754100) (lf 127552744914956) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 999903581552459918) (lf 94568939421740) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559221) (lf 9297933724652820332584) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 1130538756333289492) (lf 1827027) (lf 1827027)) (node (lf 3416479) (lf 9076770943156391444500) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 135256305746036) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 109964249694280) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453641) (lf 9298167914032467279916) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241477) (lf 1130533261996294212) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980775231620) (lf 3375485) (lf 7969930296323065118788) (lf 7527046286980775231620)) (node (lf 31339638579221) (lf 9297933718055750565916) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306155323533) (lf 8265006136212335362102) (lf 130306155323533) (lf 130306155323533)) (node (lf 909419) (lf 17180983304) (lf 909419) (lf 909419))) (node (node (lf 100615985488019) (lf 900806791725080606) (lf 100615985488019) (lf 100615985488019)) (node (lf 11511056563710617616424) (lf 6715398556030482104350) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 12618104419557713788998) (lf 1130533257969762312) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 135805122822326) (lf 1153051256375050252) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 88255274414891845003001860) (lf 900815587818102830) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309023) (lf 8264961092519480180776) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 16845684774) (lf 8389369941) (lf 8389369941)) (node (lf 3277077) (lf 9076843001849941131286) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3490127) (lf 9002902910864219226148) (lf 4765048839)) (node (lf 11068532865973856010252) (lf 1135019264605519939) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119310502125765) (lf 7527136368864564609070) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798631) (lf 1130531063778312272) (lf 7986798631) (lf 7986798631))) (node (node (lf 95668115988618) (lf 878288799225069596) (lf 8707800060372300988486) (lf 95668115988618)) (node (lf 101716973625493) (lf 9297969746852769595420) (lf 101716973625493) (lf 101716973625493)) (node (lf 7449665551) (lf 7896107289032050409536) (lf 7449665551) (lf 7449665551)) (node (lf 1941737) (lf 7674728314962298044424) (lf 1941737) (lf 1941737))) (node (node (lf 118757323341960) (lf 774711505823563816) (lf 118757323341960) (lf 118757323341960)) (node (lf 516139) (lf 7379517371482252951582) (lf 516139) (lf 516139)) (node (lf 122609976533143) (lf 972862741059141644) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056435) (lf 135249460641806) (lf 2056435) (lf 2056435))) (node (node (lf 88859811120685952352403462) (lf 900827139937992756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 175926223028284) (lf 1008898681950863400) (lf 175926223028284) (lf 175926223028284)) (node (lf 53332555800657) (lf 16846225512) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178789) (lf 134151559610406) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3408175) (lf 114362497499206) (lf 1204357)) (node (lf 57727112224777) (lf 1008906383028650038) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734412128261) (lf 9297969755648862617644) (lf 46734412128261) (lf 46734412128261)) (node (lf 106994141370981130044981282) (lf 828753601303609382) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13490266249) (lf 3375457) (lf 7305793459875714990136) (lf 13490266249)) (node (lf 12819226791) (lf 6346391615862070296604) (lf 12819226791) (lf 12819226791)) (node (lf 8560262138234951729288) (lf 7379517383576880857140) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 140754334613612) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465157) (lf 89620667334684) (lf 9003056057440805912656) (lf 29139004465157)) (node (lf 65424633159703) (lf 8265060165114212745244) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159329734856) (lf 1135019264605585484) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852679253) (lf 7674485122781442850828) (lf 7852679253) (lf 7852679253))) (node (node (lf 990878240020267148) (lf 783720904101576748) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9224227824150015983770) (lf 963857187447930910) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14564384969) (lf 1130537656418992142) (lf 14564384969) (lf 14564384969)) (node (lf 25636487230) (lf 91269397528596) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 134154915053656) (lf 2483101701)) (node (lf 101716168319113) (lf 963875884313002048) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575462789314) (lf 7896107278036934131756) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315726437) (lf 1044936279022436408) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217805837) (lf 3244397) (lf 9003056044246666379320) (lf 42334217805837)) (node (lf 1466419) (lf 7895963154052764991516) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 7896125296833490157620) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484331) (lf 7305586267904576503816) (lf 16980484331) (lf 16980484331))) (node (node (lf 10256777044239291965458) (lf 783713201077731358) (lf 1153055660595642472) (lf 10256777044239291965458)) (node (lf 9076653868811560468630) (lf 9297915704756752678942) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632852) (lf 747682759421771784) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 17181016076) (lf 2023543) (lf 2023543))) (node (node (lf 352291) (lf 963877534184423468) (lf 352291) (lf 352291)) (node (lf 12685058205) (lf 7527055300772736909352) (lf 12685058205) (lf 12685058205)) (node (lf 1728715) (lf 1130494776001740822) (lf 1728715) (lf 1728715)) (node (lf 3514795) (lf 127553416003606) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3260743) (lf 8560036937906308562980) (lf 11074183301)) (node (lf 11745452171) (lf 1008916280780783688) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852101) (lf 810743596075876398) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676901) (lf 140754334285892) (lf 15906676901) (lf 15906676901))) (node (node (lf 3154239499) (lf 3473789) (lf 9076734940747651481668) (lf 3154239499)) (node (lf 64325255864341) (lf 7379481341585722294300) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898132676) (lf 7896107283534492270646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943791) (lf 9002749773083725561864) (lf 16040943791) (lf 16040943791))) (node (node (lf 7896026205551422750854) (lf 89620801552414) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719529) (lf 7895990176750040891422) (lf 106115288719529) (lf 106115288719529)) (node (lf 12618104419007622332438) (lf 140754333794312) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986913337) (lf 9076473702282449567758) (lf 7986913337) (lf 7986913337))) (node (node (lf 99517413499013) (lf 963865983540813870) (lf 99517413499013) (lf 99517413499013)) (node (lf 516127) (lf 8265006128515753967656) (lf 516127) (lf 516127)) (node (lf 8389369885) (lf 13154607172) (lf 8389369885) (lf 8389369885)) (node (lf 3375389) (lf 108862657576996) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3424597) (lf 8781695104366632828964) (lf 13355786375)) (node (lf 130303739125901) (lf 117660831105108) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035271) (lf 9298023799943902789678) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 1130538760359821392) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435940877) (lf 878296495806578716) (lf 8560262136579375169606) (lf 5435940877)) (node (lf 134702859460773) (lf 7896026204447548293148) (lf 134702859460773) (lf 134702859460773)) (node (lf 1504262753647902734) (lf 7896125303430559924288) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 17248886993) (lf 7674737322161552801800) (lf 17248886993) (lf 17248886993))) (node (node (lf 118759605043336) (lf 819747502097350696) (lf 118759605043336) (lf 118759605043336)) (node (lf 11584834534455200006170) (lf 8264961087021922041886) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9076798002144061571222) (lf 1130534357749841932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436585663037500) (lf 6789149494732342476814) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 100617059360903) (lf 107214463991860) (lf 100617059360903) (lf 100617059360903)) (node (lf 17248559295) (lf 6641611587432091074604) (lf 17248559295) (lf 17248559295)) (node (lf 193520556802128) (lf 16846323828) (lf 193520556802128) (lf 193520556802128)) (node (lf 3309861) (lf 108863999754296) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 134153707094086) (lf 1204359)) (node (lf 10920940896786378424328) (lf 1135007169977540662) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 97926681115943859833552900) (lf 819749695819005996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 1130522264866586662) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3490145) (lf 9002893914660080746552) (lf 9597722763)) (node (lf 96218744414351) (lf 7379409283991684235292) (lf 96218744414351) (lf 96218744414351)) (node (lf 630859) (lf 9297978767246163886132) (lf 630859) (lf 630859)) (node (lf 15906726059) (lf 1108019656671526939) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182981059645083369476) (lf 963856087936163868) (lf 1153051260938453072) (lf 10182981059645083369476)) (node (lf 101717107957927) (lf 8265105201110486532124) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704933395) (lf 1008923970718318676) (lf 5704933395) (lf 5704933395)) (node (lf 8389566517) (lf 9002677717688710758412) (lf 8389566517) (lf 8389566517))) (node (node (lf 1302559) (lf 819749701120606252) (lf 1302559) (lf 1302559)) (node (lf 4362575901) (lf 9298122870339612098590) (lf 4362575901) (lf 4362575901)) (node (lf 761931) (lf 1130494775867523092) (lf 761931) (lf 761931)) (node (lf 141304224555201) (lf 118757188632596) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 134155988795496) (lf 4630618117)) (node (lf 15637881001) (lf 1008911876090257472) (lf 15637881001) (lf 15637881001)) (node (lf 1035945575395639430) (lf 7896125292435443646508) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852630117) (lf 1130537659237564472) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049477) (lf 3482023) (lf 1153055657374416952) (lf 95118293049477)) (node (lf 12282405043) (lf 6641602571436743295004) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939107644646129676) (lf 1008905279020630068) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676909) (lf 107761266884616) (lf 15906676909) (lf 15906676909))) (node (node (lf 12282159251) (lf 878300893987373086) (lf 12282159251) (lf 12282159251)) (node (lf 3825655861) (lf 7084324430306089467934) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 1130511267736879112) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 9076680866765797359628) (lf 7986896951) (lf 7986896951))) (node (node (lf 1400995) (lf 1135001675037114412) (lf 1400995) (lf 1400995)) (node (lf 16980091037) (lf 7084360464600666636328) (lf 16980091037) (lf 16980091037)) (node (lf 1663131) (lf 1130522263792844822) (lf 1663131) (lf 1663131)) (node (lf 3211529) (lf 7305658333195195957270) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006706695) (lf 3391821) (lf 9002839860469435924516) (lf 1006706695)) (node (lf 1417261) (lf 112155823800355) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 7084369475098456277038) (lf 48933166948361) (lf 48933166948361)) (node (lf 9003074085041038983332) (lf 1130533262130511942) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 253967) (lf 3383707) (lf 9076770969544670511172) (lf 253967)) (node (lf 93091568025198314593337364) (lf 8264925057125391384604) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854107422429315212) (lf 8265060179407863906358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958125) (lf 8560036922513145774088) (lf 1958125) (lf 1958125))) (node (node (lf 12416376969) (lf 963857187447791646) (lf 12416376969) (lf 12416376969)) (node (lf 12416622761) (lf 7084360459103108497438) (lf 12416622761) (lf 12416622761)) (node (lf 135804653084887) (lf 16845471756) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852597337) (lf 107761669537806) (lf 7852597337) (lf 7852597337))) (node (node (lf 8412490009117514285188) (lf 1135002774548742190) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292335) (lf 7896107275837910876200) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 16845946950) (lf 16980353229) (lf 16980353229)) (node (lf 3490077) (lf 134151425392676) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3359063) (lf 9076897052742051069988) (lf 11208417415)) (node (lf 12684992653) (lf 138549404860500) (lf 12684992653) (lf 12684992653)) (node (lf 128106595147913) (lf 9298059828740921819182) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 1130533263338471512) (lf 16040911015) (lf 16040911015))) (node (node (lf 149538950201356) (lf 810737553593761820) (lf 1153040265150922822) (lf 149538950201356)) (node (lf 9002857885867424759972) (lf 7527136358968959959068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 663629) (lf 1008911876090396736) (lf 663629) (lf 663629)) (node (lf 1153052362330144976) (lf 7969930263337716285448) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1302683) (lf 900812289283219496) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 864777995511398430) (lf 1548443) (lf 1548443)) (node (lf 1777753) (lf 140754333827084) (lf 1777753) (lf 1777753)) (node (lf 141304224719085) (lf 9076626824669780443150) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8486285992611741450374) (lf 1008905279020490804) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153027620231151800) (lf 7527055302971760164908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345490641) (lf 2097179) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309863) (lf 129754720993336) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 108864805060676) (lf 155653)) (node (lf 22542605918217) (lf 864791194952532022) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 6715425585324827770924) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005191888) (lf 891802896575283236) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 4899020805) (lf 3359067) (lf 1153022670817132582) (lf 4899020805)) (node (lf 61026049810471) (lf 1135024764781297750) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 963865983540953134) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 1130533264412213352) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 878307490923020316) (lf 9076897071433748742214) (lf 12013707411)) (node (lf 1499191) (lf 7527172387765978988572) (lf 1499191) (lf 1499191)) (node (lf 5436448841) (lf 918844280784126024) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 9076770936559321677832) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478164980977407000588) (lf 107213658685480) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056383) (lf 900806792530427934) (lf 2056383) (lf 2056383)) (node (lf 5973401673) (lf 1130511268139532302) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513900345000124) (lf 1153035863346249742) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597579) (lf 3473719) (lf 129756331606096) (lf 1597579)) (node (lf 11342766217) (lf 900827140743299136) (lf 11342766217) (lf 11342766217)) (node (lf 1026930679425286276) (lf 7527136367765052981292) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892515) (lf 1130537658029604902) (lf 1892515) (lf 1892515))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 8707800052675719594040) (lf 7453250302387237781643)) (node (lf 1433769) (lf 9297870667660967264284) (lf 1433769) (lf 1433769)) (node (lf 1679437) (lf 8265006135112823734324) (lf 1679437) (lf 1679437)) (node (lf 59930162339885) (lf 5534662808028219293704) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 12147990677) (lf 1134996726765027356) (lf 9076843038133824847960) (lf 12147990677)) (node (lf 135801968418983) (lf 6641584558137745408030) (lf 135801968418983) (lf 135801968418983)) (node (lf 46734814781461) (lf 1130480481410842632) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461493) (lf 108861046964236) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 855771350710796430) (lf 900827139401121836) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094009373) (lf 7527046293573482151976) (lf 4094009373) (lf 4094009373)) (node (lf 1810635) (lf 1130533258775068692) (lf 1810635) (lf 1810635)) (node (lf 3219847) (lf 17181081620) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 17181802604) (lf 9463472261)) (node (lf 3154485291) (lf 918844280247222339) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 1135001672419541036) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 1130517868833275972) (lf 6778560549) (lf 6778560549))) (node (node (lf 918820095354028164) (lf 3539321) (lf 9002902928456405270596) (lf 918820095354028164)) (node (lf 8929043885775664726162) (lf 774704903452196892) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510062301381) (lf 7527136373262611120182) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127393965) (lf 129751499767816) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282159239) (lf 864780749256523806) (lf 12282159239) (lf 12282159239)) (node (lf 4362543157) (lf 8264916051025648255006) (lf 4362543157) (lf 4362543157)) (node (lf 65426781003847) (lf 1130522262853320712) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805928259766) (lf 9002947933666353479692) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 55528894341157) (lf 819750800632234030) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 7084369471799921393704) (lf 4362592287) (lf 4362592287)) (node (lf 8389402717) (lf 16845668388) (lf 8389402717) (lf 8389402717)) (node (lf 3490065) (lf 8560262110191096102934) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617368583) (lf 3359055) (lf 7969885242734605287460) (lf 2617368583)) (node (lf 11068316684945203691532) (lf 1008918477656555596) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333745161) (lf 8264961095818015064110) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986864231) (lf 972891879123910736) (lf 7986864231) (lf 7986864231))) (node (node (lf 783713206178758790) (lf 3539327) (lf 1153055658179723332) (lf 783713206178758790)) (node (lf 134702322573461) (lf 810733700471226396) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436399631) (lf 9298167919530025418806) (lf 5436399631) (lf 5436399631)) (node (lf 1958097) (lf 8560117987306438590472) (lf 1958097) (lf 1958097))) (node (node (lf 14564139157) (lf 1134996726899245086) (lf 14564139157) (lf 14564139157)) (node (lf 499755) (lf 8264952079822667284510) (lf 499755) (lf 499755)) (node (lf 118211661586583) (lf 1130512367516958732) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693418338862694456) (lf 129751902421006) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 88859811120685952419553314) (lf 864790088998453300) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187619047702584) (lf 8265060171711282511912) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321375) (lf 14496784472) (lf 15101321375) (lf 15101321375)) (node (lf 3473695) (lf 114360350015526) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 134153572876356) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 963870386754863158) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 810742496564248620) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909264) (lf 1098968476816801819) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 13490004103) (lf 3490139) (lf 1153049059096592422) (lf 13490004103)) (node (lf 11142328850567594852366) (lf 1135030259721961539) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560262142083443769540) (lf 9298122879135705120814) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 140754334580840) (lf 15638257865) (lf 15638257865))) (node (node (lf 29139004465171) (lf 918823944650850332) (lf 9076770976141740277840) (lf 29139004465171)) (node (lf 65424767508503) (lf 9298059818845317169180) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027432137) (lf 1135017065582329928) (lf 14027432137) (lf 14027432137)) (node (lf 9224480056519836713138) (lf 78074720927756) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 103914386137229) (lf 1008913530189774888) (lf 103914386137229) (lf 103914386137229)) (node (lf 1400987) (lf 7896125284738862252062) (lf 1400987) (lf 1400987)) (node (lf 6510288969) (lf 1130533258372415502) (lf 6510288969) (lf 6510288969)) (node (lf 25636552814) (lf 1153055654555844622) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 1089541) (lf 3440955) (lf 17181573200) (lf 1089541)) (node (lf 12416524453) (lf 105564055699520) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821732469624815622) (lf 9298023798844391161900) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 1130512370469748792) (lf 1990851) (lf 1990851))) (node (node (lf 3020136461) (lf 3211625) (lf 8560262128882793775160) (lf 3020136461)) (node (lf 1581229) (lf 7379454319987958022172) (lf 1581229) (lf 1581229)) (node (lf 44535388872717) (lf 8265042163909842763828) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429720636300764741676) (lf 1152999579059339272) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1237015) (lf 774708756708950046) (lf 1153055659521900632) (lf 1237015)) (node (lf 9076653869361651925142) (lf 7527028273677414498334) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 10402988040) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615604) (lf 130851279847436) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 8191210140077751713934) (lf 94563637682220) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559197) (lf 6641611585233067819048) (lf 12953559197) (lf 12953559197)) (node (lf 1827019) (lf 140754333892628) (lf 1827019) (lf 1827019)) (node (lf 3449251) (lf 91269531746326) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 17181868148) (lf 10000375941)) (node (lf 11745468587) (lf 963880277192015939) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 7084360467899201519662) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241445) (lf 1130534361507938372) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453707908) (lf 3391869) (lf 8560226106682844512324) (lf 918828892453707908)) (node (lf 29140480991253) (lf 6641611578635998052380) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306960629957) (lf 9298023804341949300790) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960495) (lf 6125057697579801018376) (lf 7449960495) (lf 7449960495))) (node (node (lf 118208171532435) (lf 900827138461597726) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719541) (lf 7084333437505344225310) (lf 106115288719541) (lf 106115288719541)) (node (lf 12617969311018801217558) (lf 1130534357481406472) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1112522164304265398) (lf 82472901722126) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 88255274414894044026257412) (lf 918829992434565166) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516151) (lf 9297978760649094119464) (lf 516151) (lf 516151)) (node (lf 6241820701) (lf 12349300792) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 9076897045045469675542) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9597689991) (lf 3539279) (lf 9076689887159191650340) (lf 9597689991)) (node (lf 11611234469) (lf 1135019269370642508) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147973) (lf 864786791604420654) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 1130533262801600592) (lf 6912794663) (lf 6912794663))) (node (node (lf 95668115988614) (lf 756694358065217564) (lf 9002947965552190685254) (lf 95668115988614)) (node (lf 134702591025317) (lf 7084369465202851627036) (lf 134702591025317) (lf 134702591025317)) (node (lf 1504262754050588742) (lf 8265042170506912530496) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 17248919761) (lf 7969876220142187741192) (lf 17248919761) (lf 17248919761))) (node (node (lf 118759605059732) (lf 878296496611885096) (lf 118759605059732) (lf 118759605059732)) (node (lf 516123) (lf 7527091324072197799966) (lf 516123) (lf 516123)) (node (lf 135804116066455) (lf 1130522263121756172) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 17181032462) (lf 2056427) (lf 2056427))) (node (node (lf 100617059377319) (lf 918833290969448500) (lf 100617059377319) (lf 100617059377319)) (node (lf 175926223028280) (lf 1134999473396285480) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401323098192) (lf 16846258284) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195173) (lf 135251071254566) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 118760544075846) (lf 1335429)) (node (lf 57728185999369) (lf 1008906378532118582) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115943860034904130) (lf 7084369473998944649260) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892581) (lf 1130504672680280102) (lf 1892581) (lf 1892581))) (node (node (lf 900812293645844612) (lf 3408225) (lf 7674728341350577111096) (lf 900812293645844612)) (node (lf 11745419407) (lf 6420178592157042720796) (lf 11745419407) (lf 11745419407)) (node (lf 8560262142083443769480) (lf 819754093865517108) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 1130537662861443182) (lf 7315742763) (lf 7315742763))) (node (node (lf 46732801187861) (lf 85767544659996) (lf 9076843033735778336848) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 963856087936303132) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728595) (lf 8265105227498765598796) (lf 1728595) (lf 1728595)) (node (lf 7852679221) (lf 8781289767206029213708) (lf 7852679221) (lf 7852679221))) (node (node (lf 990895282651873428) (lf 810742501865848876) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548349) (lf 1008893184392724510) (lf 1548349) (lf 1548349)) (node (lf 15101272265) (lf 1130538755930636302) (lf 15101272265) (lf 15101272265)) (node (lf 210014640652350) (lf 101165002326036) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 135254426697816) (lf 4630585349)) (node (lf 128105521160357) (lf 963875879145463872) (lf 128105521160357) (lf 128105521160357)) (node (lf 963880284776317062) (lf 8265042159511796252716) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852597349) (lf 1130531062167699512) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049483) (lf 3309933) (lf 9076843020541638803512) (lf 95118293049483)) (node (lf 3691421747) (lf 8264898035527627112476) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947140) (lf 8265060178308352278580) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726061) (lf 90169080578056) (lf 15906726061) (lf 15906726061))) (node (node (lf 10256777044238822162438) (lf 878297595452440606) (lf 1153056760107286632) (lf 10256777044238822162438)) (node (lf 1515577) (lf 6420241643651337650206) (lf 1515577) (lf 1515577)) (node (lf 102762974708232082422267924) (lf 1130494775062216712) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974935) (lf 6789140486433576091660) (lf 974935) (lf 974935))) (node (node (lf 417827) (lf 1008900885470511148) (lf 417827) (lf 417827)) (node (lf 16980091061) (lf 783718699776720936) (lf 16980091061) (lf 16980091061)) (node (lf 2056403) (lf 1130504671606538262) (lf 2056403) (lf 2056403)) (node (lf 3547567) (lf 134150485868566) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 9002758795676143108132) (lf 13221666949)) (node (lf 15772016811) (lf 1135017068199903304) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 7896017207143898185774) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 1130517868967493702) (lf 16443547845) (lf 16443547845))) (node (node (lf 2080497671) (lf 3506557) (lf 1153035866970128452) (lf 2080497671)) (node (lf 64324987297813) (lf 7527055294175667142684) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117504253868195217548) (lf 8265042165009354391606) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 1153011673687425032) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659209) (lf 86867056287774) (lf 10134659209) (lf 10134659209)) (node (lf 12953526455) (lf 8264925058224903012382) (lf 12953526455) (lf 12953526455)) (node (lf 119311441748167) (lf 1130481581190922252) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986815065) (lf 90169483231246) (lf 7986815065) (lf 7986815065))) (node (node (lf 125906229502117) (lf 1008901984982138926) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 9298023796645367906344) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 16845930564) (lf 15101305037) (lf 15101305037)) (node (lf 3391773) (lf 114360215797796) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134610055) (lf 3473749) (lf 9003056033251550101540) (lf 10134610055)) (node (lf 12684992677) (lf 123156241842260) (lf 12684992677) (lf 12684992677)) (node (lf 114912455614601) (lf 7527172397661583638574) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 140754334384208) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435940873) (lf 783715955829489692) (lf 8781623065464292442182) (lf 5435940873)) (node (lf 134702859460757) (lf 8264961085922410414108) (lf 134702859460757) (lf 134702859460757)) (node (lf 1712209) (lf 8265060184905422045248) (lf 1712209) (lf 1712209)) (node (lf 2105577) (lf 7969885227341442498568) (lf 2105577) (lf 2105577))) (node (node (lf 237595) (lf 878301994170105896) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 9297978755151535980574) (lf 1564861) (lf 1564861)) (node (lf 9076770979996205891734) (lf 1130537656284774412) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436585662906428) (lf 7674593210272011567118) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 127005875364007) (lf 963869287243235380) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559225) (lf 6715398563727063498796) (lf 12953559225) (lf 12953559225)) (node (lf 193520556769360) (lf 16509747227) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162407) (lf 114361557975096) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 135253218738246) (lf 1335431)) (node (lf 11342766245) (lf 1135014320695902262) (lf 11342766245) (lf 11342766245)) (node (lf 125907840344261) (lf 7896026213243641315372) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 1044926383417786406) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 3514795) (lf 7674737348549831868472) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 7526983236581629083676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772262603) (lf 7379562419573154644020) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 1130538762775740532) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537312403) (lf 963877533110681628) (lf 1153052360450097232) (lf 10537312403)) (node (lf 105015777091751) (lf 9298122869240100470812) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309215443) (lf 1135024762163740756) (lf 16309215443) (lf 16309215443)) (node (lf 7852564533) (lf 90169349013516) (lf 7852564533) (lf 7852564533))) (node (node (lf 1288046537603203086) (lf 878301994438541356) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 8389140541) (lf 9298167906335885885470) (lf 8389140541) (lf 8389140541)) (node (lf 680011) (lf 1130504671472320532) (lf 680011) (lf 680011)) (node (lf 17248821441) (lf 127553281785876) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 135255500439656) (lf 2483200005)) (node (lf 15637749897) (lf 1008913531800387648) (lf 15637749897) (lf 15637749897)) (node (lf 1646665) (lf 8265060173910305767468) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 1130538758749208632) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093893) (lf 3539315) (lf 1153056756886061112) (lf 112710479093893)) (node (lf 12148170899) (lf 6715389547731715719196) (lf 12148170899) (lf 12148170899)) (node (lf 114912724082829) (lf 1135006070466052148) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484301) (lf 108860778528776) (lf 16980484301) (lf 16980484301))) (node (node (lf 14429642899) (lf 819744752982736926) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558569) (lf 7379472335485979164702) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106587207) (lf 1130512367248523272) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 1153029266142167052) (lf 7986667575) (lf 7986667575))) (node (node (lf 1466531) (lf 1135001672419401772) (lf 1466531) (lf 1466531)) (node (lf 9298023808193998979228) (lf 7379508369780556333096) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9224371956932425629850) (lf 1130531059885998102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293449) (lf 7674737329858134196246) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543577607) (lf 3440973) (lf 9076626836764408348708) (lf 1543577607)) (node (lf 24741897609229) (lf 112161125466188) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 7379517380278345973806) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 1130534361642156102) (lf 1892455) (lf 1892455))) (node (node (lf 385039) (lf 3408255) (lf 1153040265016705092) (lf 385039)) (node (lf 93091568025198314593222676) (lf 9297942725255005323292) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707854109071898083468) (lf 1008906378532257846) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248936169) (lf 9002758780282980319240) (lf 17248936169) (lf 17248936169))) (node (node (lf 14563860617) (lf 963877533244899358) (lf 14563860617) (lf 14563860617)) (node (lf 12953526441) (lf 7379508364282998194206) (lf 12953526441) (lf 12953526441)) (node (lf 135804250415303) (lf 1130494775330652172) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852597305) (lf 108861181181966) (lf 7852597305) (lf 7852597305))) (node (node (lf 8412526037914533249156) (lf 1135002771931029550) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292319) (lf 8265042157312772997160) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 13959299099) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 135250937036836) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3408215) (lf 7674674288259443916838) (lf 13355901063)) (node (lf 15906218125) (lf 138546787287107) (lf 15906218125) (lf 15906218125)) (node (lf 119311039013061) (lf 918829987132964910) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781959) (lf 1130534362850115672) (lf 16577781959) (lf 16577781959))) (node (node (lf 149538950201352) (lf 819744752848519196) (lf 9003056051943247773766) (lf 149538950201352)) (node (lf 9002857885867424759956) (lf 864776895999770652) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223433) (lf 1135012667535818816) (lf 6510223433) (lf 6510223433)) (node (lf 1990771) (lf 8560226073697495678984) (lf 1990771) (lf 1990771))) (node (node (lf 1269907) (lf 900827139132686376) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 7896071241543333707806) (lf 2056381) (lf 2056381)) (node (lf 53332287348821) (lf 10403037198) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224719037) (lf 7969876223440722624526) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8486322021408760414342) (lf 1008913530995081268) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565315) (lf 783720898799976492) (lf 565315) (lf 565315)) (node (lf 123709890961617) (lf 2097307) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326247) (lf 130854232637496) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155655) (lf 3375405) (lf 114362363281476) (lf 155655)) (node (lf 57727112241189) (lf 864791188510081078) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630403) (lf 7084360466799689891884) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 1130512369127571492) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 4899282953) (lf 3391835) (lf 7674728331454972461094) (lf 4899282953)) (node (lf 61026049777679) (lf 1135024762163740739) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311039013001) (lf 1008901980485746734) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274537) (lf 1130534363923857512) (lf 7047274537) (lf 7047274537))) (node (node (lf 14161207443) (lf 900809546141335580) (lf 1153055658313941062) (lf 14161207443)) (node (lf 31339772796967) (lf 900805693018800156) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510223437) (lf 8265060189303468556360) (lf 6510223437) (lf 6510223437)) (node (lf 16443662547) (lf 1153040260990173192) (lf 16443662547) (lf 16443662547))) (node (node (lf 10478164998020038606868) (lf 963877533915988008) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 8265042151815214858270) (lf 1466539) (lf 1466539)) (node (lf 53332287332425) (lf 1130512367651176462) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445872513899808129212) (lf 8781623034677966864398) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335443) (lf 3277113) (lf 130855843250256) (lf 1335443)) (node (lf 15637749927) (lf 918839888039215168) (lf 15637749927) (lf 15637749927)) (node (lf 1026932878448541828) (lf 864785692092792876) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990891) (lf 1130538757541249062) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3309923) (lf 9002947957855609290808) (lf 1155085)) (node (lf 1581231) (lf 6346436651858344083484) (lf 1581231) (lf 1581231)) (node (lf 44535388921925) (lf 9298023803242437673012) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792233005) (lf 78074452492296) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12147925125) (lf 1134992876326379548) (lf 1153049062452035672) (lf 12147925125)) (node (lf 135801968320663) (lf 6715371534432717832222) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327403610181) (lf 1130481580922486792) (lf 64327403610181) (lf 64327403610181)) (node (lf 138554908754148) (lf 114358605185036) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 999886538786652302) (lf 918828892922937388) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8389107757) (lf 774711500521963560) (lf 8389107757) (lf 8389107757)) (node (lf 2056413) (lf 1130534358286712852) (lf 2056413) (lf 2056413)) (node (lf 3260675) (lf 7969885233938512265236) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 135255903092846) (lf 10000343173)) (node (lf 3154468875) (lf 918844288233209928) (lf 3154468875) (lf 3154468875)) (node (lf 48933703852103) (lf 8265105209906579554348) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906709733) (lf 1130522266879852612) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828891447050372) (lf 3187075) (lf 9076689904751377694788) (lf 918828891447050372)) (node (lf 1482805) (lf 7895981168451274506268) (lf 1482805) (lf 1482805)) (node (lf 130306155323589) (lf 864791189650931766) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298226494919463764140) (lf 134149546344456) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429642887) (lf 864777994370547742) (lf 14429642887) (lf 14429642887)) (node (lf 3825639465) (lf 9297933719155262193694) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003799) (lf 1044920334828765192) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805928128694) (lf 1153035863212032012) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 88253503491431971867082756) (lf 864786796906020910) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 532543) (lf 7379517376979811090472) (lf 532543) (lf 532543)) (node (lf 6510321693) (lf 11140382747) (lf 6510321693) (lf 6510321693)) (node (lf 3522833) (lf 9002983967960930648086) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617434119) (lf 3408207) (lf 8560181053094384680996) (lf 2617434119)) (node (lf 11068532857727317475340) (lf 1008918473160097859) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 99135754527527676485877828) (lf 9297978763947629002798) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 1130522267685158992) (lf 7449927719) (lf 7449927719))) (node (node (lf 86871016292486) (lf 734173611149213724) (lf 7969930297422576746566) (lf 86871016292486)) (node (lf 103916265447589) (lf 7896017197248293535772) (lf 103916265447589) (lf 103916265447589)) (node (lf 7449747471) (lf 7527172407557188288576) (lf 7449747471) (lf 7449747471)) (node (lf 17248919785) (lf 1153022668803866632) (lf 17248919785) (lf 17248919785))) (node (node (lf 14564139145) (lf 1134993975838007326) (lf 14564139145) (lf 14564139145)) (node (lf 499739) (lf 9297969747952281223198) (lf 499739) (lf 499739)) (node (lf 135804116164759) (lf 936833944040112140) (lf 135804116164759) (lf 135804116164759)) (node (lf 1693417238545760312) (lf 130851414065166) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 88859811084653856798556166) (lf 900818892459933748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702584) (lf 9298077839840896450600) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14967038111) (lf 16846094424) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 118758396592166) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3506477) (lf 135253084520516) (lf 1106053)) (node (lf 31338833158153) (lf 963870381587324982) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412161093) (lf 7896017206044386557996) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214430691536) (lf 1130537657895387172) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 11342520453) (lf 3539291) (lf 9076897053841562697766) (lf 11342520453)) (node (lf 11142328850567594819598) (lf 1135030264486920288) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7969930299079227113608) (lf 9298167915131978907694) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638012073) (lf 1130534364192292972) (lf 15638012073) (lf 15638012073))) (node (node (lf 46731190509587) (lf 918820090991370268) (lf 1153040265822011472) (lf 46731190509587)) (node (lf 30239992635415) (lf 918820091528314908) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101206733) (lf 963882476215369804) (lf 15101206733) (lf 15101206733)) (node (lf 2007157) (lf 6124958620587021942796) (lf 2007157) (lf 2007157))) (node (node (lf 121506572181645) (lf 1134999476013858856) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056363) (lf 8265060166213724373022) (lf 2056363) (lf 2056363)) (node (lf 123709622509769) (lf 1071941932995690510) (lf 123709622509769) (lf 123709622509769)) (node (lf 210014640652350) (lf 1153056754067488782) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 872488965) (lf 3473723) (lf 127557845188696) (lf 872488965)) (node (lf 11342749833) (lf 105558753960000) (lf 11342749833) (lf 11342749833)) (node (lf 127008023060679) (lf 7527172396562072010796) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990819) (lf 1130517868027969592) (lf 1990819) (lf 1990819))) (node (node (lf 5167620109) (lf 3309929) (lf 9002983986652628320312) (lf 5167620109)) (node (lf 1581225) (lf 7527028272577902870556) (lf 1581225) (lf 1581225)) (node (lf 59928820162573) (lf 9298059832039456702516) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788191944845393964) (lf 81372987424776) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 47832447049751) (lf 774706001822973982) (lf 1153056759033544792) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 756691604454309918) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632900) (lf 16845438984) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041812513980596) (lf 134149814779916) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 303139) (lf 107213927120940) (lf 303139) (lf 303139)) (node (lf 16980123837) (lf 7084333443002902364200) (lf 16980123837) (lf 16980123837)) (node (lf 2056415) (lf 10403102742) (lf 2056415) (lf 2056415)) (node (lf 3457285) (lf 108861718052886) (lf 3457285) (lf 3457285)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 17181884534) (lf 11074117765)) (node (lf 11611234443) (lf 963880284506996808) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 7379508373079091216430) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443613413) (lf 1130537660042870852) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3416479) (lf 8707800059272789360708) (lf 1171471)) (node (lf 31339638464533) (lf 6715398554930970476572) (lf 31339638464533) (lf 31339638464533)) (node (lf 121509793800333) (lf 7527172402059630149686) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 6789140484234552836104) (lf 7449927727) (lf 7449927727))) (node (node (lf 100615985488007) (lf 918823944785068062) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974313) (lf 7379481342685233922078) (lf 101717107974313) (lf 101717107974313)) (node (lf 12618104419557713788950) (lf 1130537656016338952) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986913385) (lf 6789077437138304417806) (lf 7986913385) (lf 7986913385))) (node (node (lf 99517413531813) (lf 918829986596020270) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 7527136365566029725736) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 16845832248) (lf 8389369933) (lf 8389369933)) (node (lf 3211543) (lf 91270471270436) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10134560903) (lf 3375445) (lf 8781623046772594769956) (lf 10134560903)) (node (lf 11611234445) (lf 117658683621460) (lf 11611234445) (lf 11611234445)) (node (lf 110514274869385) (lf 7896071250339426730030) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 1130534362313244752) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206178758790) (lf 774708756574732316) (lf 9076734941847163109446) (lf 783713206178758790)) (node (lf 134702591025301) (lf 7379517370382741323804) (lf 134702591025301) (lf 134702591025301)) (node (lf 1504246260973486094) (lf 9298059838636526469184) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 2105581) (lf 8560172030501967134728) (lf 2105581) (lf 2105581))) (node (node (lf 972878684649324680) (lf 783718705078321192) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 417835) (lf 819741999237611550) (lf 417835) (lf 417835)) (node (lf 9076798002144061571270) (lf 1130531059214909452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 6125057700878335901710) (lf 2072701) (lf 2072701))) (node (node (lf 100616656707719) (lf 98966985932852) (lf 100616656707719) (lf 100616656707719)) (node (lf 175926223011896) (lf 8265105207707556298792) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401323098192) (lf 16846274670) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3227941) (lf 17181229094) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3522863) (lf 127556637229126) (lf 1597573)) (node (lf 10920724715757726105608) (lf 1008913531129298998) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 97926681079912863791333380) (lf 7379517379178834346028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 1130511269750145062) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 3440993) (lf 7969876246530466807864) (lf 1138699)) (node (lf 16040452263) (lf 6641539521041959993372) (lf 16040452263) (lf 16040452263)) (node (lf 8560262142083443753096) (lf 7896026217641687826484) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 1130538762373087342) (lf 7449960491) (lf 7449960491))) (node (node (lf 46732801122309) (lf 107212853379100) (lf 1153049061915164752) (lf 46732801122309)) (node (lf 93696104730989123407855638) (lf 1008892084881096732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839167571) (lf 9298122895628379537484) (lf 5839167571) (lf 5839167571)) (node (lf 64329148440629) (lf 81373255860236) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 990895282651873420) (lf 810742495423397932) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575925) (lf 1134993975838146590) (lf 4362575925) (lf 4362575925)) (node (lf 123159866687688) (lf 140754333843470) (lf 123159866687688) (lf 123159866687688)) (node (lf 17249050849) (lf 107762072190996) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 17181638744) (lf 1409392645)) (node (lf 128104447385737) (lf 963877535526600768) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035937878814244998) (lf 9298059827641410191404) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047258181) (lf 1130533261190987832) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093899) (lf 3342701) (lf 1153049060304551992) (lf 112710479093899)) (node (lf 7717953587) (lf 9297915703657241051164) (lf 7717953587) (lf 7717953587)) (node (lf 100344237589254090412032012) (lf 9298077846437966217268) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639725) (lf 91268592222216) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10256777044239291965446) (lf 810737553727979550) (lf 1153056760912593012) (lf 10256777044239291965446)) (node (lf 35737953558581) (lf 6641602572536254922782) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726246480931749908) (lf 828747552714588168) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974903) (lf 7674593209172499939340) (lf 974903) (lf 974903))) (node (node (lf 1351843) (lf 1008900880973979692) (lf 1351843) (lf 1351843)) (node (lf 12684992669) (lf 8264925063722461151272) (lf 12684992669) (lf 12684992669)) (node (lf 1728667) (lf 1130511268676403222) (lf 1728667) (lf 1728667)) (node (lf 3383707) (lf 135249997512726) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 3375433) (lf 1153012775078117412) (lf 13221798021)) (node (lf 15771984011) (lf 1135017065582231619) (lf 15771984011) (lf 15771984011)) (node (lf 44535120437257) (lf 8264952088618760306734) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 1130522267014070342) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154239495) (lf 3539325) (lf 8560262135479863541828) (lf 3154239495)) (node (lf 93089501971846011145191444) (lf 783712102706954268) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707800064226900869260) (lf 9298059833138968330294) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877742) (lf 6789149491433807593480) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12416376981) (lf 107212987596830) (lf 12416376981) (lf 12416376981)) (node (lf 12416639145) (lf 9297942726354516951070) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415315) (lf 1130484879725854732) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986815033) (lf 91268994875406) (lf 7986815033) (lf 7986815033))) (node (node (lf 6641602578041397330052) (lf 1008901980485607470) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575599) (lf 7527172394363048755240) (lf 12953575599) (lf 12953575599)) (node (lf 16980386013) (lf 13288128539) (lf 16980386013) (lf 16980386013)) (node (lf 3440925) (lf 118758262374436) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3490133) (lf 1153049058962374692) (lf 11208351879)) (node (lf 11611185293) (lf 123151745450051) (lf 11611185293) (lf 11611185293)) (node (lf 128107668906183) (lf 900815588623450158) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577847527) (lf 1044953871208480856) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435924489) (lf 783712101566103580) (lf 9002983994349209714758) (lf 5435924489)) (node (lf 134702322458773) (lf 9297978754052024352796) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436448841) (lf 9298077853035035983936) (lf 5436448841) (lf 5436448841)) (node (lf 1908945) (lf 8560181037701221892104) (lf 1908945) (lf 1908945))) (node (node (lf 253979) (lf 864783498371137576) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 7379562407478526738462) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061472918) (lf 1130538755796418572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436585126035516) (lf 8560036925811680657422) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 6715398561535624495238) (lf 963877534721294388) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17248559293) (lf 7084333445201925619756) (lf 17248559293) (lf 17248559293)) (node (lf 123710025179345) (lf 16510050422) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211559) (lf 118759604551736) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 17181491270) (lf 1597575)) (node (lf 101716168335525) (lf 900825483422728227) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026932878649893058) (lf 8264961094718503436332) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925351) (lf 1130531060959739942) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 3539297) (lf 8560181064089500958776) (lf 13624254603)) (node (lf 12953444525) (lf 711654508668895260) (lf 12953444525) (lf 12953444525)) (node (lf 13758980235) (lf 7527136372163099492404) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 140754334679156) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12147925139) (lf 1008895937198424092) (lf 9076897076931306881104) (lf 12147925139)) (node (lf 101717107859607) (lf 9298167905236374257692) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134419) (lf 1135030259721961556) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 91268860657676) (lf 7852433461) (lf 7852433461))) (node (node (lf 1288063580369010710) (lf 864785697394393132) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4094074925) (lf 6715389554328785485864) (lf 4094074925) (lf 4094074925)) (node (lf 1558296054108602394) (lf 1130517865612050452) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 141304157438144) (lf 130851816718356) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 17181769832) (lf 4630683653)) (node (lf 128105521160329) (lf 1135012670153392192) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453701) (lf 9298077842039919706156) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693605) (lf 140754334187576) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835717) (lf 3252619) (lf 7674737355146901635140) (lf 112711552835717)) (node (lf 16308936883) (lf 7084324429206577840156) (lf 16308936883) (lf 16308936883)) (node (lf 130305886871749) (lf 8265105214304626065460) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980484269) (lf 114358336749576) (lf 16980484269) (lf 16980484269))) (node (node (lf 10671546503) (lf 819741998096760862) (lf 10671546503) (lf 10671546503)) (node (lf 4362543159) (lf 7527046288075924013086) (lf 4362543159) (lf 4362543159)) (node (lf 65426915254343) (lf 936833943771676680) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805995245751) (lf 9002902897670079692812) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351717) (lf 1135014320024813612) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 7527082322370501181480) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1130534358420930582) (lf 1810525) (lf 1810525)) (node (lf 3375377) (lf 8560181045397803286550) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3457357) (lf 1153022670682914852) (lf 2617319431)) (node (lf 59926403964965) (lf 112155823800387) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333810761) (lf 7527091332868290822190) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449944167) (lf 1130537660177088582) (lf 7449944167) (lf 7449944167))) (node (node (lf 3154370575) (lf 3441023) (lf 9003056050843736145988) (lf 3154370575)) (node (lf 101716973740197) (lf 6715425576528734748700) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436432455) (lf 1135007169977679926) (lf 5436432455) (lf 5436432455)) (node (lf 1958121) (lf 1153012773199069192) (lf 1958121) (lf 1958121))) (node (node (lf 14564139159) (lf 1008895937332641822) (lf 14564139159) (lf 14564139159)) (node (lf 864792845495992488) (lf 7527082316872943042590) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311441649815) (lf 1130504670935449612) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852466233) (lf 114358739402766) (lf 7852466233) (lf 7852466233))) (node (node (lf 8412526040113556504708) (lf 819754099167117364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 9298059825442386935848) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 13959913552) (lf 16980353181) (lf 16980353181)) (node (lf 3359007) (lf 17181212708) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 8560118003799113007142) (lf 13356032135)) (node (lf 130303739076749) (lf 138551552344148) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035269) (lf 7896125293534955274286) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 1130537661385048152) (lf 16577781927) (lf 16577781927))) (node (node (lf 149538950184968) (lf 819740898585133084) (lf 9076843028238220197958) (lf 149538950184968)) (node (lf 9002839869819446395028) (lf 7896071240443822080028) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 663625) (lf 8265105220901695832128) (lf 663625) (lf 663625)) (node (lf 7986913395) (lf 8707800026287440527368) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269899) (lf 918826693899681832) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 8265006123018195828766) (lf 1564851) (lf 1564851)) (node (lf 48934106603593) (lf 16845488142) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664527037) (lf 9076680867865308987406) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8486322024707295297670) (lf 1135006073083625524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581699) (lf 7895990184446622285868) (lf 581699) (lf 581699)) (node (lf 141302345474265) (lf 2097403) (lf 141302345474265) (lf 141302345474265)) (node (lf 3375401) (lf 134152767569976) (lf 3375401) (lf 3375401)))))) (node (node (node (node (node (lf 548871) (lf 3391789) (lf 118760409858116) (lf 548871)) (node (lf 31338833174537) (lf 900819985864613942) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663171) (lf 7379508371979579588652) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942040) (lf 1130533259848810532) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9740205152082650513412) (lf 3440987) (lf 1153035864956862502) (lf 9740205152082650513412)) (node (lf 11142112669538808283150) (lf 1135024766928781398) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107132035209) (lf 1135002771931168814) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047028777) (lf 1130537662458789992) (lf 7047028777) (lf 7047028777))) (node (node (lf 7748434236364146507923) (lf 900805692213452828) (lf 8560262142076933308496) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 7896107269240841109532) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223433) (lf 9298077857433082495048) (lf 6510223433) (lf 6510223433)) (node (lf 16443662515) (lf 9003056017858387312648) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478164998020038606860) (lf 1008898686447255592) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466523) (lf 9298059819944828796958) (lf 1466523) (lf 1466523)) (node (lf 6510288981) (lf 1130517865209397262) (lf 6510288981) (lf 6510288981)) (node (lf 9335178535360133824700) (lf 1153040261392826382) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597587) (lf 3359035) (lf 134154378182736) (lf 1597587)) (node (lf 101716168335497) (lf 918839882200670272) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630279) (lf 7896071249239915102252) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 140754334040102) (lf 1925315) (lf 1925315))) (node (node (lf 24740957888523) (lf 3342691) (lf 9076734934150581715000) (lf 24740957888523)) (node (lf 12953428137) (lf 6715371533333206204444) (lf 12953428137) (lf 12953428137)) (node (lf 59928551710789) (lf 7527172400960118521908) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845590604) (lf 6124958618387998687240) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 99516339626117) (lf 1135014318951071772) (lf 1153051261475323992) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 7084306415907579953182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972254741) (lf 1130484879457419272) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980596) (lf 118756651761676) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 999903581552459926) (lf 918841537910636588) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107741) (lf 8264916056523206393896) (lf 8389107741) (lf 8389107741)) (node (lf 1810587) (lf 1130537656821645332) (lf 1810587) (lf 1810587)) (node (lf 3326211) (lf 9076734914359372414996) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 17181818990) (lf 11074084997)) (node (lf 7181033515) (lf 109956800512067) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874311) (lf 9298122878036193493036) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 1130531062973005892) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828892453707914) (lf 3219847) (lf 1153030369411907652) (lf 918828892453707914)) (node (lf 31339638579237) (lf 8264916049926136627228) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724033677) (lf 7896071254737473241142) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 135249057988616) (lf 1957999) (lf 1957999))) (node (node (lf 14429905047) (lf 878307491057238046) (lf 14429905047) (lf 14429905047)) (node (lf 4362543145) (lf 6641611579735509680158) (lf 4362543145) (lf 4362543145)) (node (lf 65426780905495) (lf 1130531058946473992) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 1153040261258608652) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 88255274378863047984037892) (lf 864786790463569966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 7527091329569755938856) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 11141341222) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 1153040261929697302) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764917767) (lf 3457359) (lf 8781541981979301953572) (lf 4764917767)) (node (lf 11068532865973856059404) (lf 1008918479804039244) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912455614661) (lf 7379562416274619760686) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 1044949473161969744) (lf 7986798663) (lf 7986798663))) (node (node (lf 95667109314694) (lf 711654507528044572) (lf 8560226107782356140102) (lf 95667109314694)) (node (lf 134702859493557) (lf 8264952078723155656732) (lf 134702859493557) (lf 134702859493557)) (node (lf 7449698375) (lf 900825484228100160) (lf 7449698375) (lf 7449698375)) (node (lf 15906709713) (lf 7305793433487435923464) (lf 15906709713) (lf 15906709713))) (node (node (lf 101165137297544) (lf 1135014319085289502) (lf 101165137297544) (lf 101165137297544)) (node (lf 516147) (lf 7084369466302363254814) (lf 516147) (lf 516147)) (node (lf 135804653068487) (lf 1130517865075179532) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072827) (lf 134149948997646) (lf 2072827) (lf 2072827))) (node (node (lf 88859811120682653817520134) (lf 900818886352986164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047702584) (lf 963862685006069800) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 15570526312) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 127554489745446) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 17181474884) (lf 1138821)) (node (lf 57728185999397) (lf 963877534855512118) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734143692805) (lf 8264952087519248678956) (lf 46734143692805) (lf 46734143692805)) (node (lf 876645) (lf 1130538757407031332) (lf 876645) (lf 876645))) (node (node (lf 13490004101) (lf 3318163) (lf 1153056755678101542) (lf 13490004101)) (node (lf 11745452199) (lf 6198817663272125448220) (lf 11745452199) (lf 11745452199)) (node (lf 8560226109437932765320) (lf 7084369478396991160372) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1049465172316979368) (lf 1130537662727225452) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46732801122323) (lf 918841536836894748) (lf 8707908152260916215888) (lf 46732801122323)) (node (lf 65425170161703) (lf 7896125283639350624284) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101206729) (lf 1008918473160163404) (lf 15101206729) (lf 15101206729)) (node (lf 8389566579) (lf 6789041407241773760524) (lf 8389566579) (lf 8389566579))) (node (node (lf 846763051944411276) (lf 1135014319756378152) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056347) (lf 9298077834343338311710) (lf 2056347) (lf 2056347)) (node (lf 15101272279) (lf 1130534357884059662) (lf 15101272279) (lf 15101272279)) (node (lf 25636552766) (lf 90169885884436) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 130856380121176) (lf 1409359877)) (node (lf 15637749925) (lf 107215269298240) (lf 15637749925) (lf 15637749925)) (node (lf 118210990497927) (lf 900814489111822380) (lf 118210990497927) (lf 118210990497927)) (node (lf 8929278100447367282850) (lf 1130522266074546232) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5167751181) (lf 3195245) (lf 9076770962947600744504) (lf 5167751181)) (node (lf 105564794618024) (lf 756690504942682140) (lf 105564794618024) (lf 105564794618024)) (node (lf 59929625468997) (lf 918833285667848244) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788191944442740780) (lf 6124994647185017716744) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10256777031044682629126) (lf 783715955963707422) (lf 9076897090125446414440) (lf 10256777031044682629126)) (node (lf 9076653869361651826838) (lf 8264898036627138740254) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762089264516544363790356) (lf 1130493675550572552) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 138554908639412) (lf 135249326424076) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 319523) (lf 963864889196724268) (lf 319523) (lf 319523)) (node (lf 12685058221) (lf 7379481348182792060968) (lf 12685058221) (lf 12685058221)) (node (lf 1826971) (lf 16845553686) (lf 1826971) (lf 1826971)) (node (lf 3482023) (lf 118757322850326) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 6789149506826970382372) (lf 13221601413)) (node (lf 15772000427) (lf 1008916274136809539) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 7527082325669036064814) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 1130538759554515012) (lf 15906676933) (lf 15906676933))) (node (node (lf 2080497675) (lf 3441021) (lf 9002947964452679057476) (lf 2080497675)) (node (lf 64325255864357) (lf 7084333436405832597532) (lf 64325255864357) (lf 64325255864357)) (node (lf 130305886822541) (lf 900819986669961270) (lf 130305886822541) (lf 130305886822541)) (node (lf 909359) (lf 8560027915313891016712) (lf 909359) (lf 909359))) (node (node (lf 118209782210711) (lf 918821190502998046) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 783713202218582046) (lf 12416639157) (lf 12416639157)) (node (lf 12618104419557713690646) (lf 1130538755527983112) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 7986913369) (lf 8559964868217642598414) (lf 7986913369) (lf 7986913369))) (node (node (lf 99517145063557) (lf 95663149309998) (lf 99517145063557) (lf 99517145063557)) (node (lf 516143) (lf 864783493069537320) (lf 516143) (lf 516143)) (node (lf 6241755165) (lf 13153894427) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 101166076067876) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208302727) (lf 3391829) (lf 9076770951952484466724) (lf 11208302727)) (node (lf 15906218155) (lf 117653516222531) (lf 15906218155) (lf 15906218155)) (node (lf 119311039013063) (lf 8265006131814288850990) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577798375) (lf 1130537660848177232) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739465) (lf 774704902311346204) (lf 1153035867104346182) (lf 1006739465)) (node (lf 103915996881045) (lf 819740899725983772) (lf 103915996881045) (lf 103915996881045)) (node (lf 1504262754050588686) (lf 918839882737614912) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 1941713) (lf 1153029265873731592) (lf 1941713) (lf 1941713))) (node (node (lf 118759605059720) (lf 810740302842593320) (lf 118759605059720) (lf 118759605059720)) (node (lf 352283) (lf 7896026205547059920926) (lf 352283) (lf 352283)) (node (lf 8191327264458147414166) (lf 1130533258238197772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436585663037532) (lf 6789140487533087719438) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 127005875314855) (lf 98961684193332) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575609) (lf 9298167911833444024360) (lf 12953575609) (lf 12953575609)) (node (lf 193520556802136) (lf 16375832692) (lf 193520556802136) (lf 193520556802136)) (node (lf 3260709) (lf 107764488110136) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 130855172161606) (lf 1138823)) (node (lf 10920940896786378440740) (lf 1135007172595253302) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 97926681115941660810297348) (lf 7527091331768779194412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 1130512369261789222) (lf 1990885) (lf 1990885))) (node (node (lf 2885787659) (lf 3473761) (lf 8560172056890246201400) (lf 2885787659)) (node (lf 12819226767) (lf 7084261378811794538524) (lf 12819226767) (lf 12819226767)) (node (lf 1663051) (lf 8264961099116549947444) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 140754334629998) (lf 15906726091) (lf 15906726091))) (node (node (lf 10182836931262867980292) (lf 963859940924637212) (lf 9003074071839315427408) (lf 10182836931262867980292)) (node (lf 93696104730988573316399126) (lf 1134992876326518812) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7718215763) (lf 9298167931624653324364) (lf 7718215763) (lf 7718215763)) (node (lf 8389566549) (lf 7305577262904345001996) (lf 8389566549) (lf 8389566549))) (node (node (lf 8117414155484147122316) (lf 878300894926897196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575917) (lf 8265105202209998159902) (lf 4362575917) (lf 4362575917)) (node (lf 761939) (lf 16845537300) (lf 761939) (lf 761939)) (node (lf 17249050817) (lf 114359142055956) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 129757942218856) (lf 2483134469)) (node (lf 12416524425) (lf 1008911880586788928) (lf 12416524425) (lf 12416524425)) (node (lf 8486466154191170060422) (lf 918828887621337132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258149) (lf 1130534360702631992) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835723) (lf 3285391) (lf 9076897063737167347768) (lf 112711552835723)) (node (lf 7717969971) (lf 6420241642551826022428) (lf 7717969971) (lf 7717969971)) (node (lf 100344827939109294114947084) (lf 963869282075836468) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484325) (lf 101164197019656) (lf 16980484325) (lf 16980484325))) (node (node (lf 10671546515) (lf 810734798842003486) (lf 10671546515) (lf 10671546515)) (node (lf 31339772813353) (lf 6715389548831227346974) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726248130400518164) (lf 1130504670667014152) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986667575) (lf 9002893890470824935436) (lf 7986667575) (lf 7986667575))) (node (node (lf 1368227) (lf 1008913530458210348) (lf 1368227) (lf 1368227)) (node (lf 16980091053) (lf 9297942731852075089960) (lf 16980091053) (lf 16980091053)) (node (lf 2056395) (lf 1130512368188047382) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 17181098006) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3375437) (lf 8560118002699601379364) (lf 1105927)) (node (lf 8633859947400709554314) (lf 1135017070347386952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745221) (lf 9297969756748374245422) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369543845) (lf 1130531063107223622) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154370575) (lf 3359103) (lf 8781623064364780814404) (lf 3154370575)) (node (lf 93091568025198314593337380) (lf 7895990175650529263644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898132620) (lf 918834385179476022) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960233) (lf 7305658325498614562824) (lf 16040960233) (lf 16040960233))) (node (node (lf 14563860629) (lf 963859941058854942) (lf 14563860629) (lf 14563860629)) (node (lf 12953526453) (lf 6715425577628246376478) (lf 12953526453) (lf 12953526453)) (node (lf 122610110881991) (lf 10403020812) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986683961) (lf 101164599672846) (lf 7986683961) (lf 7986683961))) (node (node (lf 8412526040113757855906) (lf 1008913530592428078) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575583) (lf 900812290088566824) (lf 12953575583) (lf 12953575583)) (node (lf 15101304989) (lf 13288824902) (lf 15101304989) (lf 15101304989)) (node (lf 3473693) (lf 127554355527716) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3539285) (lf 9076870031144286797860) (lf 13355835527)) (node (lf 15906218149) (lf 123158389325908) (lf 15906218149) (lf 15906218149)) (node (lf 119310502125705) (lf 8265042160611307880494) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 1130531064315183192) (lf 16040911047) (lf 16040911047))) (node (node (lf 149534520999944) (lf 878297595318222876) (lf 9076770970644182138950) (lf 149534520999944)) (node (lf 6936804533563976614036) (lf 7379562406379015110684) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223437) (lf 963875879145603136) (lf 6510223437) (lf 6510223437)) (node (lf 2105553) (lf 1153030365385375752) (lf 2105553) (lf 2105553))) (node (node (lf 1286299) (lf 900812295390167080) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 7527136360068471586846) (lf 1548459) (lf 1548459)) (node (lf 9076798001593970114710) (lf 140747891376140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088509751603462204) (lf 9002758783581515202574) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 8486322024707362447522) (lf 1008905283517022260) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17248559289) (lf 7379481350381815316524) (lf 17248559289) (lf 17248559289)) (node (lf 141302345490649) (lf 16846340214) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260711) (lf 127555697705016) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 118761215164496) (lf 1204363)) (node (lf 92919941079177) (lf 900825489529700416) (lf 92919941079177) (lf 92919941079177)) (node (lf 918844288368394372) (lf 9297978762848117375020) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990887) (lf 1130533259983028262) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3162467) (lf 7969930289725995352120) (lf 11476787339)) (node (lf 1433773) (lf 7895918118056491204636) (lf 1433773) (lf 1433773)) (node (lf 15772246155) (lf 864790090139303988) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 140754334695542) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626131) (lf 1008892084880957468) (lf 1153055658985029712) (lf 99516339626131)) (node (lf 135802102669479) (lf 6346436652957855711262) (lf 135802102669479) (lf 135802102669479)) (node (lf 1089988771729391762) (lf 9298167937122211463254) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329169461) (lf 101164465455116) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1288063580369010702) (lf 864785690951942188) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 4094074909) (lf 7084324435803647606824) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 1130522263658627092) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 134150351650836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 134156257230956) (lf 4630814725)) (node (lf 8560118005452542083208) (lf 1135012667535679552) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166964805) (lf 963864884029325356) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 1130512371275055172) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552966797) (lf 3424633) (lf 7969885260326791331908) (lf 112711552966797)) (node (lf 12282388627) (lf 7379472334386467536924) (lf 12282388627) (lf 12282388627)) (node (lf 112713566560397) (lf 9298167918430513791028) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 118756383326216) (lf 15906480301) (lf 15906480301))) (node (node (lf 12282224791) (lf 878301993499017246) (lf 12282224791) (lf 12282224791)) (node (lf 3825655849) (lf 774706002963824670) (lf 3825655849) (lf 3825655849)) (node (lf 48934106488855) (lf 1130517864806744072) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805189939383) (lf 8560226075896518934540) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 29140078370853) (lf 810743601377476654) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592311) (lf 7896017203845363302440) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 1130537656955863062) (lf 6510321749) (lf 6510321749)) (node (lf 3408145) (lf 7969930271034297679894) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764803079) (lf 3490125) (lf 8560172045895129923620) (lf 4764803079)) (node (lf 59927477723173) (lf 112163272949836) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933703852041) (lf 819750795330633774) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274567) (lf 1130538759688732742) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911371) (lf 3473791) (lf 1153049061109858372) (lf 96217938911371)) (node (lf 134702591025331) (lf 7379508363183486566428) (lf 134702591025331) (lf 134702591025331)) (node (lf 7449747531) (lf 8265105215404137693238) (lf 7449747531) (lf 7449747531)) (node (lf 17248936145) (lf 7231952413996934955016) (lf 17248936145) (lf 17248936145))) (node (node (lf 12416360585) (lf 1008893184392585246) (lf 12416360585) (lf 12416360585)) (node (lf 516157) (lf 810734799982854174) (lf 516157) (lf 516157)) (node (lf 135804250415255) (lf 882790748511567884) (lf 135804250415255) (lf 135804250415255)) (node (lf 7047159865) (lf 118756785979406) (lf 7047159865) (lf 7047159865))) (node (node (lf 1368103) (lf 878301994975412276) (lf 1368103) (lf 1368103)) (node (lf 864796144030826654) (lf 918826688598081576) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1135030266232406172) (lf 16846028880) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3408159) (lf 101166210285606) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3473751) (lf 9002839861568947552294) (lf 1122313)) (node (lf 8707709974640019669132) (lf 1008923970718318659) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455598217) (lf 8265060175009817395246) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 1130538760896692312) (lf 15503777959) (lf 15503777959))) (node (node (lf 1543675923) (lf 864780749122306076) (lf 1153049061244076102) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 8265006121918684200988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794705) (lf 9298122889031309770816) (lf 794705) (lf 794705)) (node (lf 7986896947) (lf 1153035862943596552) (lf 7986896947) (lf 7986896947))) (node (node (lf 1286173) (lf 918841537642201128) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 9298023791147809767454) (lf 1564843) (lf 1564843)) (node (lf 5973401685) (lf 1130494775464869902) (lf 5973401685) (lf 5973401685)) (node (lf 9445872513900345131228) (lf 7969885230639977381902) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1384489) (lf 1135006070465912884) (lf 1384489) (lf 1384489)) (node (lf 614467) (lf 8264925065921484406828) (lf 614467) (lf 614467)) (node (lf 141302345474257) (lf 1130494776941264932) (lf 141302345474257) (lf 141302345474257)) (node (lf 3408169) (lf 135252279214136) (lf 3408169) (lf 3408169)))))))
set_option maxRecDepth 524288 in
private def p36534 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ab67568ec505a63aca932c1b5009a0752397c3c324051ca639786170e51498e2ea850f24c31e54304525f8b9a02bc90386a504ce4976468880b9172202a92dc7190e3a33ea92cc2430515495e32b81dca4ab026406043798e061c9a0d4c37906e6178c0d44f41815e3d02884c3d9064d427e84f9111220e1d7485041c7835a00dc13081c6a13f4954884875b213d49563af87592149494e04c80e6a4a30264071524f813203123a4c7670f391d163a2861f0e914936073824d013209fa306c4030ba61092305c60d0b3e182a418c8e306e22104418524b91ba20864608820a4931cd488e52478806194c21252458e861d04192856e86430c842b7419582ee0652921c5e30c0949060be8177018548fe04c80e4a47b06e41268028a4770c240f35239803618ba857d2390eb61d648575239a16e1d7c894523787fa01a4215523585720e42919c7510e9e42aa918c7f30f6d48be035920e8fd71fac46387b8a45b1fcc454484d909a23143db48d791ae2364436522b8032007c072522988c2111c69d52278e2e369a912c52d2447233c438c8c110e1488620184810092108a384c62f0ed21c242dd521f86e220d446c882691970f041f247a991961ea490ec8930bdd22fe46787630f571eac45f441587f6105290dc8c5109948661848bc4a42f06b40e3477187421dc2909c769242548561fd863508a61052909c7050b754846166863700760722907c24b013e038a906c4990b8212d2065c1410bca06aa063c0c7001e032a905c50501f145be1ed916ea407480c2f7520982ea0f3406e819ea3db0f048f65207874a1a943ba52058be2480e1f492019132226c41e41a782f2069a8ffd1b50fc11e162ec8784a3d31d9c3c187850e0619343174231836a011c32a82eb0462076a7f0c053083d1e8e3dc87a180161e8c3d044bb813a12ec06245658aca16ea219c07b08653eae2f88dad8f2210e68a88890886710142b5867b087107f6324841c81d7016c02e805f00b2015c0758f5b1f5a3f8414981b723f640540fe867d20361d547f88221063a07d20fed1fb202a06dc8f481fd1fe20c943aa901a844b18dc0e340eb80b6017402c8057080a08946d68f4b1f560a4c33f80eb087247342f283db034d089607a805d00b2015c1128f5d1fc60a4c33f91fb239a47a481083251fe61d54814422580ba016402b84330cfe11c48f48225240647ec8ff8f60844b19fc8f48471052608948ffcf5f0ebe3d5a8f4c1b7240111c620291e8844b06dc33f82931ec208948ff8470a407473433f840501d6053c21c520184420c740fd51ff828e07ea8fec67303f547ee0db8673044a07e214cc09f0532038a8fcc2c1072111c620284710ce210da8fbc2b9065147b61cd83e8904b22dc412443380ae10cc8f68fe48867101421951ed80ae47b47f3840523f210e433d91f6a3f3015c8f68fe70ad647de3a98feaa3eb0b8417883908f8f231c3e34d8d9b1e36342dd51f38cae0154210484b911e212a8f8c8c70fd547be3818746886715742378432a3db11c48f5c67123b947a62ae846f086d479e2ad8746814705f405151e585220a3c1c840a1814203928f1c405086547762028434a3ab10148ee47b38fce17c43d9889c8fbb47543ee51e185320e428efc1970b4a0e428b4c4ed0f5e1f8a433d16910cd477633f8434a3b719f40fd51d9836e07f28ebc5090c0945162eb914490c7218c8eac8d91121474e33d91d1880a10e28e7c4050cfe10e28d9c177236547360db867f03f946c60bb91b0a397236443151c9823222f642487c9916e1f22458c8bd1161471e381872490371ecc40d51c58baa0ecc8e1c7670f0921164638844a38319fc0fd51bf916222f442351bd912221e646c8878a3771f4c44947af8f5e219a403c8cd100d46e68ad8892a36f21e446c88c89103226c44051b58f5621f28d5c177235546ce2ed91b1875606528a3c5db228d46be40c88c10fa946ae2ee91aaa35b211446388aaa3570ee40ca51a98e320e843b951a78c261d0a8d2d1a50eb21d6c7fa51a59fee1d7481651a39ffa40c43af9038a3430d140df8fcea33f44fc46947b58f6a235c3c8519d87a22da28cdc78f233345444645197a2b646361cf918ca32b06e40dd8390a3271d9c1db86c30f0d46463a7874d2059463e1028fdaa31b174438c8772a3171ebc3e080f8a31320dc3e9c8cd0fa5461e8bb83e48f8720f407c87b18f621f0a8c2c39b072e30d240bc8cd102d460e20384090b7546062bf85150a6102f605e81d104fd45fe15c917aa2fb0e6c1cc8b0aa2b303648ac517b84960ebc1c8517982e617440c25177a2b620da8bac3b122e7048c0c951718ba21dca8b7c179027e069a8b6c65308451fce46287f281d303a400b80eaa2d7238c44fc3e5107f1ecc41f48158f6620523cfc79f113e18428b4c8b911bd459e0a1816ea2cb1e448b1c28b22c3237c409c8b91025203e46c880ea2bf0404014515d82f206a28adc8cd119545660ba83c307d2067c8abc83522ab23643ee515391c21f9644d87e4a2a3236446b514f8b3213ba8a6c6111152231444f514b87d2452646b88d91069451e0bb80bf228b0ed40ca5143878245061cc817307d202ac41e8187227f1ec43ec513d82e602ac0c3913b81f20fb63e988cd0f7d064e0bb819287d70fb41af83eaa27305cc2e28399030944de0ba83c30339) (ReplayFast.packedGroup 6 0x41a49889066a62f17543bf52a780ca4a9a836c4e523a219dc836531587ee3f72989c5d309a141c627291d10cee41c2919c03924654c4638192d4a61f18fc20b530d86e60cc2985c4d70b561822973c06f25cd4c262718fd2a60f0eac0c9530587ae068a906d20d1ea54c0e15d8106918b19bc46253018cde4a42906d2f1241a3f4a97fc2bf020d4bf62ed8190a5f716ac30252f9844601bc46c52f78fce167297ac5e303494bc603891e2a55f01c4460506789c6419a945c49d0145380e7018e050b754a0e7a980f11e354a068d6925ea4e7497c31a803d1156211420b525f8c6a1a22922d28b251d48ce2559214a41b138c7e851a58c9e10828d1c5e322b944f62eb8190a0cf139483348d9852a19e40fc48cd8cfe10da460c671086d04168c18104917719f492241fb844207ea45cc05d24e5229e1d1913c914b0e9492f48a3a34a468a44dc40325e1226603a92e6911f100c941466780d2199a446c069255d222e3a69232844b06b4112488989ee48320c2c1730309067e0ba819e839706b40e541c5835a07120e4c1ad0391061e0b98186831305cc0c4418182e606020c1c1730305104e1fd841288330fec20c41a182ea06820cec1750339066e0ba819a83d306bc0f4442b87fa10aa0f2c1af03c9078e0d781e29083115c94047e790821f9a3edc8410fb51f1642087c49057226c415487591362262434c89b10e9217e44d88689067226c42f4249906609223d3c8330f4d214e4478852808322e4020485d91722172400c8b910011f0645c87c09033230440c4829919a20a23d2c8cd0f4921664668858905b2364416481d91b22072380c8bb0e0118464538610910f22943084885914618422cec88d0b39220e443859c905f22242ce482d91061672415c88b0b3920a6442859c86e320bc1b8480390560dc23d6c82d06e11e9641483708493200c12440418f5a0102005c7a500151e9e3d3800aa5e7175c921528f80d24a3a197c405065d0c062028300a4af06d492b41c78c7a071a065c17901951e163b38784a423083c9084fe188063f820fec40303f911c603d8470853301d414c514582ee4512083c17b020d1c2e3b4870a84af06e412b41f9836e07e20fbc1b703ed128620384a0831f05dc0c7419182ee06420cbc177032d07760da81dc83b706d40ed41d7836a075a0ecc1b503b107d60db81f4883f100c20f44258806109234ec76b0d391e0e3b387828f031d9c3c0477f8ece1dfa21bc405086d0b0e0dd82c28a3f102428f41d5836a07520d2c179034906ae0bc81aa834705e40d147878ece1e1a8b8c3a722e110862018420883b100c20e432580f20c9295ec67b25794a8e03a92a2a39b01f48e651f3880647ca8c9c5d923254bc62638420a5df0e141bf8328a5db00a431081f8a5d7003c14980e6a5d304dc01452e78446024a972c2e307214b8e03781b704460a4c0fc52e188ee4772940c03d25014b7e33b91dca5bb11dc202855b065d4a7e327929ea2ff0f648bf47d98fb20dc444d882ea52f01bc11392968ff720cc3fd52a784124a9a18cc31907214b6e07182af24a2027c96cc6ed04fd4b5e31686230e814b5633a8740a45b48b434451db801e039a192c1b7064a476a969c7a1109d4b462d8857683f706dc0fd81f90632479294bc1b7252d4b3e449886f919a21ba940c3fb0c6a4a02966c22123814b2e8c483e2a5830ff49604105a42616ec082851ea5930a4c92951cf80fa473a20bc3fb082d079e0d781e6a54f06bc33092a6a58f0ecc1c852c58502494a8e0c1b723814b0e0178086a58314fc215487d8b3a21f44608886a3830c748e042ed8e06194c17652978cfa4a5a95fc67d0e814a762b3929c88eb01ec23a52bd880a01ec2b58436918f19c421ac40500e210d2457c8c7115d209e46c882706e14aee15480c0a57319bc34786170e854ade07f8527007a046295ac3af05fd4ace14082aea5630b442958118a55f0c1c94752ad8e061d0a955c4050ce211e421a52a9836e47028fec1b723f9108e2018422918b1a3c30b87408f9723143e552a7860e079a94fc403009e4a7a952c6910d5549d607f813288eb19c4202847524e94a8e14991faa5430a04073466787fa0c44333928f25174a2c429529f899e1082266c4cd097e16ea94ec5610b754a6e0a3816ea5331c1c1c848a1918e2284308523b836e07ea176c2ed0e5519a60d7805d0cd248ea94bc31f03f54a561fd8033082d15a62b485baa5271f4c3ef4575806615d2948c7030e814a3e0d7866b03cd4a361fe842b0a721d128b6c00d003a45b213cc27904da0e42945c88f0ff14a262d584d0a50f09ec26780c4a50b1894392457587f618fc29284168ae715cc2d48574a3ab01f48ea52838e06194c31752818a4e105a93fc653244149f6201916c8007016c0998003010d22de18888b68ccf199c2a3842aa4f722b404387bb911e1eea197c67b00e210da196c32d06fa0cba93cc043249d49de323868ea42306b490842bd8e4a0af439448b7835e22da93ac55d086d49ce0d7820703ca48c69188086916f198403281e68863101421847cf916e1f3a180c07708690bf6180837505f949c62f08604a38301f48e0526f828217942b8526da4d632941d28c04a4d70e6c1ca8397182149a6934926b1fae08347fb526b8422084c7e752699d823adc1078eb2a4cf412c7ee82d31f45)) (q (ReplayFast.packedGroup 6 0x50d4131547b8cfa07daa3cc0a5031d51de12188a4a8eb01140495473875a1e647dc5471875a470aa37c3d10516204c46f9466a8a70f4439d9452a8db0ea41ab83f8a8d701d40fa54698d72233aa33c3d10f21519640c82d6a8c70e740df834505b551861d283a31615517e091818ea8bb19440ec545b8516205427753ed82124fb2a2cc7992385515e45f9170a8ab1d8c9dc878ea8a704b43c991530341514603c81f4a89f0e741598337037e0b54a1a8268a89b19440eb544b83c20a1aa24c3a91f71511e1b682d6a88b203489f8188a88716fc2c385eaa88319543288786a87f0424298543d8b0e14c2a1dc24304cd1dde35285cd0eed50e61dc91c2a86f17349034861907e218225dc6b709764f2aa16c397285a20dc1f2836906ce099c16c943590322022a16c807102e50b2a19c57f0e2e1d8aa18c5150afe1532a17c5e10c1150b6133836d05b150ae1f29429906a509e8a893f891874f1c41b481b9036230a35cc8710a6107c60f891088d671ae4359862ea84b1ccca11c3c50f1d50861a088caa83f4ea444848d78a2a15fc399853111ae1e3aa0ed15128370f449fc519b87a21ccc8cd93bea7fb0edc9fe54198572073417b54178b56135a9ffc73127fd50563278422a82720ac46954118736461c3b9540fa2d64e9aa06c5d50f05502e24c84b2a80b175ca0254098212501e0958168a80b45140c9804b0166046c01453f787424fda18ac3c9025a1cdc0d0831510421f829fec5d527f9500e33c81f6a8031bdc30253ff828e15c243bc7db10ed4ff63ca93e0a7f7461c9eb53f98e661e3a9fbc2d910324fd64678772a7e746ac2ee827b23854fc609182faa7df1c743b153ed8e1a0bea9f5c33f0627078418953e985661cd40f08313104223749d34cd18e661cd466853e78bc2163c30353e5a5f6135a9f1c7170e3232a29f0c6bd23854f7e46993dd90ea17aa9edc73527764e9a9eccb0b27af17248d453d58bc645ba418c73b056620c29e9c5810be54f461e8878f279f454c0cf486b8cf610c22a2c0dd0d9e13bc432886b0f5e20a43f388df034215143c953cd89324f129e5d2130e554f263678790a78f456c8d453c58f22219c27753c38b921c5c3b953c1893212da9dfc71722e14ef68cc8772a7771d8c9dcc7ab11b94ede8cc93a6a76b20cc47053b3905623829d8c8710a594ebe3678792a75b175c98353ab8e761e3a9d4d151274f0f2c9d2c7350f1d4e8e1598826a69f4d3c2595397a72e12d29d0c11303114e7e2e6939d87961cd48cd91a8a73719cc0fb4815902a21aa9ccc7ab119d4e5e42e87d69103220447053958cf610d29c9c7310f1d4e4632a81d6a71f234442e84b6a71b01440ea538b82561cc419553898f5e13b29c3c64b03ad4e162eb91b0a707075c0ea8613001a07e29c0c5d70329482e03d91e29f730f4c1a983f89daf02bc06b819f24163ac63e087e29d5f3ee4758806900ce3aba758cfb91dae01947584fb980b6017402f8fb8a6ff192c957c04703b111e623c92aea6fb012c0948177031a16ea8afc07322bd4dee33581e4a58f1cac39282b9258d4de6416853590da14d2075c0eb010d4dde330805d2502079c15983c70f4a2044145530f80ee4b7a8fac52b261d027e007809f23ea076a9bac65708f6226a9b9c827100a099a9b8c04d03b14dbe1f88390a6b3195c9ac423380a208ca383c70705854c9e32b8055264d4db60fc917f24754dae00681d8a6d3014432a82f503b54d9e43d8548a6cb013c20f53638cae01542125361906e0f9a34dc26b0d36095a9afc033010d189631286150e55470610e91c0a6bb157423488cca6b708ac17581daa6b3015421153578aae154c2dd5355850a4a0223ec64908fa226a9a9c05324f9226e027889aa6a312dc9a7c85d105d08ce119864b269b0ba40ed5347859e4d1a9a5c07b23d54d263218414a68f19040e4534585720caa926c07324994d0e1838bc4a68309cc0fd861303b6076416e826b23ca0e4418d81f484e709cc17281d4a67f19fc0fc533d84d60e4299dc415235a1a22906c06b0132483299cc065060e079a99bc65503b54cd615c83d906554cce2cf8570a663184c8ee532f8c260762996c13b020d4cae32581d8a65316a430245698a4e105a2b1c5630ad14c9e91d81f903b645fc0ec53258cae076a418c8310f194c8e024847f01254c8632b81d8a63f09d40ec52d387fa4b4c3be531d808e075298dd1f10672072298cc07108f2024a955c07125554c46024848301254c2609183b12583176c0c952a1807e18dc34488ab108a47c420a92170946096493c52818cc2082c0f242cb8f721edc8f887f30392485c0f281e7073a0b2c12183c70f4a207c18a44db80ba082c96144d589aa168c26d520d8cd601a43f992a103c9474e014814901c541de9409232a0e30f6c195477d80ce4b0234cc7030efa1c9a138c2710d3241923d6c80b0f5941b62f7906b9052224a834c2b905ed419e33e81f884a7094c317477b8ef61ca2832c09b04ad418e2ed93069fa33d4c7e984e31fa1417e3798fdc9fa3483482f84791fa1417e7e984e320bd41862549214a0bf417c9068fd320c211dc7e85061a0c601c4836505fa41a3f4c2bc930920be102c245807109ca41c48e887530cf619dc83b505f8af24834832848b20be01c43a991d320c141969068fd308da41943a9875920d6) (q (ReplayFast.packedGroup 6 0xe141bb82f8ab57037c01455a98e2e412aad3c2f905f6569602881d8ab4717342e88b10ab430aec014430d850e0c340d0559f8b9a1a94057943711a2567642e93c0ab37176c0cb449b8722126c2dd5599814a065aacbc7b11079126e24d849d04ad54362d385b92a1a135aacad0211fa608147f155939eaa3d4c1028f60ab23013c24a557f832655fc0ca558faa4e2c52129d19504a60e42ac6c0d916e1562e1e183bf16e15626026932aab0f036c6315571878255c2ac1d583114a0fac6879585906e456ca9355838736307462083bf230e549aac0c3c32a9d55fe02580c4aafb06540c9804b249d55ee8c483eaaaf33c74a2f80ad15fd55de06d8f6aaaeb07847aa55739ea63d8410882051d4a555c7aa5571877e318aab7d2390c5e008c073556d88061014245556b81ae067aab4cb152a3e343aab3c8b10fd955965da9209165d49360d3924d22b9558e1c89195049e18baab0c0db01b22d4aaafc24d01cd55760d3915d00e6039a99ec3af05ba4cf2aadc04f08495566392904aaaaf01bc0fa555585ba0e42aa9c2dd04fd4f0627c93c0aa4b1a94a925551906e1f4ca8f554f81b2067a452c39b286e229446a83692a9b20fc1f4554b87b60e42aa4c24f0d394c7e026931eaa8f04b40ce55458ba252caa92c0af04cd20ce13384b710662032a8dc1230762065a369c3b103251b4636886d30c5d027e0be809e9daf0f3476b5341843a4d02a8cc4412a3554163309504a937101ca4d54ef80ba53baa75c03729d550f62df943ca0ef114c83b54b98ca652e2a8bc6412a2d537627b94dca9931764a6453f187624fc29f9c3b727e503ae01680ea89b7118c26d535580ba4d522b4c03d0ad14a1e0279286849306c412454e5874653929d5c3cb2755539e1d39524a59301d49645349807e4d229bdc06926f54d7632a94e68aeb11642ba51f5807a47d23bbc3a50eed09ce1158272a15f01ec9ae50ad87ae468a171d0af0e9a1d543a990ac82070b8c08154a98ca65462990c055264151661d69458a6ff1774a544235846a4dfa466c07d1199495e02a9256aa830f448aa91512a81550e1eb94ccaa8354f40ce8731025615c2a23d44704c553962e794e4aa7f0654a7180c4aa7b0f443c753ed874e17443e9915b030a4fb48b8553b83d64422a9cc5d30a1a180aa9bc39707c552e620e85db297154d62e594b2aa6745548a8819d06161e3aa8fc5cf2a3d50161da94049ad717142f74d699ad635a42dd553186760faaa97c19f1d6203ea8cec3cb233954b62f1879b0c1154ae2f784390f1d54a609f83db064d549e1cd93c2aa4b17440c355238bb60652a90c6c30f09547e05681868a87150c414551d877e090c1f18371060a0a1a265c047045a517225ec4bd099616eaa8dc0330c6a197c04387b90f6e211490d84170afe53daa67c515299e152a081c1030e0d4a0602e9280aa33014c21248c78906231a321c03f0c86105aa8bc2d3039153e632794f8a45b48b40f24de39ba2378c21f8dd6a9e300fc3219216a473007491c4e318fd21f2c0994e1b8c6a1052708c46729e109f6026827c9a6b0154a2e4d319c22351469882091a69384670d8e310416384270dc213040e386aa8ac14702d509f6328827d03b1544e2368092a8bb09dca2e535b8caa4d6aa88c8f301562642a87c7eb242153ee32994faaa1b16e40bb85a702fa031c060804f09a1540e1499502aa171994229820520ed542618e81f4aa0f164c2c78430aa0b18c41058688aa0705f40bc807501d954063768dfaa9ff17441d38774a9fb455c1f3533f80fa4cfa987c46d261d53ee23d841ca9430144a5054f988f6131420e54f780be10aaa7ac2f5025153c632794f0a9e70c7c3a154f1898a1082a77c207010d53aea7581c6a9db2afc0568c2ca5bf11bc96f54eb8fe21eec07554e98a720c0c02d92749c83156c1954d6587860f9a6afcd65095a12a46af4d659aca12c472053278cfe01f499354e785d6075aa72c0b1030d538e8d5804b291553860b985c51051528617a94a0a9bf100c20384d0a9bb17049e054db8d6e1ac4317514d8e421c8c31746a3a74e10e42f746a18d461a848a654cb8486036ca6554d987b617940a781a6a9af187c309872aa9ab1714a5954d387b604fc0d154d18bca05040d254cf89da1ebc43f54cd8bca05040d354cb879e1b3c8b254c98d761362a63c5c5296646ec2f754c589fe530e2e294b3298346ec2f854bf81b213fc0cf87dd0be552f63e2889ca977021407e54b98ca64d4c21180bb032d52de2d885ab0ae152d60cf82698fba17ba132c26906c60992a59c3a30156061aa58d0cb1df6110c87354af88aa114c78454ada1a63bbc23090dea95707b4196514da29a1a22a54c3b90f054e3e2e6938f0eed50e62ee9438a9171774a4554a7868650b2a52c12305f950ee1cb943aa94717741dc87830dda1e1aa50c65503b9523e2ee948ea8bf0ec4a2f52078b824f7c903549f8d761342a4ec7310651526e0148629094152660a2816ea7df1e3c9dc834327dd525e41f859ca92b1ccca185493a2b64efaa48c5d722e9523e091948aa91b1c742e388d6a9170ee40c95489877246ac2648784a90f1b3c145548587ca520e8a4878ea90317449ce547f8bc2163c302547d8e321c74685546f8486035c367946ea8b31754a2c51638d9e458c3c9431585660ce406b8314a86b) (ReplayFast.packedGroup 6 0x25e14f90710766563c15c82f7039a0bec39187210ece025cafc95d90d7a1abc35695208d5f0d1c3575633a52655aa357c3c515662ed45978be30732589cab546ad84b2128cab080e91ec61bdc37986e104ea183c26a8f611eca22bc9ac86310cba22ac21d83470d11183e357860f0d5955961a39564ab1f0a7c154958eabcf0cf4a0c55b1878a56c2ac7d5bf07d620d48a883c52832563aad8c36107322acc39a8312a8330fac41a9151078a4e92838c09720e20ec40919419189258cc62483970f3a56c41a7963519c556c61e2839707d220d48a893f91a3e20dc4038123076205dcad88ce30572051c17b81bd04c609041218c8d07b254ec1c88bef068e38f2a98c14102d5506604b83c528320d641a78bef19c61cd4a419530a833025c838879d0762048c8008347067a2fbca0c8ce2abc702ac0b98835106e209c3e988070562588caf18262a0e3025c58e8399078a41c462483e9106e1f4ca9a8d1ca0e31e7404b8dfb163a0e648388c8d2c6a579c6715635878a503e19e940ea0e30e641e283e9106a45548a8956b27f22e6c68f81410f1e1cc439a8ce305720d3c8385633814a02bc0cb85db1a2d58c606c918aa78321649e0562f8a0652ea186c0d7061958b6ade9534ac570e641a38ab2ac5356f4a8f5627a526547ab12c7d32ba9588e08481850302172c0558c40ac433074a9a8cdaac3f2ffca9a8c84ac3b0244619561baaa20faa9cdd57327363d52b0cc37f04fd58160ef80cd050d57e60bc813f2a520f6c1c8832b0cfa093c91c81f8abd7049417b55e987c654dc1cc8ac6abab0e64ab4951f2a6a30ea3c2c6bb0f09574e1cc951eaba32fbc0f08c8cab070f14a075173a75220d204bc09706660d3c8b995d1053e560aae8c09706660d3c1cd83c507ce20d48a883c52752563e9e48c62a2e7025c3b6879d22e60ccc1cd83c507ce20dc3e9883522a20d3c14f9604a2e70ccc1a783592b1e0e6c1e283e710761f0441b87d3106a4544ae995e922e65744aea95d6abd34e9cac355d5a2a2574c1cd91732ba257aaae9d3a71791563e1ac833307360f141f388370fa6456c41a834f2baa563cae795cd01b657461e295d2ab1f0d64199839b078a0f9c41b87d322b620d41a795d50a165744ac794e72bd203c481555e9878a549c66d95d38e6a574aaa9cbb501ae2cba907c3af24a2483caa98390ab7301ac0398168aae305740d35173aae22ed463195e918ed025e04b95f907360f141f48835106e45548ad839b22e656dca1b93092b71585e1cd9158ac2b20d4b09d1552a9d58369d38c1cac0f05142178572812f57e404b839b078a581c15c960d07d15846a9e960fa2a60672b06c3d9106a20dc8aa91510fa65834af8938baa7a4e2c0ce560d906a45449c95607abf2581ab05c5a10b621362b03c3c50736581ab04c3dd0195581e1f488370fa620d48a89605a74e575aaf4c4fd2bd1580e1319601837a0bf2affc34707d557f60dd95a0abf70cec50855f9853e025a9c9c3d92725579e6fe917eab371dd48cf94e6ab33167ca0b4097ab36025c1cd83c507d220dc3e995f907360f141f4883722b6201c41a9155057255acaf383b102464fc48b982f70e1a2d0c0de87730486098c2de9598abcf0f141cd83e9106a4554ab588370fa657c41cd83c507d220d48a882b907b64e4e09f93930655025eacd82b9012e4fc4386839b078a0fa441b915b0ee656162de9174812f0e6cac28ad9078a025c1f45585ab360f041d782b907360fa441a883722aa45449f695e72bea5612af3c2b907b604fc1958731275d0c360ba9155101e0c34413559bab3655c41cd83e9106e1f4caf395f997fe2294aa28c7f26122b62af3d5712b360e6c1f4883722b657e48b995612ae20e6c1f4883522aa067ca658b42a2e70ec4984945f22e6167c2de87730e1a4fc4a52837d2bcd57e6acd957107360fa441b87d32bae1db43ce95b0abd30cec04283e32b2e03eaac2c19f15414ba609e92e884930e6cac283e8812f17441d78259106e57a43e9915b29ce547c8b88775012e18e4124559b8552566aafbc06b0125566e3b6879d2b7e400205fc0bf2b3557d655080d715b109be162826f1ec957ce0cf84fd2317462c3f147b18f622032af8cb432a8a2a82af7cbff2a8a2b62aebd5d7183957b627e842909d9574e40e880f03c20cecae948b582e205ac03680928d270214343821884931a4c12488b50d5557ae66984fd01f602141548bc8abd320dc41a817327da0ac441355e7a2ba013492755e5a7da2bfa8bdc17b057645eaad5c5d1074e57740c24317850e0db418b40e181c256aaaf1c1bd05ed57867ab946b1fbd577e0f08fdeabbb467c8b855db90161f5aac6c83522aa5632aecc0e92ac23d5aaebd54515e5560eac19174abab549c5f455d386260db414355d1aa4e3212ae7caf32a3e3362ae6cad92a3e31faae5c33d15e55726928800d249d560e2ed9582ab8f457404c955cab5b4fb43ef426f9af609641d7827907223c2c137826b1ec60bdcad68f530d2218f401b81cb0fda22c435584a3096252a47ac55c58e4a0beaae1d1bf0d55049e08f812700515706aa78aa0ab1b2dc4ac6819eab7f0d1c19e8bc8ab7b46241f455bb8dda135aadcd581171956deac08b42ab6b455c0cf55b38a5649caad8c33d2001127624e955cab5f4554904438b870a0ddc1c58252ab5b)))) (q (q (ReplayFast.packedGroup 6 0x2b41c8827904d63c6c785820d245e3a82b25d1572ad53d3e1028fde9d470aac04b8bd118de592c5be8ea307b63d3c664564b8556025c63783bd2ad61f9447093c8ac2331bc5e89611199107c60a181f08483547c0568363048159261eb83f8ac3b0ae4b0e9528ac23078419f95e0ab1f0f4415c83292c6e5276398812b2c21060e05681829e9b52747a6958f07aa0f745be83d91992591e39a964381b24f42b09d6130fa1578e2d580b30145572e1d3951eaa6754cc464558f9e9a0ef4a4e82ab2b1e077cae58c6eab7f1b3c7b24ea397a2077c63783db199207dca3d946b03ea555c339807901b63a8aac7c2a92b1e52741558c6f1e9a2f44adf83db199207843ce8fecab7f0d3c1ef558f85520aaca4e8f4d2b1e0f6c6648c6f17a20784adf558fa93a0aac6378f4d077a2df41ef80d72ad61f7c3f187c10fa6563ca4e95e32c86059c0a38cfd2c8b1ccc9e856438212048c57f9641874e45e2af1cf4d06fa563ca4e95e2aaeb035caba4f4d853e3d32b1fc8e10fca553ab1ec5a50da558ee3998cdeac731104778563785720c9aacdc3a70ba2566ab15cbc917da1cdcb12c0db1ed1588692981a2ac3f1cc4aa993d1165d55e639282f8a7db2acc5f693ed11b6477a04fc09f01c54cf65e49553165e1cd49e8520f98de33241e381df0f193d367a6920f293a0aac1a7822117a231bc0ef81f528d601e40d18b7d01ae35f4a81933d273541c68388edca41f3d341a782a92c3e3d34a4e82ab18de33240f08dc91b8e4cf47e6920f1d6a08447f386f31fd9483e6378cc903c2371c6e4962116fa035c9cd806b241e494435f957919e5588666494cd19fa1cdc3a28feaac3f52741558bd0ac3b0ae409f832b0346583e33e807503f13a8e75195e92bc157e6a818d7d072157a61858f68abcb01ac92943eda9ce0fb407b55d587a24eac096960eab9b573410682071f99573675a82011d654ebe9d78209040e3b029d7cfe704263ad28efc3cf27f13de61078fe69e9f0784ab24f4d85560aa4ac7949d075e31bcae68b7d079a4ebc7a682b91e9e2bfcad6956a9e9f0ebc0bb812305ee09d413591de9e9b31bc06b8bd1199251eca358f789d473a8c7a682131e9d3de619f87351ef14ebea4e95cd18de2df406b83cd2baa332415c8329064e1cc409581a10fca23849d755e3875e01fc07b80a528be5792aead49d05522f4463781e12b9a2df406b80e91ea95736a4e8c6f2b9a0ae409f95290656077c39895d1879e1e32ae7d0831dba083482a55cda93a0aa4ae68c6e8f1b1b3c3c655cda93a33241e38bd103c2572e41c9161279157061078fccab7f1e7419f9082ab6f1e3c9f688daaa07540c6bd4f4b80ea01e47a5478d8f1a237c409883885330a641c855b180de419aac7d49d05563402ab9c06f2475559619f8fdea93b0f8404b5393aa9a235241cc6cf10714db60a7832aa5b30e6c926c3c5229b0fa48a1c83522a24f22838ced3040a3c2241cc0db05191abeab58b9a8d5b02b430745b9aba2338a2acc39b0ee5126e3a48dfc812f025c091948b20e1093e5a1956b17fd090607b8207050d025e04b824106660d3c1e295e9106e1f4c41a91510935090604b9071049e090406386af07661d9c1e283e9106a20dc8a8962516222b1c057855905720f649c98aa11aae54f48f2949c8ab341c404b824f04821abc1e283e9106e58945888ac7015e031cae58f1e84831abc1e283e9106a20dc8aa91510fa6126c15c824127265702120c3d905720f141f488370fa620d48a882412a7607ac09f832910721556398953c84830ecc15c83e9106e1f4cb1182f707b220d48aa86bb0bb21e1c39187210ece07649908015009a53242dc839104a609040f995e32a5256da24dc49b274a2bca24dd3a52c41093e04b86af078a0fa441b87d3049e57341e286af07d220dc3e995d503a5093e04b86af078a0fa483883b30bb21aec3c38721229a093c35682b90bb220dc3e9883522aa0ecc3b396232c3e0bdcab58839027e54a41ed81ef043e0cac0b687410aaa15640bc849a90732d0ca9a8b92849f0ecc35d85d90f0e1c3435786ad078a0fa441c87ab106e1f4c41a915122aa588cb10824f2c3e4eac8a1956b16863104622833d0e6a05043b185790b1258740b6514d812e0aba357c399072e2b1a356cad903a7532c5634097812e074c14f834f06b20ccc1e283eb106a20dc8a8881d0fa61ab49d295ce83a741c435e8097069e0d641d995210bb2464c175829f06660fac41b87d3106a20748a883c50d5a074c35780a5229a2b645798735275d453612781868d5f1abc37980e92ac255ca357d2d906fe1bdc26b85ab2499093e2e5878f0e6a336a0e9d3a51791025e14f82a920e2025cac782b90d7a04241d987672aca074c3578179027e54a41ed832b036e0e4433e824f26da007403a914d0356167c3c341d385720f141f58835106e45548a887d303a60e6456c93f92ad62c6455085e5028254a41ed81ab065601d439f81f883a70ae41d987672b9a55ac9fc81d30e421c8cafc8b8d2a3e2a820e9c2b907661d9c17c878703a616f40c28aa1163254a41ed95f9019601d430f81f8aacb41c404b958f05720ecc3b383c523261c8439195f92bb258ac1f4883522aa5592ac7c2a92b7e04241e283eb106a20dc8a8881d0fa61ab49d28af319b6172c0c246adab7e0e6456c95b115e5) (ReplayFast.packedGroup 6 0xca2145c28b03a72b6413781d2a29b203c7b9428b85164e6c1e0839922994e6e1378399191a57bc3e988370fb30f141f447bd87461f4440281810fb2098a0dec3a305f20bec0de81090f794dae15883cf104d4cf68a8925d879e4f22907c0ab22ef090c13147bd8f7a06023ecc1092c011abe9fc878f19121cc49b6428b84de0a2c6808c292a8a1f6c46a93bf19f10a2e1d48173013e0a2c3579543055a1f641d1824322ee0ac41e7882701560e8c13787d1100a588cb0147d984de31246228ba7079e1ccc8ef88db11ba56dc3e9882105620ae49f595d68d5f027c1e787d9048645dc1588243074605cc41387a50fa21f7caa286aea2ef02ac1d1826f05f20bec0de87bd2c451f6613787d905720bd2145c26f191a57bc3ed88d5277e321204fc09f0516025c57f428b813e09bc7bc8ffb01560e8c0b982c5012e33e4a9a80db05153fee137809718513de66378bff190a0e641e2962c8d9b3c7c7ab9251056f003492a428b879e090c3e887d70fa644fc40788270f82202c41b828b050e06cc07b826704c61b34365805d040618f401881c90fd21fcc0f382b72a3a28e43cf4f75a2ee45c27b9c3cf01b6521a7b6c4a926913d3610182868f6b1ed43e84f3387ae4572787c3a50eee4974a9242bd8bca053c0d542418cf61d0a04fc3a9057a027c1eb879707f1027e15e82411e9a1c8c1d4826f079e090c3b387970f0a031c7b682ad1ee62a84afa8b11156655ac05787e30f82204c07b8287040e080c7878f3326d6027a7b9c785079e090c1d180ab1ee21f443eb9155101e1f0440582632ad62cbcab08287040603da7b6c0c707a63db45798b11015e3c7c19f82ad15653db61e980c7079e090c0b983a301563c7c7b68f710fa2203c1438f7516e20c144134f71874654d4ab44f6d81ae2dc419f82ad2aa53d361208c8515b254d43e8915516a60f447a64f0d8e6e14542bf812d0a9909061378ac707521e5c3c280c704de0ea43cb878518762ffc5a183cd2ad60ab43ef87d30fc6204c3e080ad04de2ffc5a183cd01ae2e9c1208f1e857b0ab415e4ed9aa6a3b5689f88e09d4f077c14347a38f46021a698d5dd2a891f661378c49158e56b4127430d861a1f423ded5db04c50bd612787e511c2583215ec2f507521c3413782bd0f7a0f5caa183f90dee1bcc3768d311d4e1f6409f8eca8fb303343a2946b0fb22e9c5598bc917da02ac39d8f2e8fb30fe437992690fb201fc2dc81e1183a2bcc1f6c0ab07d93a9e6468ad92bba57ba698d4d3034645743a2813d0b3e16ac0fa84d71a6258acaca95932b0e07840788f1c9a6332345ff959f18fd1ef617a83a904de1ef415c83d305ee3a9c0668d311d96054c1fc86f324d23b52765c2b92c6e3aa6b07832a9a632d4c1e88d309d4f1ef41e982f5075209bc7538ea91d963b561e78bef174e2acc59796332a893b2e1fc8f531eae1bcc1078f609d5309bc38695f501ae2e6caee95f09d4f09bc78647d987f257847e686f31ef11efe76a8ecb041e3b623dec0e9057a09bcab08ea92c9a1ef40fa947b1eae57a47a547bd9e163d540f0920e857b0bd41d4826f0f7a0f5c1fc86f70de61bb415e82b929a604fca9480752c410af605282bd24aa049402182f724d20ac45f78ba7176a2acc5e494e7074e090c1e381730fb10af60bc80c722ba167c2d585ad09a2194c02780c101360af41c847bd84de0bd41d48ea70f7a0ae417b812524aa03040be809b072255846be47bd85ea558413780a51d5259341e387bd01ee3db4007800d01c61efa7b6c0a504de3aa4b2683c70f7a03dc92a80c1002e1efe0fa933d03c23dc41068f6c8f7b1ef48aa86af0f7e1f4c3de91552ad657c2754cc63079634c2753c26f05ea0ea41be83bd07a60bdc09292552ac234c4b26933d03c24e6a698cc8d16a657bc949819e85eb09bc1d481bd0caa076499082f505c200440068047009a540c698954307f2059c37086f70de61bb409f84d503ea1d147538ea9019a3dcc9f68bee9ee74ebc7fb95e104163ada754d62b275e3d5c7ef82851ff53a9e6468bff2c9e1a9463f4d319d4e195413781d9001e003407182f50022011ca8182e1037a0ea47868f731a6207e430e82572bf134c613796370652051c38187412602187412b961f1a623aa46c083909d5334c47548d7f0721483e5d380ab15653aa610482071d513c365a983d1241d3a9e32a826f03b2003c00680e3008e01340de81f5267a56747b9964d03c23dc478686f51d4d593e6468ad917fe57bc05587d710160992b26cce32bae2dc4b08d5af0fa13dd68aa956a9d4f07847ba82131d4d3dceafa80d7173657c45a183a70fae02ac121880b04c53c367868f7301ea3a9aacecc630796483aa81c3d307ae07d40b8816702a21644392861f24ee4cf4917d3af1d6e3f7c1058ff6a41f32345a995ef0fa245547a6d561033d3a8e27c85a68f1b56743eb426f855209ba2d3c0db01f109be14f826e85330f24b09426f8556025c137834f17a231bc66481e1078e1cd43c6427b89f24f3213cc5dd235609ec3c3426f853e3a8c155809717a231bc13794cd2c3a33f46648737067e07849078fde84df0aac04b8f4d291e2bfc6378bd11d461af43b383af16fa035cb0882b904de54848e1922f19e6169c05682791e3d09be15c8b7d0ece0ebc370826f2b1e540c14c522f8ece54848e18cf30b4e)) (q (ReplayFast.packedGroup 6 0x205c16c539b87b207ac1e8953b293a0ca2158c7df0fc61e9440982b127360a1aa90c3b72a41599e1e1958cac4f589caa75665876e0e42b31c6530e5557ae1cf95eb2a3d3b661cf8ed92bd15986010801b01c5597e39b857f0ec5597638e8d1ca7470f1c9d15613ac260b52b2dd1892c011eb6b2d87ad1945596e1a183391991596615982d6acaf53343a2401f803e00440614135872a5802098c39907d1001609a800502615546aa89600ac530e64b1456038732580a8cfd5e9233e4f5ab2ad179113d13be24c84f909dd3b660898ed8aca70afc1955651abe220d2b27d155106a58061e29600ac9b1aec3bf560fa2aa583a401d4651005592e20184072b925322b1dc1f3053558ce0748f0aac5b14fc0ce47138e261c6c308562b8ce218bab11c3c1048654dc8a688348f5b0cf464b42bd87b60af2164c2cd05921eb413147a7873a1e9ab10c70329ae1d0ab0fc24327d9584e40c8802ac1f20d4a9b5197a32e1f7c904560d866a5062b01c3c5232e20dcb00c34307cd45e61d39178abf30efca9b47a78fa21f5c413880b02230db416382628217042c08887a69d53534c09f8ea92a5157d632581daa5df0a3c97755f1a2aa55aa146c3d12c250a261468369051157be34f84d4abd71f6c46a918ca41f06fc90751798fa6456c8bc82d122e157a61cf85cb02260612aa3c3c92a8d578638c8d30abb31f4c0c2532580aa4c928f0c06b01cd3d3e7a78c97068233227a7c3370676328a76cd1af05b1053601080130185025e0a6948f012d09be7a78ff6813f08147944097813e05341528ed907b20ae41d9876704de025c1a78c2915fe33e4a9a87d127162df40bc94d323c254a2ad4c0c71e613b6676c948f02993b66ad4809f2bb20f74a66809715fe33f4664873707963b62aeec7352c7557660a6948f2b52025c5be8aff19920f2439a8ed984de30a43c78ed919f1575e00b800d0189229e2e588a6ab93008c00a80c0839f073caf555b787a20672949d2932a69563e02192e6aad70f440cf414daad60d3cad4809f029a0f74a66809719fa1d14664879d0e764132ab5d58f2ad60ae404f814d2b5b534c1499528aad756a4137809718523324ad68aff261255aaad6d5a904de025c61493a92a891dde1d88776829b0534ac7d5a9012e3402ac6d61507c54dc6ab4804705ed05360a6834f26e154ce06c8f6aa6e356a40a6809716fa025c04f83d9057209bc9b88aff07621ddc0f5958ea6e3025c1378c29013e0f6415c954527161f423bbc12326e10536ad49533066609bc0a68c1d1992562cac69536829b0534ad4826f012e4c246148cf919e61c5c9db8776aa6709bc0a693092b52025c6148cc916fa33cc1e4879d200254cca1b414d84de0534ad4c2a5013d053604b8c2919922df40a68afe9dbb082476e4f8781b23e1aacec251016a4a2aac3c3bf07c555aeacf8cf2a79f519c1e893ceaad30bdc9b581d8aac301ac91f42998e761e4a0a6c2992a8905260a681490051552e1e4954e9d6b3b0475a82051d65521e00680e6856f0adc92953a9a7521f42a3dc70f0f3d4f263e994b2a6db1c0c8d38724813f027c137835703a70d64157409f813e523c0e9488191021522531c2b907b64db22a6c39707d1074e13781d32a96074ca65854c8d5f298c53380288a9b074c9e4809f04de0f3c2a686af05720ec4a6c8c41055a31142e4871711ae04249b8c18f1d974dac9b882f68a9b074c13783cf0a9a1abea438c288a9b307439a82ad174e0cfc0f08fff28f63f7a0e9d3c903a609bc6468bff074a1abc3ce83db29b232141568c89278615fc3998515119221e42a6812b1d96068a357d3c90d5e318c39a82ad176a0cfc7ff95430e89554ea658c28aa97532c624538b87a24e2aa8ec8c927854e2e8aa915127154f260e9809f076209bc091930928be5724ab095d90de63d843ad87551ece3da438187250c264dac15c8742a6d70bdc32a82fa8f8b1f1407e41d383a64dac04b93c8aa071cc42bb53c983a631bc1378c290486027c1d8878527da33ca9b5d36b03a6025c9e45487a28647b29e4c1d31a0256a467c536ba6d609bc0e994cb27914fb61e780db0d9e13e424c945aa7d7216443784b50b3614b29e4c70d185231241cd91ed106e456c3b985c918814ebe15c954a8d5f09bc5ff8c6f072e1f6441a9151078a4e9c63182b907b61aba17ac2f52ad54dae0e9809718dd410eb2587d883a7074ca47809e9d4f13847b242f58fca0dc2132c3a52785093e05786a504c9074e04f81d327e20df4a3641d383a6532c04f81d3076259241e7870d04de31245a18c4101ae093c2e487df0fc6456c40982f507a61dccac783631d4d3d3607b826310263d327fdc2431e1d3de639a8eb181ae4f420e9c09f191a074c1d8812328be51b41be82ad04fa0bda3c6d15505170f44aa741d384de2ffc04f81d30bb631fc352904283a745d404f41bd9d6203da04fc1d30f1a027c1458f7902e60ecc0de8ffa8f7b17643de4f798f1a09bc7bc47bd8d761e1a0dec3a30156090c3de936b03793dc68a8953c8f1b0a2c1d9809f0f2e1e043c2869f0f1a4ebc1d180ab04863dc49e0d5db04cd4ebe3c6809f05160ecc3cb87830b7a1e0434f878504de0f3c9d787df2c92093a9d7c26f187602b49e0478d813e0a2c1d987970f0616f43c0869f0f0a09bc5ff8c7f01561e347b8539b83be) (q (ReplayFast.packedGroup 6 0x394c2208e42af075e0c220844b1c895e0e72a84571c7d5e0632a8724aeff1d0c712577d8c0a1d22bbdc6130e815de63b58769036a100c32b862eaeef18e429284a908255dd63aa8e94aee71d6c71157718eb63a3abb7c74d1c715db672b8e470886351abb5c6350c663932ba5c3ad2e95089e03782270125087e0378047043e024abb4d46d02515d9e1d5818eaecb1a4413086aaaec70ba4932522d8cc248b2bb0ceb50422082c7e65747878a170cba3575f8b0e5d762df85eeaeb70f0c902534781b213fcb5a4f05867a561a77bc5e307ae069a20bc0330c76105a777ceef1e0a3bda3f5c7eb268d0e1e1c38381064d573eae7820704023b4a782d0c708b243e2777ceef1e0a110c86d4eef887e113477755fb930e57ec51b575992e225d419a896eaeaf08bc91b558984ea4c8291bc2752b1119ae3359236aeab3f3c7ef82031d6d5d4e1308ec2aea356f489c574f8af635aaa41c3c529065bfaba6c06f03f11e061d68780ae971e643c157498ba217ac8dc9170abdf224c3e9915b29ce53fc05295eeaca359441f55747873617bca958893113a456c41f85590ea20f9a3b7c8bf0ab1129e2c387170b9a1454a218891112621bc8ad852d0ee61dbc1b284a710595d161d687970f0919c63388430ae8717cc9009600ae830e54b9fc34328555cf62c085eea8d34f5c38f9468ae770e7c0c2454f8e66153ab9cc3cf2a5509e61db82788307173c0c1551980be54620d0c3c90341568e1d59648aa2f170cad154478076545a165c03b05954dde1059376a5a70e74a234831879620c22a2c3d10a89474e03392d280e701cc8e953ef878a4fbab1ec17705d258f4767573787963162b93c3992e4d36b66d685eeae6b3bac2298f00ae67456cb98c3a50ee55cbe1d18186ae5b0dcc195572b8272041a976c1b725d95ca62c38a9cae4f4b2c0c342bb823a0aeab92c9150e2e249ab58c0d72d615c8e00b800d018141f683e85f0aab719fc31744cf899e556a192c3250ad93b862e085bf17bd095612a869c9dbf3b7c2208ee0ae43425c221909cae3f0e6490257099dd65c2478056bdad7a2382b8ec37d06e60be2b8dc3c524095c6690083eaae2f17743c35715878a3eaab89c5050a0e2c0ab88c45b21914ebe0bc93aeae1f013c21146a9aace1aa2b86c4090c5618843a18576ae170e640c35707ae0e435422190f0ae1311047795707889e116c85f57058b8216fc67757038b8216fc63d5701a98e2a5ab7fc39b0fb15bf632886c48577147415d56fba8d6419c9a256f9828e58dab7bc5070a0a161c68156ab8a0e5aaab7ac5dd23560264a9f52858c9a4a14362461fab4e187c39256f38c8e192c17c56f18c92108ab77c5c30b7e33eab76d1570a995bae1e2939290d321a441e56e98b8a17042df8b0cadcf1cd457856e58b8216fc52f55fd8bb21342093c3b12bfa0bec17c81b5024d5b8e2ed84d0adc306d40db823eadbf0efc90156dd815a2a42996c421002618ba15dc2bb265909be1378fceaac70ebcab156a38b8617142df8b16ad435a8cb5056dba1ca441c2278ef8adb3193c20e555b8c9e556ab57d6af068e0cf459256d787320e5c1cd8ac8adab3d5c7f980f11e3d415e82b96d51e4a03bc75e56d581e203cc750555580e2011c049507d8fba067282bcf5d1e1603d4752426984d20672828c0af01562a6a827c0472bed3b3e17295549d9b304ca638aea8f7f3b3c8278ecd040a08443df504f9d9e084c10487be9d9b3b34105904e9d9f3b3c8288201041a1efa828d07d04063b8a767d05720a2081c76756d38ca61c92b68c3c127255b3e2c0858719ed5b36372848ead97187c28f56c98576047408356c7828216442b756c580e601d4b1b56c381ae2712b60c5c30b8233d2b5fc3b102ee56868ca95a107215af643a85f0ad77187c3098724aaf306d40dd9578a0f7078483d56b98e1a4e4ab5bc58717294e4e1cd93930ab155e6316861b2af1461ea93839b230d5ad61e196b38be21f740cf56b1879a52d2b57cb27067e2d9ab56c58b0b0e339ab55c50517a90c4e1e38312ad53170c2e085bf1a215a9e2c38b88ab8b0bec381936b2b895a965fa83a518e14e3e35283a5271d5a8e5e983a5173d5a865e793c317a55a7e00c800d0251068609681a0a8570f14a15569d8c561864395569ba642513493284d4ad331c7476c5697a4ca4e340c75695837e4162191c32323c95a0632a8726a3df1c0c393861323dd5976b40965d197d5a0638c9680ad1b5984b46862e9e9f3d3c5e48bc1066a2f42b49c0b90242063ab48c75b2229521e0079486ad1f003c00680e4ad1b48e401180e2a1730ce485c566981b659a2925d14d10090a661e5873b0532492c18953a1873e4e82b39d48b023659cca69568b837e2f429d0c5cb27415a2639a8bc8a2d705cc0ba8aa0a287450c1f241918bb604840c85161a2d64eaa144d16105114ede9db93d6a7d30514035816e9d970cdc1e793e88f4f0d5c091945f28da0df476542c982e61e9c1648188817f0ed405f5687a28e32cab42c3cb05315a0e06b952ead031c5c65c567f837e3f72b3ed391289a1e02b3dcf1f24ca3f3ab3cc29329a559de1ca82d8832302ec0c85675872a0e5c6075673a9c60382b38c13f02d559be1ca83e8acdb0e6c3ba47098cf61c222d5c729209512762d5849cacd7090c1ce87a4acd31b3c277549d8fbe) (ReplayFast.packedGroup 6 0x9d46da4db99b722f2a757cdd91a5a110c6e94db99b6e000c2db85a50dde48dc26c4db7800616dc2d284d304fa13426dac0030b6e16946da932109a61b9c26c4db58b6e169435f86f509ad2f2e5e58de89b5336a469d84411a712f2e6e087f71bb2113c6964b25a45234fc2278e528fef370400180472ef21fdcafa93251796395cbc1806f00da36dc70b806b1b0a16b41c1838902ca2c947154bcb9b82000c3fb9325008e57d4bbc806b00da01bc5e584411bd12f2e2d683830712391c70a8d831b6a5e0c0b28b251c511fdebbc806b1b8210ec3fb8bcb1d5e36e436e954d087a361c2748e6caa9b360c2748e4a9d5f34d48f94db9af0a3aba5e5c7f71b822f2c32586572f0a395a5e5cdc109961fdc023843b000616dc2d281d904ea135c8f997851cae1bcc73047f79b821fdc5e586f51cad2f2ebbc806d1b8236dc0378e1700d6361400185ad07060e245928e2b02ca5e7a592c1ab06660824183832701b22c923fbd779058a0e0c03585ad00da06ac03780030ece0e24bbf844b08825e9419983272a9a1fdc1bd83891b722f2c6da554d86f60e2470c8e1517970584bd147f7860e08249538bcb164a1fdc3aa83d1104a54f41a488e307365532bd2c37b07125e7c0b281611c525e8e93f82faaf3f370421d93592f055dfe37a8de8aef3011c21d80030125562672b8eaf9c8e10f47344dc18876000c6e095552f3d370675794f508765de472391f31b8234d600185b70b4a34d4ac484d69b835de4a7a8dc0aef33abc2308463039b3914bbc977f0eaa1d340e682eb1cde1bdc74e577f8b5a10140da85a50ed616dc1c786570e1239c474fc6f71d3d39163b48e452f425dfc72757a18eaa1d3471482eb1c995e7e7578e5f1a713abe757845b0876114cbcf8d3f0dee3542bcfc0032aa91fee32a86510c2618d41fd83012662015c03d807d00e234a46998d431a92353469286610dc6352c34882850ff65e5c6a747fb835e1bf418886110ff607a2757c00329ea3abc6a3843b2aa953d60da864b29e9479e3b4867b23cd39069548e4111995e7636f8e60af3737c43ad8dcc9c7738ec71c87591c5d5e660199060aab71dac3b484052ab5000e10d8002af2b157c3b492be800708ac0014e25af2a38641758e232f2e1d3471257978ed25dfabcac4050ed616dc1c785ad0b4a06d43a98e250e1219543ac8e2284831da41205791888247d2bc0c2eb1a995dfe33d855b0e815dce72687591c894a5631a845b252958ae22d8e42a48b1d3474a42eb8ed21d9c1759680845f1da43a087430a720c0c9224003800608bc6f45245a48a19aaa7ac76b0ed21014b15537589464a360268275249d000e6e680030ed21d9c3af87550eb65e04946535f8ed616dc1c785ad0b4a393c71f84050e114a363b48e7d1d363a742af92d50e823a4c33d8e5d09c21bdc7374e3b8ebe1d6c73e4db389c23a4a6d8c769116f1d9c392485380aa53d20e6c7670e9a5aec71c4003845a07fc11780031a6e384c7198db300ba19844298e3b116e0734714925f115a1eec44641cd845a34dc1178e33116e19840ff876b0b6e0e3c2d685a5036a100c32b97790e1219d47158e37039a22a4456921b0f761df471784e101d638b49ba8d5c839b08b469b822f1c6622dc0ff87690ece4a3471c8db1039a5a02946c6610c661a226d8d25706f61d9c1c494a12b8922de22d844f1c5238ac33d977890a708b40018d371c2601746d9822f1c6607fc45b87f90f760aa4429843b08b64d6471448538e9a38e4a5092c31b3515d62588414800708bc0ff80030aea214c70e805d0cd21fe43dd8db11c8e00cc0438eaf88aa39a46e0c6f71d1536c611787690ece195c3a887251d0d214e3aa80028aeb08bc11687551a8d000e117838907060c9c11681ff0ed2000c2ba82411a9d15d6202876b0b6e1da41c785ad0b4a06d44298e1d1b62389402d867b0e125de43a586551c2a156c711888d1c3215d43dc485380ba1a0433d8e891b824a9c3fc87bb111a393c4298e5f88764d62446c45b26bd1a0602e84050ed61da40da97790c5e195434097910e96156c3b485ad0b661d0c2b846818d021da47448e471d0e1d2c01980870ab61ee473b8575908a15d2340c7690d023a24723874b08b2156c73b46818ed2118c22d8e4f23ce3912001c22f07120e0c193822d03fe1a04bbc80032eda22346d4c44f08b638fa446c22d2f2a34ea001ceaf0ed2000c3a18d4e800722340018da8911b1da43a18dc080070c1c001888d254e395a001c7690fee1fe43e787bb0006021c29c80330e96393a6d4c7692efd1a061168eaf045e0e241c1832703fe196c3408e1d1a66385c712844f1b521edc90d928c9b53113c07580871ab600bc13a8d9929425dca340c22d1d5e08bc0ff86810cea3a246a78dc11cbe113c95387f90f76214e07580870eb635d40178e9b04ea52846d44681845a3abc117838907060c9c3408853060e36ec30987690ece1d6c3928dbe90a7196c117822d03fe079c3fb87f90f9e1eec42987450a725e5c72b8db71a76000c21d845b26b238fabcbc22d085610ecbca844f26b25db2bcac43b045a351c22093591a7131863998c60af2739442218d50941f1ccc507576faede38ecbc8c75b1d355dbe3aa976eaf1f39c4bc6c7551c595e2e3aa8e28af1338f43aa8e9eaf0f15749055785af0a111c2298e3eaf0b))))) (q (q (q (ReplayFast.packedGroup 6 0x39c4bcb8e648467570c2ba4069846601a46ef4233882a1b7420a86e10612105411980691b6e109c001876b1ace3a2c2718be1251a356c10582091a461b5c6ae4be180060e341c18d7f1aa6082413a8d8124ca58f40634309882a1b84745876b082a359c18484e32466210c422921b11562f826b3c2950cf21b525f0c7f70ed2389c335853917c24b54bc44be1861218d432f8069084e1fdc0018d950dae4c92345cdb7130510560348db709c210544c18e8c882b138418482330fee18ec254868b1a9600cc20a884324362f843798e9697c3352c742865f0426082ca7b8e371c421ccca798e948d1713842db85ad0b4a16cc3458be109c636325f0ce85008e08cc034842700060e0c36b8be100d638dc309904f041207640ed848b1c420a7c0ad96fa8d17000c3b58769036a192c11a84e31b1e0a7cab7868b209d2f86341823300d2109c00186d725c638dc1048e2093071dac3b386511b491b5e023806b01260594245466d8daa392a119c233061301a47218e510dc21384725423380d236dc3fb80030ed61da40da83090dae192c6ce86d70c9608cc03487f7000606d46d8876b0ed239bc336852b1306359a36bc309046600f40348db70fee000c36b865517c2197c6d095b31cdd368683091ad1b452f867348e87095214ac5ef46d7861218ec119803d00d21fdc3b487670dae197c3449273115614ac422906117c11b5e184863b046600f40348db7084e1fdc0018e691d1612a45ea8415091e211c02388b103b2096495286e11d090c2611980690fee1da43b386d71cd619441848e690cbe49cc2958be18e4a39ba36bc23300d236dc3fb8003269a369c36b8da10a562f5c4c18db317c23a0a6d9c0030ed61da40da827d0ca2359c6b646d7800612ac5ef852b1d1e36cc36b8e869b4f197c83b8233269a197c3fb95b31b41369613b86c49b47197c92f4da180063a3c13e8d729b3b12a45ea897f1acf1a2c317466d8ece2f5c2b4c71717b908ce119856900a201a46db80030cda359c13a81d50246031a336c23300d236dc2b4866d1cd6000c9b48e6f0ece12c45f2871717bd15d601c85748cdb000c9b48e6f0ca248a471683090eb639a2184c6e51ce508ce2b48233095212ac336830897c3192c001931f1add19b602880030c964c7c001945d1add0c2625584a900064da4184866d00064da413e8e352ee23a0a336cd5d1ae61d6c6b6430980064da403484270fee1d9c91482e90ca23a3c336954c846715a40348db7084e1fdc0018bd517be0c24119866d82be123a184c0691b6e000c3b38be50e2e15a4336800300d236dc3fb8bd526d2109c1848161091d0c2671c800312fe1dac3b48383071206d4325862f0ce619bc1948e231d360c245e3466d800601a46db876717ca17244bf87f717aa109c3b587690b5a0e0c1c485b3036a122c32582330c5e19cc33783290ada2f1c38b8be10796235a2b4c0691b6e000c6ce866d0ad22f7c001876717ca0bac913466d800612a42558da304fa35522b4c0691b6e36742b487690ece1c940348d9d084e1fdc001876b0ed20dec3b38389036a369c17d954d03b60054023862f091e13843368da48ad3000c1bd87670712194432a936b1b46369c2548bdf17ca1c7c5de4069a69a5dfc03485792ee601a42bc977f0ad21bd421387f7000654646d08dbb17ae12440af87590cbe369c420884324361df40ac8dbe9b7714942938d4d02be369a6d0d7832efd22ee3ac93988ad31bd445d8e4700d215e4213856909221fdc3b3934d1d0e51f43ae85250e9e32a47198e8905d25de245dc56900d215e421387690b5a16cc3ac8753269a353474d820b1176388a2b4d34d00d21bd49618e471d0e15a43ae8e328ad3149431f8579084e1fdc2d687670b66057c6d0856910921f240ac856f1b7614fc95b87191a354b0e03487f70cbe5dac9618e4d28f61df46df81592f074b0c9cc8068a8f71fdc42788450ad2369c0af93998ebe38e2961c75900d135a63ad8e2e80d35dfc6b480691c7b1bdc71e523789ce20b271ec75b1c7936ae8e596688ec31d849cc91709ad34d346f8442b80be4b0a0f4c0030b6e16b42d285b30dde35a2034d2370dea1fdca3d82eb03d23a1c74d865f2ed653cc7118069115236ac3444069a9e6388c034865f0fe6486c21585390e8a0c0c9478dab841605946a641e9a46e3a7ca3d86f50fee36ac0f481631b4107a60f48e469b5753cc6d586f71c4d53ce3b4867d29e536ae37b81df05d65dac32f87f702c636ac33585390e8a0c0cbc1928f04165e4cbcf9791108a22ac0b29324af3f059469c579382ca349a6d5cdab109d5e0e3fa8dab908a36aabbcce471b4207a68fa88430fe6486cbbc865b0cfa19d470e8e8500d219ac29c81e90e895de63b487410e8614e418f866b1c394c96992868883d30c0c36781e8aa9b2f745eb871f177551ee37b8e809ad339e498f8d68a69b19546d85237a46e5dfa39cc739114148de37a86f7246d4c966a8820b1c4d48de3988dc105d65e226d5ce9d1ca25e446d5522980a24d32730c74d1b6239f26e0ce8b0e9a3a726dad47b108519a610386689ad312c46b44bcb9bda13a46be47f788761fdc5e58db523e6370473086f12f25398673084490886390a730cd3f087a34e26e0c7f7087636d48f98dc1179634ec71f84551ca636e63788e609b6b2f2c0018db92642) (ReplayFast.packedGroup 6 0x1fc6ce94f5039a4cfc33f807d2ab6195446c829323aa474424a855b06160bac74984e51b210bae17584e524890bae3a68d92839b0734175430b9b12139474242eb9b3a53d403481ab09e636dc07980f51b124a346b641cd839a01a40d584f31b6e1fdc001876b0c620bac70a820b2a0a07a445482810fe60c2c2568d61263e4a343098d8326aa19b2185cd9d29ea01a403f81ab09e636dc3fb800317aa12542bc8e4485d706ac0e68d9d00d21fdcbcc88451156541417582131c4a384a175c7f700d207340d59799108a22aca82925f0cba389c3708e20839b0e3c0d581cd1c9212ac6b7806909e636dc079928d1b1507360d584f31b6e07344c18e48839b3674a7a81ab09e636dc1858069006601fc6ce94f5035613cc0e68495242a210c3f9838f05d63674034831f1c3e198402e81e706061cd48f39040863f36740da955b0caa3602175cd9d00d206ac2798db70426260c71a82eb1b0107366ce94f500d206ac2798db70fee000c5ea89831d06082c8ea8e1e80d3073403494f51a7608d412c8e3f0c9606ac2798db70fee000c4c1931f1cb2358c31d84a90aea211c45892a50dba396a0e6c069039a3762188c4e51b0907360d584f31b6e073418f8311130635221c7c1ab09e61a2a188c069036a354c1888405035613cc6db8769036a4d341c787590ea63a3c74d84150cf61aca1c7c4050ed616dc1c785ad0b4a06d473c8e7d0ca21d343848e7e862306ac2798db70fee000c1c1838908ee4b74238841702b64aa42558daf199a37241888df6882f000c6f5827d1ab10c7e0e681ab09e636dc185c9831d0507360e6830b1bd2374c038800307060e240da84172552556c32a847111b20c7c7494471a5ba056c0b2832a882f37b40d584a91b9206d43b4876b080a19dc3178655035613cc6db87f7000616b42d28767082e08245ea8be508ee1b843018bdf17c61c5c2c38e7c882f06d43b4876b080a19dc3178655082e05946e64417882e1b8474044178eb21b8474e430b839a10143b58769036a351c6a586770c5e1954119cd4d0e9a1d646a797971a8507360d580030d2207346a38d390c62197425482331a4641dc9198843108e22c435384e51a4a0c2c6998293267d0c2e69c83fb035e08243cf8d370e1e5e02119c1ab09e636dc94684e51a4907360e682330c26195421a84772ee606ac27982330caa0734363869f0b5a16943b384770df20c2c45d83f70c0a1e72185c1ab09520fec32e86310d2213cc6db87f70ece39f4185841314b236d4688430b8a56367c0af8d6884670734023800303b209d403481b517c2011c00181d904b216b420281b50b4a1dac2db838f0e1218c40d584a9254a22cc425923320c235d401e87531cc205846aa41cd808e06ac34887f70006391c31d84a9039a076498f8259046635b20e6c0710c2619549708e870356391c254863b07f61a442798db70fee39dc292977714b2210c0e6879f0cca198c3ae8e1d1d124a5c71941cd8a4a1d9c3878d10835706ac36b8069039a395c0348db8839b06aca7a8de883571b5c0d581cd1c961b7c72841cd83561b5c0e68d9d1b2a352c36f8d50839b06ac36b81cd00d25e7472d41cd83561b5c6b387f70006073417586e306163a4a18fc7591cf50c2e3b3830b1c42082ca828759115639ec422846f0ad2105a185d2a9063e49120f4c20b00ba48b20e6c1ab0dae07a4371846f0d061fdc0018383071238dc10981cd08e239041938dbd1c422f14185868083d306ac36b86e31cf61d7c71b41cd8cf65dd20d5c6d70ae236740d5865d1ace18c43fb80030ece1c443fd88451a4e07a42bc846f1b9a084c5ee86f7039a00cc2ba8e1b0d4a2e8413a8d7883d3359c31880690fee06d46ad82130d1222a445687f30f7607a472686552ab64d7c3348e1483d318c43fb80330aea386c6b98e7d0caa07a26b9c7f70066386c2518213108253bc44680591afe35cc9468d909aff000c0da865526d236326adc0031c5238bc71c884126d2366a693c6d70ae238f23fdc65d0c621fdc0da88ab0d1254141098e132ab6195471c875923aa11bc71747119a6e1d6c9a68d4c8ae336740d58d670c621fdc00187fb115622a442287f305d615c43888d391a9a15d48fa8d231afe349a388c2eb108a359c31887f700061c449aa8e151c4615d48fa8d5b1b3235fe13a97628e23359c36388451b4a197434886310fee35fc0d7820b00ba079c18187109aff38546bf857500ee494c6ad4da58c621fdc1c6838305020a6c9408e150aea00cc6ad93751c35368e14092808e2321146b386310fee368c17582411c9e3a6c1fd84170e2222823fdc2eb080a359c3fb876b0b6e0e3c2d685a5036a368c6d287591d3e1c24bcb94f31c3254143fd8e449b4b353474d950529e6388a6d1c2eb0d061bdc6e04d9d80d237620d5c0691b2a06ac2428e551b3a1d7c7154d9d80d208c43ac8e5c8357011c36387f700060e342d68383043e57dc0498e171b0a0a6c0368285035603645a64d95800635722b8c0030b5a16cc33f92a900fa470418f91dd23a211bc2b847fb9a8611bc3fd4d8daab636626c0ce8f0e9a5e5c8204d678dde1bdc7484d5d88e655526a9ce490ca22f86bd0935e8daf01a472994f51cd20c240348e5329ea39a4202876b0b6e0e3c2d685a5036a195438482eb2f1d10563b587672df90c26737874d0eb2)) (q (ReplayFast.packedGroup 6 0x8ec69b843f0896437a69bc4050806431c22b90fe9a23178c2eb86069307101420189832182117485e49838896111486546818bfa100c45989831a2208ec3404d11916617f411d86f7224a260c22084031a223dec37184e921ad34d62f185ba9a4f0f74a664d11803a22cc01182a301cd2f86514840d145d2e862cf81929307101420190bf116617f411d90f108a6439437b90f89167005400e843b012617f2340c681219211048834681888e10f486a45fd8806101434085fd0fee1bc477747f7ae0e1134231845921811a062fe87f70de2260c2028403116610fc2258eec8bfb1a042fe4a5f94fa1c745004983880a100cb8448bb91e202b44d348b39dce115c77a47f7880a100c77745fd880a100c2fe8eeb1de610f477c45fd880a100c2fe844908aa42fa2fec4050806432422190e48bf30f2483e45f789c2411220cc2d10eda186431585fd0832175cb929558883317dc2fe860b2056101480e85f90eda0b441c78419080e10242dd85e30b261f6e4a584e309c24f3a384d02909c2406a2fec2d10eda10642fb85f90bf91b5e2e994de8bfb29643cd840508061b5c2fe8a59071e101420384091212288c2eb92f3078a16ec4a585e128ce293445988e10e661f94819962d20351b5e52c838f080a1b5c80884e520261bccab6901512121d4c97993d112951b5e1c784070812138426c901f0dae24242eb92f309d216ec4a585e127a214f452646d7880a100c2fec6f3091517e62fb84051bfa37646ef86e109c237b22fbc76d05a20e3c20c850f12121434522959f134645140348575871e175c3fb801d080e10242fc85bb0aea178c7b580d9129510660bb86190c565c943928dee871f1014201841885a31014201838f05a2106620c85fd0bee378c6eb843d09b117f62028dd9088210f45ea8de88bef1b5c20c8407081217e438485f70bfa16ea384c40517422f5418f45f9880e10242fc85ff0b751b5e20c8405203a1b5c21f84d9206910664c184050806374c80790031ba2111452c900685a30e3c202840314be2f5416890032012113c2258eb9200e22ec2f9889322b645c40b2875b1fdd0b461c78a5f17aa2f84221843f088240b476081651fee106405294e702c21f4c3ed8f9b112623542f9917105a21fea20cc38f17c2110452f8bd5204210fc81684431d8205947fb903d1e5200e4688816102b63e6c7d880ff0832224c2f988ba88331c248bc91c922b61c248b8863f0831344625886eb206d2f861c78a5f17aa101480a845b08ae3aec8098be102ca3fc25f0c76d0c3218ac392840514be2f5480a875b20312f5637986f520552e86228843d2025297e1c78a5f0de61b5a52fc4050806297c80184472011297e21e845320291b5e2028403201e10f480e46818d02101420186d68ed7116cb1c46d78dae3b9c2228ee88daf114421f8ef08d031164340468b912617ca293c1b103661e921c7c68b071e22ea291c52310590e3e3b5838f09b31c446ee8ddf14b240aa1c7c4d9002a05fc011838f0dae030c3b58a5f015a143c79244d98c561db430c872509b2149c38b90308d171dac2e885f117421a2c1c7840311261f4c8ad94e729fe029434f850b09a92e8626c8ba111261f4c8ad94e7096253fa5d0c76b0ba217c2345c76b0ba217c426c88930e12297a2efc0ad272d13663b58403200a13643b5898311761744a6094e689b3029434586eb015a0e3c285876b130622ec26c817f0eda177a26cc407080613645d088d310ea17cc2c38a5e97430e9c9e18a5e9307260c34584030bf217fc6e98dd12305260e20190049167188431587408daf142436b476b871e1dac27f8983080622cc53b8dd3201e374452cc5fd0bee460a459c76d0c3218ac39284030e2e402a3b5c76b1166296427f8a7694b313cc36b8a5e91670e3c384889314b2260c2bc85d10bde22ca52cc593130713cc2028403091629644c14a71878a0f9a52cca590c561db430c872508061c5c53885270de644aa538c6f321c5296600a817f004613cc36b80c30806297c056876b1e41260e27f88bb94ee22ce8cf87fa8daf174c36b47fb812e27ea3cfc58114e11dae25584a92b351c263e9915b2c8214ac8b8438f94921c5c3848a490eda1864315840322e2234c89f96410e4a0e3c8184709874e05fc00a8403004615e43848a45018602b4a8f87d30fb6224c46a8d6b29fe29443b586010bfa17dc6af8d5923051dae2018f3b1aee12a43fb8f448e2318046fd87f68e131c4427987090f3e1fdc3b58a508fef18042fa85fb1bfa460a3cfc4f30ed629443008dfa8ed717442f7974911261f4cb20852b14911c2638487118ba2100c36b85d314a257bc2f747098e122944300868a8e1313ccba4871714911b5e203840329be134c34f80a52b35149e29285272b551a2e201900e8d031014201845f089a42f233bd23901cd19b629584188637010cac8431986360c62325c05b0c95199631b86888c9700c410680868aeb175c91f85718bc6181a2b4d3d52cad11c631d8574863f0c7c816901f088e404a20bc4171f5a150480d44178a7e14f47da4415871e3e542928f9e871f14a4293900a863f0c7c810844b20210c7e22e844520290c2e4ae80dd13a50bae2ea974a8007000c034c6f71bf9000e0348002839b138c2708d8e835716b42d2977c80d334d49b14003800606d40d584f300d2) (q (ReplayFast.packedGroup 6 0x1ed64bf898f0d4a25aa2bac5750a86076c25786c71b62164c3da838f14891ed61cc83c50f6a547a6d8c4f9121d15d62a181db09b212ba2a1c96709fe15d436396e50a8625846d845438aea5b9427f89670a8617c26d8d7151f560f444a34be197c2288a4d8c98513ea06fc4d84bd58a0a141c5224a1ba1a643bc2218efe8a871b1c448889322a2472c3c8878b06d60f145148a350932150c27549678c4e188436fc2a50da915d620384030aea1b8c36c96e28aeb259c2ba86df1b21259e27f86c7080e100c5ea8db10b8a0b447d585f106be0f441e5889312ce286c3e98187014a134c2cf916e9b6313fc36389270b863eac2f8835f1126456cb92877297ab13fc36f850b1b622f544844db185a22f5452b4da98786153252fcd6914bd29ae4b5897f240e263a507c735141d02c60588a6a9b4f52bca564da59b525db26cfc5812219277e8c5819e9337277c4b981bf133536762e283992eb52f562018bd5201d24562e285bf12291dae20284030ed652c4220844f1dd11dae2028403217a1dac8734d9ba0d617b26ccc85d112d1dbe1a187190e621dba6cad20107cd364ea6a89bc9b235484b25496792ce23a26c5c5eb1af34f1c4494d7584063f4a546c6bb287113be06d84ee95031f742f64a7786960fe24b3c2d112cd28ee1e69682942b35e48d549d78c3218ac39249b787b604fc9a24961880a17940a094d92e1924862e587fb8e3a4602357c5dd077250e43c289fa85870edc9f041db8586076c1dc87fb0f0a1aba3fdc2c30ff61e5c51d47fb8ff60b0c0ed8d75072a0f14b009741106a2a048aa85e52a9e2582357d4390d7a26da0edc027003a0054011892113ae28ec1cc87fb03b6554435741db8ff624844eb8a3b07320b0c0ed840708065324052965b030115d62ec857493f71af4a9f49b787721774011953e913f57a443b853085871fec1618a3b151a076c44f85c914ed262e50a97211dc5227e1a18719073646a49fb88d506ce227a161cd8b1b2227ec4eb8921075605dc3138619004e00543158023054a0aac1fb83ef055a095c4db81dd131606fc6e183911f720b0a6c8cd8b13f6186400a82ab055a26dc0ee91a11315363e20a8f989b1b1e5c533c6bd28e1275e6c68a8d054a275c6c589fb073e076c15682ab2e8a262c4db8a67241e02ac2e794449b1b362c4fd85d1054a275c8d4933d1191362e16287fa9af3005401197450f2e4fcc0624d738772065a6a8c3a91ae529461d982fa942b3b7c227845b21211d1e2218ec083b7354430c862b1af205943fd82c503b60d543a38a5114ee1cac38e840508063b146c590188e8f285416286210c3218ac2c88a810e8e29dc39587370e3a41220edc1091aa235e43fd82c502ca188430c801d002a18ac4c581db14ee1cac38e81131fb23ab46f88def124206fc10189b71fd20ed40fd4d898e2e50426bcc7fb1b1228ec08483431b1a522c6bc89209b1b0b1430c862b151a1c9c38c8ffc9b17110c8054d898212186400a8d8b1b120d4c6c683a905720bdc15582ad03b136366c58d8906a62a3430c80150c5627ec393871905560ab44db81dd1aee262a6c4ca8d0c3218ac6c489fb0e4e1c644fd8a150c42186400e8015054a0aac15689d723b226dc0ee898b037e07848294d89942a188400e862b06ae0a94156874313ae47644c587351aff0cfc0f090809aef0d14b4a4d51821235fc6a883ab0326176c01180152ece0aac0624d51947635dc4b08d7f14ee04246a8948b151935461cd952711aa20fc6b283431aa136061d093fa9aef042430c862b1b1635dc6c48a3b06ae1c9c6c08a769aef362c20284090bfa29446c181090c3218acb388a770e4a35da6c5c10914ee362c4fd8113291624826c5d48f1afd3626199810914ee2a3420284090bfa29446c18a810c3218ac38b95270e4a233c3d58d770afe50cc09f90f50a8e3f126c1c5e52d8d36061a995431aed35fe49087fb1af3044c53b4d77942a1884315840315021d1c2bf873722523ea429590d89aeb1d9c0bb85dd230535a638b8d689ae70ae41a582fa94d7243c49386270c320054201802301921b1447894370d4a234c8708f4910ea12ac2f9468b91262164a6e40b185a229ac3138619002a100c01180c90d8a26f405894e51e763d243e984a90d152f56202901d17aa110481e4d6f9212291405889a29adb29f416889149ad737f46fd91829ad31c644f84d6785fe058c17c4d63878a54aa6b0cec904063fb26afd0311fea0b3c7ea4d5b82561cc42b94d55ab9a5d526a9c89322b64f5a6a8c4af0ff5350e28285f09a6f10e42f54575880e100ca4f44af895e143c2ba86e78de6182a29dc41912ce2a1c3999029208a13949e844af8bfa12bc30587951a6d12be6a185750bfa101400e840300461b9c378850d0c0e29142f085e309322934072894b02ea03641e8954f1ebe3d6c7ac8f630fbe14ec25788289a8717546a14d358baa1d9c20384091a69151624c84f90a8934d60bc8d348aeb15d43ca8d43080a100c287848a9a8717f469b45758bfa182c286850f148a15d479880ad015e24248a289a28aeb182c287850d002a008c92080c30bae181c2d685749a6f106452b4983882e3eba459c5e10add1a061eb80ca8bfb17f434088b31a6e1bcc4c14d378dee17f2459c68108a2115c21f85fd080a1bcc37b90e68bfb22cc34085fd0806) (ReplayFast.packedGroup 6 0x150c202838f09b2252c526873327a21f6c2729100922b17142f786eb912218668a8942488330e64782402787b604fc1a79344802b005420c81db122a258401385ef112245444a38619284a246a30cc1db122a251c1e28027080717bc44e883f0261005620c8961002a100c20c81db12c2101430c80272025186620c81db12c2100ca47861913ea009c4a383950a8640bc27097428c3310640ed8403291e251c30c974113e118662a185bf0af614548178de109ce41b2201c41912c2165430c948b02c20ee42ee948f080a100cb4e937f0f0e1bacb6646198832258400ac0150c42186431587410f3a1c94826904b141e297c15c834f27e110664b384191a6a0e3c52b497b85724e2a4b3c593095d251e00a8a2f12f6251c1e8896703b6161ca5f497b802a258451a896703b625ce27f857b0e6625ae28a85bf0bd622448a888790f1e1e2c2a4836b246d259e00a84af0b260e3c51148d78e2e172446b4927878652fa487d719121313fc2f948f7a2aa454489b8d5b284523c61cd872e91d30e6453848bba03641143cfc4e120510d2e1e9834a8e973fac82282851ed1005615580148df334dc9d34323864644221a5c34b268910e683882030422422a204cd611fb908d69e4889281db10e4a2140278b0e1e7a00ac2352a86005430c82ad03b2009c27980ed03b6188400e862b0812033498294d324761d2c50788e91fb63fac10082031ffe05647634409846a550c00a8619055a076401384f301da076c310862b08121d0437c88bb141e3f6c7f588e9040a1bd481d48e9930a25cca0f93d291770d4c09f832c8df3188400e967924751026aa18621003a18ac01180e729a61d2c5078f68846b005430c82ad03b2009c11a840913ae1be452f87b58dee412a37cc357294908d601384f301da076c11a88f111d21be449387758b8617c43b5c78d11211be607681db054a1e5c6c888f71dae243a11ac0ed03b6009c27982352b921e5c6c884d311763cc2269c0ab1e611326823901d09d23daa204c3ab004e005401191ab0bba523c06284c92d3a1e1a203c581298d0bd68d4858127bd0b460ba83d105e908d62e282d12982364a013c0ed03b6100c01382352b92135434f840709a616f4ba284090df108d611a87b501da076c01397450c32005420384030bb65b8c8ba81dd0ed613fc7e9877513351ed620284030d1a024424747758c4218ac3a186190e5a297c924476b87561bb47dc46f9804e03b40ed9745137a0b4447885db22ea26b44cb8627a7ae14ee46988752ebd10266b685870bde531c449892722b61022244c3d1297d10263ba94ff074a23c211ac489046a009c00a84030046030426a80ed03b6007400a850712ce1022244c027046a101c20196e30756176c2fe80ed03b6064c0b084fb08131014201876b0dca286a11ac0ed03b6009cba284070806268c52b85c3074a0b4448496e30d3e1dd446988750193170c058c4ff0be1009e07681db01622f5405886210c32009c34780270476100c0648409219a101487480b11dfa110c11a44098dd2009e05886270c32009c00e80150046102436282ad054a2854a2e80c501264bb47e9876b12f635bc4b54409819202c4202840321d243348878441046b29144d18015004603147a040c98a861a7c06482350f2e1be211ac0c90162007400a853b055a024c3b540c98162188430c82ad0d1d02c615280b10f2e269c011801d01ce150c20290ef223613a47c140b1934e189c30c801d0d8a02c4064868d091208d47e98409054a1bcc8fd9119210e42a410087b48813188430c84050c5605641a983570e861c9c2b98a5f141e4472064c5430c4e186436280150046102406489a7004e007431586f9055a0a941fb92ed12fe1c9488791170eb6428a058c40901da076c2028403091a123c2bc86f30161102607681db134e1864202801d002a100c50a8409091a123c2bc868d03b23f4c53582a50de647ec77f8203210d102600a8023018a03b41d589a703b61864202840308120ab40ec8fd32afe063ca2f859f02c2054c245856f0de6367c4d849a781da13fc0ed498f97963762388c3cf0d9e036c9e2453b948a268c3528a5681db1e6c2a184af01da17ec2e985d50c4e188430c82ad05561b1437c85930d1d03b638885e10a760bac076898f06965a724c7c6210c561d04507904c81db1c442f0853b075a34d4310862b07f20f541e9874b141e007401180ed0a86101480d904509d23da2388c6090e2212ba4b3c2ad01251b6e36d8543080a40447ad84e5202d1b7e06c96448db7150c36d84e31d4d1b6e7ae854309d2409236bc4e91b0d14ee25787110a86188431586090bc2178c3a0853a8a87189c31086df0a8515d68cc94368a87150c0ed8575095e15e42c794912d3a259c36d937f0dae290453e8a871206280236bc6d712cf15d42a181db292212bc2c9858f0af2288c52489e9149a240e39993ee8daf150c0ed84af0aea175c36d86d70bea35aa36dc5750a86076c2eb8177095e101420186db14b20dec6d2816103251b5e2a181db0aea5244b4e8405080635a4871911f087a44122bac5750a86076c28686d90dad15d64b3854303b6005401185751452240c06180ad095e188431584030b1e164c51a874117c21ccc79c497f802a18640ec8fd308061ed44b58261134e12c48428205219525ae79a82051e7d)))) (q (q (ReplayFast.packedGroup 6 0x135492b8fd28dff18fc1fd94f103921c5435046798cf20a5418c81f68db718d432e84b126751b5e02784cf084a194c3c346978d2e02742504015802a457a368c0152659049e00a81268d670054ab14695802a568233ac0152d7d052600a81488cd70054974462f802a59ca070c01501c1094e00a8252871700541c545b7802a50121f6c0150d650e0e00a86d086230054a6d42a7802a48f2119c01523d108be00a862e8053005401441e78cc201741068031045e079c043863726361ee2117c05d041a00c491842278cc2199210dc21b1f0a138c879421b89c213947bf41cd84364c9a0d5c22d1ab901960328ebb087e3ae2032c459089a400a000cdfd000208cc0e6831100ca1bdc0d5978703560e0c1c4832723ce08bc11382a71ce2114c72742a7854e114cbc642a7844e5e2a117c1ab07060e2419391e72edd06ae1c48b250d0624cc93f838302b60c9cbb787690e86184c9104065862207341198683000237f40018065047e06ac1568748835706ac3008ddf1b9237343aa8df725ba3764270822f0cea37b2032c2a7000208cc18881ab0b5a0e0c1c48dc91b9a45741f68b2911c20f443f2819d025601921f6c00104660c440d582a70b5a0e0c6e48dcd22ba1b6ca9e8b28854f00041198311035607342bc868300061d9c153823f17ba0fb45ed85c31b9234b46e18dcd00ba18dc36d973924590fb60008233062206ac3418003054e08fc06683831b92373436d93d11bee15a459442a780fe03340008233062206ac0e6800306f616943b3838902c20bdc1538dc31b9a064c6cb82cd195a2b7c64d85d10eb65baa153c00307120dec17b85a50ece370c6e681931b2e0b346568bbb15be0a9c1f68c06862316dc00081cd07060e2418880010d2a19ac6fe8233039a1b5c0b397952edd1b5e001838906f60bdc8ea86830ed21d9c37b8727044e1b5a34ac66b1bfa000411981cd23aa1a0c001876906f61d9c1c481610d2a0be49a986f70e4a1b5e3269269000637646e18d2d1ba6377c6f580311b411a5600082330ece1ca4bcd466b8b6e37f40008233039a475433586f7164919ae1c18389062301bc111815b062116de8ea82950526263a2d9c5c928d10cae024841e8623419c19581f4861300c402d80868483000c6e141ab800609040d58e008483000c10782091bfd078e9ca856e839b08cc0008de50ebe37320d5c20f040a384a039c6f31bd101961939342800337f437b8000800f0a4ca8440019bfa000c11980010c6e18c40f14001800207340d5823300ca001c6e4805d0606000c0398309115222b490d87bb04820c3c707424180ba000c12087450a7219ac702830f8062021a184c6610d1101ce0e682330002019439a800680cb000c10582111bfd001e0008233035637f40e686e1000601947048e210cc201740034065800208cc0d58dfd00061974039805d03ce01943f988a92a0a078e3768e0680e707346e440658cba001e0f387f311521992000c015061208cc0d58dfd039a1b8419980031a7e34cc6a58d2f1a420fdc0d786610c6e081433284e1115622a469d884523e21fcc0318d2500ee0c4405280990b66001c000806503920894694839d257a353c18781e3050616dc1409251029e1bb421b8d490c463db4039804f1a7116de66087890d960f9445088350dfe209a187c39d000e06bc18782b30e721a5434893728b67000c69782050cc2199445591f1062201dc31b92c524590c460018d2f1a46071c3768d48861308cc0d58dfd039a1b84001838d0b5a0e0c184829b046e37246e1915d040a1f6a031c28500c648b2184c00306f616b41c1806b02b20fdc11b8daf034e37246e1806525b618dc1028281245908ce48d8de88357246c6f48dfd04660fdc0d5423382ca08cc113830908c2114c69c4309ac5634fa119cb250466118418442278ed21d9cb6941cd9bfa1b8448d91d5039a39a474284e11cad073648d91d50442089c00181cd1fa6394c7368311042234fc44c86d686231b3c2748baf0526361a0e6c91b23aa088411383110b6616dc96481cc8b6f13846a580f51ae116ce00185b70b5a16942d98d3b1c06396c10886cf09ca2ebc1498d84862322640e683111cb5226603792eb1131089e11391d512675e14ac44227a3aa24cc024822692672c947348d470892395a48dc6f31bf923de39a8bc48fb72ebc0118b288db70e0c1c4873106524862315d47d27c632b22fec3c3073217142a1d5bd030d0e3e8f691572411076e26796630f0d00766798cb32e82344a00ac38f03b6007400a85790bfa161c5244023a4ba454c9044015802a251c1e2838f297e076a00ac023003a251c1e2838f03b600544a589550b7e5d7ca9588910e62150c8a8814709f6497449984d9127218861ca974289b30d3c99a4023803a0e3c00a8023129616542fe4023928e0f141c781db0046508c9e888dd11c246d443a84d90c4254ac2f9859709c61522310c38f0b02076a26cc38f03b6251ca1188e110ea007452684058b16141c2f94023803a251c1e2838f03b61ccc526858b297d00762028015003a008c07286da880b0e3c0ed8947080a13cc28586210be222448a894230e6213642c8857311ee051c2a144d9928e0e3c0ed9423268e1362310c38f2dca076a2a1c0150e6a24fa26cc0150e66256a257c54720250e3e310862b095e163c3a08967002a) (q (ReplayFast.packedGroup 6 0x4c0dc862d036a00840608353038a0dcc0c583b907620a844ba896d131a25bc16381c30e4e1c647f4926707d61bdc37086f31076409c14d90390f82033407b846103d10b1e4b7898d0c3618b40da87270e323f62150c013004203040e283b10772062c30d862d036a0a847c782c71d6605947ea87271fb214a453c871913d90b1e0da81b71f9a082c82f8fd68543004c01080c106a607141d883b9037e27844fe833307d620dc8ad952713d90716009802101820d4c06285db02ee188c30d81b70c5a06ec0da8193038a0abc1ec82531b863724101815f1a5907161a98177033600dc311861b036e06e431681bb036a25d44b683d904a61d9c6e18dc9131a5bfc6fe800110761bb437086f308761f046f5829b1bd218f406681e901ed066e1a992b2806f0eec01b80af038a066c4fa82c707560aba0cdc1c505420664b308037015602bc0cd80a50d323d5c07780d71d6e272c51a88f28d33071415080370332598405281b5046e415c37786f70d5a089a1a8c6290c461b54b3084872b7e23ca150c1c5006e02ac057819b0776029400d80210542039c34c817929b255748d1859f0b5a46541c9890511e60d4406d8f56920b02948d591b1120a532c4e249058036008407381b703760f141f1883522a21e3c39883290f3a3dac11b86ad81de3b2234cd4cb125d0a861b983db11ca548c4a641c5877600dc05782a1038a0a8c01b80af03360eec4fa82c712ea26341d883c512de36044c0435193ea245c1a8834d11fe0e3eba088f8854302948d582a313e9089e7a982611ec5071615089f507560b1a01bc19b077625a401b834d06a2264c4ce8395038a599c49541c5a9b25d044d7403783360e3c4c8803707b624acb3080d71ead00de0db819b1fbe06d47e78dcb1b9a0eec4b4861b03760c0c1948327232a00dc3f491f10fe622ac9478ff1257a10ec34682271fed00de01b81c7038a485c7fc82c50c821a647fe438f87760a8c4b4419b8776066c4b482a303360ccc0db81bb071e24aca6c83db25ae0ca21c7c19b1322035c0cc9661071e0eec4b48333014a1ab448286ef0db23d7482b8f6501220cbc2708f5a8d5b0664b30899101ae06dc1968f69028e1ccc4d7438f83360ccc1dd80a5036e06ec0da9529125627ac19483d307b226744c89661071e035c7b18f531372071c8d587ed11da22c435649eb83360ccc311862d0e82241639881b7037654a4495814722123ac44c8448781b22392163c0a513ea548c4be419b81560ccc0db81bb2a52121c47282c70336442419688f30e623ac20cdc3bb13ea02ac0db81bb2a5223940da812b028e245c48282f702a6244411f89eb04c22914077819b0fc246d452083290e6250c2520c3d92cc21ba47b1490581560ea447f82d187865bb40ce42c78776121c4fa80ab066606dc0dd9529036a23e45208091120a0b1c0a9814702b6245c2c18fd5059a3e62163c39d11ca0ccc0db81bb036a4424b3088f301ae090c7a982c705a129061dd848713ea06d40db8333047e06eca9489eb04c22904522c6e91d85290607a86e90dea1bcc88c49eb803606d40108a40890f0ccc052945f2356121c4f589fd14531c7453c49eb814a517c19981b7037654a4057801b036a008451489eb146a290675980ef01ca3d4a4f5c9eb0e3e296a51ac1b70376176c97e819502a628be1b9832694530b3c362c71713d9121e052945f0c3618b48d5872d0c5206dc0dd81b51fb2098481f86c50bb64bf43778195204e0dcc07a832702a63b121ddc4870775283e1e983ab23290eee31181b70c5a06ec1dd94d907b6283a500c1b7037654a21ddca29140202ac05781ff014a06dc0da834f06a60abc1ec83bb145e03d451a86f50dde5d8481b82611fad28d60db81b51aea3f8a1ddc1ff002606e400d81bb036a024c0af8165146a142c97e83bb11f206fc5208dc307212906a80950c946b186c009862d036a242c4f591ab037e1cb452d8425082a3f521ddc01b036a142c97e83bb11f21aec2ec81bf09ae3f4c0509282945f06dc0da8eb51d661ba4ba94a29942a24ac4cb8a0094470fcc8ca4997869e0d4c4c989971339286e1ca958c942b0f6ca6c8623036e18b40dd8a0f827e1d041984487836e06ec199952903fe004c00d81b5036e573404980a50042283c0ff8013003606d40db95cd01260084100820f1fce121c7f180f101ca3d52507cfcd04123f5c2438fd301ca4a0a500c1ff014a06dc009801b036a008413797550126121c07296d493eb25a405588ea93e3008400d8013037219d4060834f1e3d03ee07d94bd0be127a600b800d0185275ea7e819c85f70ae41a782fa937b173c05697269363172441449ad9ffe3fd43a98ff68b3712d42cd852e934f0f0c82149a3aa9e13fcb18499b907e153200ac3dd0029246e48d88ca932f0e54b33498fa7ae46e4a2149858b7e25fe14587dd016115160ba854492c30eac2eb938112c2064a4b3d2010bdd1e2e9fc914911d1137626e84e11052236c3c549619dee012c85647a98b7e1ea49eb495b8bda25569678530929704243e99640928f0364b28493f872a593c14549398d9e4f32499c6cf1f55246e99e8834802b178c8d18015034d227e2e58113113d2266047808b0051012e04c804b00291f6eabd94b28f1317542f183b903264e04a7191a3034e026400a4739a0523da40798ec68e2b) (ReplayFast.packedGroup 6 0x1c3441b894b05f9096e0b98835106e209c3e9825b2e5d0ca619888ed078a18b43118741036e06ec3c5833306860cb4194812b06e60f6cabc893513e64fe48a995b68f170f14488878b150524461e28911230e29b2488c399285523b619883c5122223a441a915111d9244619e8a17141623e6399948291db4fe49d38a0a8edf143c92146b98ba6490a1c7c3af04fd0cc6491876f066223ec19e8923077e3624488433192460cc448b8147071e23941e186b911f20d0c47694110edf172448846b9836e0d3cb1b83732af10e3e19894d9122d0cc649181b703760e3c472952927aa04fc1ed834f123a0cc447c85c30b021dba1c7c6b9069e0e3a514d1b92e791ae61e189230d7223e448883431b011ae6491861b0c5a06d448887250b921454a9387170afe0bf446781090d7128562e18558941f3dd41f34a018fa253924f8c12b0a9527ae1e183bf127527962e185ee830302ac0c049978bba35ca4c9c6cf01ba514a4b3c735142d2416229933a91db1c6449148b787ae22da2a2c1b7036a5b842a248b7875a465244dc3b501891ed62e993e48d8b5d8475a8fe704063f5a356c1b7036a3f747f682050dea40f2334c013004a175c094455f8c46006c28791dc8a8b1efc4b7407382ea01ca168c8ed015e242a150c01300420304a90814c837b1754a9c850d0d76505a093c3370682280a050c5c70a8901ce24c935080cb1e949b040378026006c010803700e60a84168870d00ca028409380c11e3e08ec3ad8f2881430a84050855f037606dc194803700ca01fc0de94d925ad06f649a80d9037a55aa2afc0a100ca01fc168870d054200dc0da83db07b25c7449a84d1137e06f4904450982ee1d9c1dc91948777142497940a185420b4403280a102b61c34039823b114503de06d80d9125d028615081b7037654a416881b52212598405080d9036a0a8416881b703764424b3080a101b624ba050cf57059e3d4a032c2d10e1a0a8403981b7037606d4032832722120cb41ed971d0e62598435683bb07a6028438c839d01ee28f21ddc93509a24f42032c1b500e606dc15082d103fe00dc18180651e363c7478f8ea10c820b3c01881c90fd21fc43f987bb251e19a47918f2f257a0de621d94ee80cb01cc15082d1036a06dc11f870d0026006c01080c1018a049c2ed868d036a06dc11f870d03761bd415186e90de61dfc032832907b6598439c8751200101961bc86290c46186c3168021257a19dc80e92bd0c3601941dd9577137d0eee38681b51abe1c642af842915050de64f2871914a50196032844d088a226c75e42d1854201cc01b82d106f20f6c1ec83ba8d33004c01080c1258203121ddd66106e619d434c861b002618b401087250e561ab409180c11e3e0eec79346ad836e004c0da8021047e1bd437486f320ae50e406046998c36004c31680210e561a64060930901891a660db81b502c208fc37a90568ceb598430d80130c5a06ec0da802105ee1c9ca4580c11e363c7c7858f15059a13421bcc2d1006e186c00981b90c5a00841bc80c11ab2355c96343bb8ebe08ec7944379836e0a840dd83290c3618b445b81770c36004c0dc801b0376008433a839107720de2168c02100260a8400d80371e5a03040938df107763ff450082d107b259847b384d106865b0c4a144d1926a035c4df42d194020084009801b024e37c41dd81b51fb23ff46f781b7037206ec19383910256062c7cf82cd13262784168893485430d54039429b8f6a409a0e2c96707d5070e0e186c513f9070e38c8a2881ef0f6c1ec8963134e2762050c9930e3226e2039c03701ee01cc1998a15132e24aa039c969036e004c0dc801b036a00840cd80c1018a176c0398dcd04de5d5450083bb0dea4c4437482af09a20f6436e80a1053501ce0098021018203142ed896900e626749848341132503de01b81b9037607141508d591aae03dc4ba83d307220eb41d481c2858f143426a40f7806e03dc1508f1f1aae35640e286230c3618b40dd83e1055e0f64129869911d60b1c1d9898d2a8a1f4c41b96fe8d3306d478d8d590c36004c0dc801b0c5a00848d5867512de0b3c3968f2c8543071407b86230c3606dc00981b9003618b40dd81b5004203040bb82a11b9a3f3c1dd82af07b2094c194867503160ee44b78f9305a60de47fe43bb82ee283a150c1c501ee004c01080c1018a176c0398975055e06ec0db83d9065205dc15083b1058f0d0c4b742a18e620f648ca876729062632039c177036e06ec0da83d307560fe49838327232a054c6e18dc9000234b421d81e700e5071607b8037036e004c0dd81b50042066c06080c502ee176c0e283d307564c1c193919502a657346e641c58026008406281b7003606ec0da82af07b2442419481c51f9e57340499529028e142c0728fd0838b004c01080c1018a176c30d81b7036a0714ae68201041e054c0ad8fe722ea522c7f286f306f21d7482541c5836e06d413786f32001066e0db81b51e363c741008f1e81ef00dc0db8013036a03dc78d8f1d033608141018f291d424c6437a86dd1e463c942708f2a833700dc07b8d571ab2066c19986230c3618b40dd896d07b2094c0e283ad12ea46ac4758f310fb61e542e28986838b066c4b683d9006e03dc6ac833313e200dc07b81c392de263430d862d0e4e1c6479640f783360ccc01b861b036e))) (q (ReplayFast.packedGroup 6 0x1a5e08989208cdb00f433646318c624a92093c1272eb11426284878887170dfc1c544c189821a5a1b0c0031c190b261d182c8862f0f1c18b411186c20442485c3a52a4923ee057962e90730f3c41c48f3879e458a475c00326810e360018ece839f0d640e7438b871a0e2a45bc34314351b5630785bf1dc25d145e786cb174a0a7c0118bb28d970f0c354c54d0f1a20d231dd41d1121183e2e185bf17d5169e6ca85ee85a30afc09c910881c71d9cb3240c38b9e5c9a04fc09f2356029428480c301c60b4451b85a707b60f644a189c5006e451c4be8a248b4f030c168809f0a12183c4f085a711b61f7c31d83dd24ba271231dc3bd2a9e250a307d48f013d169e40b85a70e1a0b440618a030566027ca4581090c1e451c4ce839d06720b62307c2c50186280c0718a37013e0ee42ee81b700422894abf8505053e1af415489c528721bdc4ba835d067241ea2d3c09f0772177401087870f7a27ea168c09f2916042428483bd0186038c168809713ee0e541f48837102e528c386848714220f6c1ec895d13a5121e19a82b32ced0b4604f8509077a46ac05289a305a213fc24344d1a31e3faa243c09f077217743b681b7002606d401084872afe09649f986bd0f0e491c37986e10dee0aa48029595204a3f4c811863b29e225b436586a8890f027c8a380372bce270ca65899885a3027c28483bd053e0f741ec892b127645cc2a642cd8fa60a8644980b0852f13fc1df920481e30e641e18d9d07d203c4ada427f8b8a096e1cc971a813f030c0718767002606e40dd802104fe0a7c06082a1052e0b346ab82a304b60ecc1c883bd07ba027c282894d121617f4512409f836a3c6c0db8f1d1e4a0b4437a809e861713fcb8d4297852e09fc14f82a313ea09fc14f8037052e0e0407180c305420cfca0c84d0852f004c010827f053e030435d85d901c6030c1508767037206ec6ab82a304b60ecc8e183910dee0ef414b83dd09a23c942438f0a84b706d4009802101823c6c01b825b06ba066a12dc97511d625a44b8896f2eb20e642e283bf0566096cafc42a18026008406081b5123a025c4fb89b301563c6c15181bf130d09fe06180e30ece06dc00981b903760084185817904fe029406082a1116e0edc1c886f30dee0f6c2d389d3012e28444c395fb06ba577a2d3c1b7036a169c4b684ff2b2909fe06180e304fe00dc30786d501b6271447989c3077e23ea48bc5c522811b5606d89d28c1f09fc00d80210c1e0b340738f0a8c1f09fc3148623003606d401086bb01ce3d8c7a98f0b04c21b54adf899086171db40da9661061607fc45b827f122e0b3425186bb01ee3d4c7b18227038e559c3074917861622dcb3080f71e1522de009802125750c2e06180e3116e029415086f30dee0c2c4ba89290786248a185d661036e06d4ac9959509fe0c2a45bc0c3055e09fe0dc81b5076e1af413f40c381c61d9c00981b9037600841d688b72e8a0a94b308a0b0556030c16682ad1aae3c2c1c8891707de066c4c3896d12fa24a251ac1b7036a3c6c78e8f0b1e523cac142820512d9282e3cb9745075a1774533957e93fb0e64ba845a7a4ba237c3e085a693d70ccc1f5497d8a0a27f24aec9f7146e25741ca89a68b4f13fc2d34923930e268c49448fb8b8a0e6433ac4ff2409134647f94c513390e0647d80ab13310d4637486f328710cee1cf951e824f049c4f0833b13b90b464c3897512d225f41cb85c12409038e01085d501c60ee49fe87950f0a54fa166c92305a104162c7953081c7038c3ca93fd1416175430d8013003600940da8021020a19d451a877f0d761bbc304860b28fe178c2c980e5084204a482b83810db21ba40b28fd106a227acb6a8923059a13447854a359416038c08286750c3618b439546758f2a17543b380130372006c01083b30d2a470c2d786ef0c1104169fe80370f2a17543b38629003600841b991c30f061e14250810507ba039437786090c160e06009801b0bea164c82b82a3012504161c0801b0042039c1ef92f529a2178c08240e38f2a4ff450585d50ece006c01083ad2e8a516415282eb116e1bbc07186090c1616bc8ca83ef06a2415c49181610ce9285e1f78f56916f05e43b388b69417004c01093fd0181121e243839907d220d48a884e50f2127f690480d7231527b606b965093d706dc0da8f911f3a3e3c7cd8f151f2e542c7ca49cb8baa490a4d7c32913c125460db81b90376371c7f68dc926dd24d61fb8fec92230e9c1f4883d10ea26bcba789a88f170cec1f3432986521e2c1988935069e254419983990c3618b439289cb14f217441f388370fa606140848911228226a24e5c61b0c5a1c94194878b066224d41a7895106660e642e583e7106e1f4c0c281091222272c8a089b893970cc4194878b126a0ccc1a7918712a30ef4a6689ea926b0ccc0e18399126a29e450783bd078653344a84935873224d44fe95e912975a643e9836726c124d61cc8a0f233e0ef41e194cd12691e2e3c5894b066126961a189ec92970f141cc894b13fa0d0c1f188370fa657a453c494b878a17440e193928f170ca41988399036e55e41b996f9299a27ac3c5894b12c51e2e0db83292af20dccb7c94cd13d60cc40da85d107320fa43c5939292970fa441a89671ee1248e05580ad1349245e4e580d7129924460dd81b5256923b628a889e8f17) (q (ReplayFast.packedGroup 6 0x10ec0038fff03ce3f6c080802d1e5e09d4a5082f08203001c3db87f3254e1d6c7da9049020252a4a50914710a500b60168378838f01f40e341cd843a48a207ac00700a637d407a821304223ffc4758fda81eb071c80d8067039a411414a87391ffe1d7c819847b2052138c7b480f524a63cba0e6c1c72036197c033843b000e014c6fa81cd20661d7c7ff88eb1fb6097c7da877d109a0c2212fc155000d0736033847b0f3d071e0db80670876001c6fa84672052071c822865d039a3f6c1088665115a1eec0798f6905264cfc1108fff0c9603ac7da804b1e5d07960ff88d8838f071c39c8ffe838f1b74033c00726a641243ad8fff000e4d4c824816300ab1d64819400784ba40ec0038fff03ca015410781c680ab001c7ff825d20760bc40f280552036001c7ff806704ba40ec7d0927f1d8e4d64227842b2a1e3f6a0f2c0552036019c23d870f2051072e370904480ab019c2348055038f4d647ed41adaf0e3ed202ac067000e3ffc12e903b00aa12b4763405580aa001c7ff825d207606b47f581e503cd06b6033846923a901560038fff00ce097481d8fa11bea197c330865d20363fac8228469039a42bc46692f9052a3f6c7da85391d8e4734908805b01fe0c0c718400784ba40ec003865f109e406a003cdf51bee072c7f58221000e3f6c02a865704e6073447581d9203601d41358f69012b19e423e400780ce072c7f5822102ca3b1c12e903b0422001c797809511b241140e381ad08d211ec38441c784ba40ec03381651d8e08447d0831d08c21f3481491f1098e511ca7d9048835b072c7f5822100ce0594763809511b2411412e903b0422001c797929f20821a4431b8fa1007606b44bc8665115647c4450944703921bec82482c52cc5025612e903b04223e84033807500fa01e47b4901b1f6a113c271830920521ee423d91f122da097a003c1cb1fd6088403382cb209249fc76381c7012a0c240778fb51ed23d2c00341c784ba40ec7d0831d08c21f3481491f1038d0b2e0e58feb00ce097481d8fa1288e1fa43e582e905960c7621d8221089e406c96692a9119a53a47da42e99f42511c3f887bb063a03ac76341cb83963f6c12e903b040a0ba418e8ec700ce0254184815d1f69025612e903b0c6e025226dc1e914350c760b2806685d3072c7ed80670596079621d825d207608140ef806700ba113c230901b20520ba4007800d009e4b7c79781c70fd21fcc0f2828101ce1d2a0e3c067038e53e482042e99c22410417482611e5e131c9b242e99c22410412e903b040a3e8401d81df044a1fa43f687f31162079437190450e9618c417484a30c2610820e5ce5f00ce097481d81cb04160b2a0e5c0550cae08ac98f8f2f26b64124033825d2076072c165c1651d8d072e31980eb012b1eec456868880cf097481d9033063a3ffc0e5825d2076025480d831d1ffe213c81980671d8e3e846f98637042221447f5805d09b6501c165485180ce025480d831d1ffe4b340b4484f8cc219747f5904500fa1ce611088d8863b09744b7903a812b40cc12e903b1252097481d8fa12066019c763809503973f6c02a935b0e710256199805f0cbe109c231802f1be618dc10880870f721edc82691f124360fdc0e494f70efa0b1420b82cb1fd6088418e835c80cf40cc12e903b1f4201244438fdb0c6e27ec4a6901b0cbe1d7c7ff904d046e29241fb884f10a21f1c8f887cf148200ec0d680ff00ce14fc93a91d3060602541ae82c50396045c12c80a702fe03047974a4984ba40ec32f8a458efa29060ac8fb49437138c7b4494d929a40ca505d1d51fd5253612e903b009211b44a649fb8092097481d843b0896406c4a6c071129a024a443c25d207640cc49482310e731d6482446dd88d225ba174c4670601097612e8f6908d63b1c46382e888fb13a4822446b84ba3da403f80ef1e5e11f439c42e98dea406c271902885c31bcc826425d85c23f6c12e8ec72eae3cbc07a82e885c30b849518fea85c30b84174c6f520510b860f4903b05c211ac80d81e92076138436e904485c307a481d825d1d8e192407a970f1e5d097ea23904884bb01ac11d931083d30ba4797804f03d23b1c035825d087611740499033046e49fc1788ffe84bb01ac02782050cc218dc34488ab115247c43f9920d203611b404982371ffe484499c82e083d30ba47978099250e41041028637019a37cc01884612a0a07a445588a9050247c43f982250392097c12e937709c2406c03b925285d30ba407a8ec685d30ba480d870f89c24114370904c895b49fc178c75b20910ba60248205261e11b482284ad282a4102170cfa102a63ed2004c1ff05d23e84004904926ba4e4417882e11ffe4dc408cc2131d8d002601e865d0c6a0fec38b870f0e32221c004811885d34da49c6904905d21d6c7ff497da5f241147ff8223041e3f6c02384cb208225bc2408485201a40a4254875b20924da499b82f105c23e849b8803d04b241848df863092df1d7c81944e5a0661a0c3af8759209a3ffc82482311fb608147f592f9208a25bc7b4897d08e61394814497d8d0625bc7b492f9208a13a480d496fa5c619fc37b848a92bb1bdc826494d846e24a63af8ffe9247490c0724921801a478a48ec3b92e2d18f61a98744895b12b431e81c72ace5d923c4c687010a162478041bd8f2a06f20e6c0030399) (ReplayFast.packedGroup 6 0x409c8e88f6709c640620d5c5d30bae06a60a68a2511fe02b479641198c3618b404f87270386046407585d30bae19a40a68329135e23fc5158a25022602b478c4119813e070c9ea857902322784501812786724f6a08cc09f02320ca207aca2b134a0e6c07a4119a7aa178c0bc861b0c5a027c39386290c4606dc0098025036a00842eb80eb0b26163c00084230a3e16ec07986090de604640c983730352069cab8867702b60a8c3df812712ee070c84c90b108a6429208cc1b7036a055c0b18161034e5b843df83bd024e25d44c08d810a8904062eb80130042064c44d913c81eb28aca158a6c81e7004c00d802500421434a4d40eb8bc650042b84095907a021e43a80b080cf3564511819a80bf0304269405b9af635f48ca40598b925baa02ac3b102461a64a2f403f837e3f6201cd2a9064900ce2ec8786801316349384007800e4034170903b001210ec220845308b6406c8148ec7006647540d584d080670b8481d8007201a002422d8ec708a640a4220901b006606ac7ed403380663ffc004843b000e4034170903b0882406c02a845b1d8e115c81991d51fd605847d092110fd21fcc99c81ac80670b8481d8007201a002422d8ec708ae06ba004c007201a0b8481d803f1d8e016481480090f722114bcc81c680130b84003803f0072016424a848f20523b1c0798f6900ee002402e8feb0cfe016a004c007007e3b1c80680330012021a02cc03f1d8e001c806803300b2406c02f8009010e0b8481d80592036197c003900d0012019a02cc03905c240ec237903300b2213c4944059807211bc8198007201a00fc763803300120b8481d80590ff21eec3af8fff039a021a02cc009007e3b1c02c8f6900ee025407a80eb1e5d03d601f8ec705c240ec96492531b463faa04ac007201a0024170806720750166170903b0012001c806805900cf1eec07a4059807e3b1c00482e12076001c80680591119018e5d081a680b7016c8e8855d1f6900fe0048007201a0b8481d8635020241044ae90290952018c344890520ee22ac01e803f1e5e21147d08fdb04ea104ca5090490a4a0584819406385c240ec330865d00ce3faa004c0092082018c04a8ec680c704647f581ff05c240ec6fa8df7042608447ff80631fb5025600490410072025482282e12076001c2728477090a1c2208cc2e1023240ea04ac2e1207602547f581198416081476384cb1fb502560ff82e1207637d46fb811900c64be47ed82111d8d002601c800705c240ec0048feb041608247638fff02ca1392004c039000e0b8481d80091fb6084476384e525f211dc24288ba801300e408c81ff000e4034170903b0c6a37d404a88d9208a1a44475804d1e5e11c425888471092212c45887c9254a1a9c12c800882330b8481d8fff12fa046204ac1ff05c240ec6fa8df7002e003403a806f00fa3da4763901b04263ffc13981cb04d602520e5c27303aa076416e86130c2a47940fb82570631018e328827728ba075c007800d05ca0b740fd91e50c3a095c18c81f48073257401c405585c2015481d40398072413202ac661141500e601c8ec7000e4034170903b0066018c4228e1b205212ac79790612082072c251929501e63da402a928d1fb501568f88007201a0b8481d863503921c74824877900a9072e170903b03fe084413e8fda80c700e476382e1207637d46fb87f500c607fc109820b04223ffc7f58fdb23aa406c0f4904503ca072c00b800d280609cc34d831883d337d42748f69052601d48ed88ea839b017402d8feb259a3ed2031c0632099072e170903b05020a549408fea80c722ac003900d05c240ec31a86890cba072a02ac84523e24d24a7884a304b24a1201cc007201a0b8481d80551fd64be482280632b1e3cbc01c86db038f4104080c6ed2099018e170903b02023f6c1078fff00c606be0b2903280c70b8481d81011fb6083c7ff815f1f42018c80d865f000e4034420884324362912080c055043e3faa031ca0b00ab018c7ed82e1207604041048fff046241240b280548203018c7ed810109964102080c0631fb6040480d822d2aa90406003900d05c240ec33086350d1222ac42284711e5e22a43f9937b241a5892031c2e120761984003900d040a0404170903b040a001c806803f23e2089431a81c9108a190c70d8661035e01fc1fd80632082418435084b10dfe145c15a87c50e01018e170903b040a1984003900d0c6a1b6437790452052542c0318f2f25423da2080c8ab24bd03d6456925e80cf4be4822402d8c9608343f54007800e097481d400781ea406c0168ec700ce11fc8148a1b000e3f6c07a901b005a3b1c033847f205207a47f592f90bed001e033802d1d8e001c080904901224da2080c067005a3b1c240805481eb00b476388c708da019c81d402d805a11ac81d402d800e019c01694a9209203d423d805481eb0734814402d805a3fac0e3901b020203d481441cd805a3fac0e3901b01eb138c7b4807501e90406033843b098e1314797904102023f6c10894ea8203019c23d841b005a3fac03f800701ea073403c816e805b019c12f841b005a001c10e81011fb5087610e87bb115a082c33080670876199212fc067000e52a48248759206611a423d9363203640a426d8fda843b01741058067087608741878fda843b00b40038657020308ac914402d80ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfb60ba840107fa0ffc52e85cd071f03649c4882e87070e0c3cd8a2c870705d4194438182ea0ca453743798b26182c2c983fb07fa436c23390f886e30fec20087170b924894a9343618b7a171c8eb8a6886130c24130433182ea097e20083fd07fe20a412f43298b920b92192c40107fa0c7639983090a910c461fd82eb0e1a0b3c08493ad061f5d144864309a36a2374a0d43058e2e172429642f187720ba63ca878485cb0fec20083ff0e2e0b869d8888284bf21ec12f42dd875248d2167c5330b2e14da032c3c504860e5c03242cba16a3c24103908a852f0ae4528428584661664388427d846246ec19d4277878e512a139c5cd1a8509ae1ff8401105109862cb825f8e6615220a4c5e30292069a12ec5c32739095e3b682c50e321ca47fe4241878a0e6cba385c307ce1d5c3ae93bd284508ce1e784ff126508c62e08d42845f0ee4b7a422d872e5c6a112c0971955012e1da81948027004c025421d8026226200ac013002907ee00989608293004c0a441e9802619aa0f3c0130c5d038600980e083cb004c1f641d980260e0a0ebc0130621073600985b68397004c44741c7802608ca0e1c013045d00a6009802883774a643c141b9837e4b4a0dbc59f034d06d62ec964c8353143c305419b8b8205361ca971a8203170c2c584fb1b1503de1e7916481eb175ca3f40f381ae3c2a075c737000d03963749438813f52b46d3911508b63bfa033d5cf210641741018ee480bf40f41028fec80b708048454055a16a420c102905c806f10e48389055041641d2010c3c100371c649c94013813e186c0db862d003601541fb86f307ea0fc437086f7002605dc8ca8001087655e439681c31c723a1c73783611c463a4c0f384e11a9a397423b8e3a8027006c15580130042030402a83f107ea0fdc1568951006e05e48ca82411b9a356410089f4806f006c15580370026008406080550dee1b8437983f7055a0a9431486230c3618b4b4680e5146a5b5419f838080ab006c15582a50c52188c30d81b7002618b4010805f2d1a039401b805b0182015403383812aea5442033cd5700ce0fbc0cd4055806e06dc495892f11ca015449d405b8036017c316861b0c520a94311968d01ca0eac07b81b7036a3d547a9805b0402285a072c2ab055a0a944b694cb12d1017e00d82ab055a188c316803700be25c43a180878e6a001a02fc01b055600dc1eb8179054a06dc009802100be030403383812a2207846e4919507e6559202fc3d702f206dc1d595a3232a16b41208dc9034e080c0ac8d2c80ab02ac0f08f1c804b170c9ef93d68037006c01280eb00aa03cc4ba405581d6006c072802505460aa44e2899d006e280c02f808700aa2782043c3c7074a090c6fc85c30566021c1b8405f933a004c010805f11fd006e072802501d6027c00d80f5065103ce35680f281eb37f46fd839b0b860ed48ca83bd0ce9006e01280e50736170c075809f006e006c15780f5052e06d47ee8971133206fc02a89dc81eb00dc00980210662030479880f1070202ac49583bf1a4e244200dc09f06520a8c01b80eb036a00940728fdd036e3fb46fe8df91bf60e6c2e180f502020534199801b137e27741e0824323da0c1490f401b802606e400d81bb036a00841d8869505f20ef4b5c414d83fe0fac800883d046e08e443a8ec9207a00c43308637039247c445584050cc904064c883c127261c5c4d440f5854600dc07581b5004a03947ee85c301ea0cd416796d1138503d646183ea804b03ac0128a3701ea26cc04b803713ee28441df8335056654dc41b8101130e0a8c4e98df92cd504060da967e81eb009451b80e505520a7c4e983c1012e27dc4c383411b0229ca075c025013e1e72072c09f004a2a2407280eb01e713fc81540eb813e1ab44c682a9006e03ca072ca89147a1bdc37686e10de606dc0da83c509fe3f8c8118fd3204a56544c682a3055227644dc828504c21f0c2a64025813e03ac51e83290bae009437b947f01c903ce311862d0e86259c00340e58c4618b40a6402581d6027c51e83290bae006c01080250c12178c4b180e52a65009604f80eb147a03d419485d702ee18a4311861b004a18b4286855f0a1e03cc2fa810114a605843688eaf0b76163c28f40f58652175c31486230c3618b407a8963078606a430584f30a1a1bd42af850f14a61b4406c87f72a5d06a6311862d0dee18142f0814d95061d0408cc733000d03d62eb92430dee3442075c09f0c46186c009801b0c5a06ec0da802101ea524419488ff0232053407585930b1e1c942118a1f086e359c1d780c1133a02ac79b8f43087a3cf2075c0f5013e5244194811911fe0e9c8b888c911a6455489f81a90ba603ac14589428353027c19488ff2a3e28920a6c0f5013e5244194811911fe06e40da84f30a1a1bbc512814d093202b49c7838f1339046638b8a2a81eb027c0d483290bae06bc08c81c70bae03d40d7c5e128fe163c0d741c7aa4e235441f839b035a27cc4ab83431ac906b6a938619119106a608c89e112860e8438c81a90b1e28ac51885c903574ef4a0d41a98c3618b404f87270232278438c81ab0742250c0d481ad0202289408485cd14561dcc4678871230228c42f0947f035f1bdc30341ad8c46006c31680210a1a51fc491874114621ccc06c8f88835306ac311801b004206a4286947f1246) (ReplayFast.packedGroup 6 0x14921f6c5330a2e0f1423783ec85c314cc28b83c508de0b8428685d30a9d0fd620083fd07e911ee2e9858f08f514ce2f0858f0a060b8628b82e1078a11bc53085e10b1e1394534853314b915c627189188abb21a4167454fa4860fb2299c58906e10fb61f689588a2f0b9428b85790b1e138c525451785ca0b8452185030bc2292c271857f148d140e2e9847b8a1a1812027c04f24f90fb627e83ec88e3178c272446f8b0612c21f6c3c308dd0eee2b7867b06010b861dd82e505c2178c1f6847109ca14ca238c2e107da11c428185d708f6244a281c3bb0bc6139453d82e507fe1814279854f2b3e1c4448989ab139e00561da91450166064c05c801489cb17542ae447187da11c43ca82e107da178c8b782e50a9e0dc44928a1929221cd49f789fe88e30eec25182e507f60ff486d90f9083e1074006933088cb0fec20093d70e3e48921f6c2e107da162417285e322de281c1e283bb07fe15fc19e8a4b137a533448383dd25e62724279871087db0b841728a4707fe140c38889cf0b060f74a668a6e85c30b84232895305ca291c1dd84a30b0629bc2f0847b0a06244c2eb86070f2a0fb453d446588e20ffc200846502ea171c416883505ca162409a949113cd1196172846488e311c40b985c708020ffc41687d12ba511c62e3840107fe239c0ba8829083511962c4894885c30f14170895305ca11c452342e18b8e0b9420083ff06e2119452a84e5129205d4170882d1402241a232c3710b8e0eec23285d72922145c17089ff0e52157e38e90308a2f145c4b285e10abb1e54303446588ca11ec47344658b8e0fec20083fd07fe05d4416882910aa21b446d852d2a7a1d34281846485c305d41fd840107fe1e549bf870d05c1153e23d85328a8b09ac9b3447b8a0611ea299ca5506e2291a1ddc3bb0a4903ae18180ea8a4b15e42c785170bc645bc3a2800709c61cd4506451789c62562274c41d2db2194c3bf44e585ca29549fe89a0877705d41e2857907f610041ff84e90bae1394416883510da0eec297810903260e4c1f444e989d2173c2e3891289d305d420083ff105a09ac41a886d11b654f42bc83fb0802138c2c783bb123214b43a888e889cb128c17283fb0b8e173453d879528725b64807447189ea11be06c8470877715e42c784e314dd0d86490841e85cb143c1b083bb0b260b94237896525e62492172c59307760d84172846f12c90b962c989cb05ca164c1dd84e50d7229a2272d5d30fa620dc20c93d51431138e1e284b089c31c7444f40eb8e8a03aa258c40107fa13821ddc2e508020ff41dd85790b1a0f142588a6f09c31ccc26dc88127f112c6172857906e10eee172839b06c20eec25884db25e6244ca9394cd27aa23541ee88fd107e23d419e88ca89b703d447344b185ca0d8426d92f312b212c44a944db9232244c258c57f06e10eee1dd84b089a70cf48c344b185ca05cc255c3c5073610041ff882d105220d446488db07ce1dcc3a8942287770d842e885cd0b92297448983bb12a5121615e93a711f90fd6135887b0a950b962878361090a0b941fa896503f63bdc492812b02e629ec2e584ab06c225942f1840107fa0ffc2e9838f001215e4542887d0a9d12ae242850f05ca0fd41b0896503f624942698a6887eb12ac0b983a707ea12c2262c5d107f610049df8717244912c625885e31dee04ac2e8817f02e6131452e84d3815a13463cd82ab2b5113161fe85d3071e00242bc8a6f0a9e09ac43d44b18ba205cc1b0840107fe254ca0993be89570d8425585c912a607ec48944ab88020ffc262882d1056232447084ab06be0e9425881fb09970aac47744c586d60d9425588c922a2472c25881fb215a0334a96846b0ba62432258c36111ce175c00493f912b112ae1b084ab2786254a255c1fb2786244a172c4850a1e0d8420083fd147e2514172890125e615e42c68a33145a1ccc19485c90e2e15241b291b70ee50b9628783fb08020ffc0b985d1105a215c1728a2709f212aa172c5d102e60d844a285e30ba618142bc82e5145912b62f185d70c1112ae05684b4890b12141b089450bc6498a242c36102ba4ff4ba2892d129e587c152893088fb21e4436415d8f320eb42ea83d71dee178c1fc815d0c0d11ee1fd83ff2ba6173c2ef447187fa0ffc8b4819e880b10041fe87330aa10d861b08795080911be3ca860a88d70ff41ff84f909d910e620083fd0e7615420cec17508020ffc0ce442b8a1e002220dc7df05150e0e1cd8d6486f345543f2883511c235943ab942286c30d841bc859302ea0e0c287860b0f3628b420083ff0b9215fc4168a33119200249df85d71201104e1fd840107fe172438b9378880b164c30583fb07fa4074233900e87eb10041ff85c9105a54721c7c5d323ad0e0e1b083790a1e0e0c2de85c900125bfc41a9151283629ba1c1c17508020ffc41688291192236c2ac874f2a790d861b083d10bc22a14b1f941a833b4bdc0ce43618b2605d420083fd07fe29ec1b0838309e60e3a1c1c5930c0a182c2e985d70f3629a44928a3f07860e64b13437986f2164c1fa8a3f07f60ff4809900708ce0e0a1fac37914f60c9454285e10786164c1b0817507f610041fe83ff2026401c2ce888308da1f9c438819d281214ba1bcd61706f10fce20083ff105e1ebc1f8c3fd07fe036427643838f36182a1bcc38306f1)) (q (ReplayFast.packedGroup 6 0xfec20083fd07fe451c984819108fa0b3c4f1846f126d11f62e1840107fe2794232906d113a26541b5899a85cb259453d93090b7e451c4ff89bb073a0b9450c847d2dbe28fa23ec1910b7e176c1fd840107fa0ffc237d3072362042405a852f03d213fc43693052396033427642e58b7e0ff41ff94d3019a13fc172443987ea101453d81750b7e10041ff906c880b05d41ff84010b8641b21fac0dd1516037498483f393f20b3c53a432587ba03840d142cf8b921192130c5db22ea522c0848261098a12c419285bf07960f3c1f9426181ba0fec1fe8a7513f21c742a2826108fa0b3a1f9ca0912a6079c4e743718a7215c21b2c40107fe17bc1b8889106ca20b21f8c5c3070328a48d4437188020ffc2d3836b20d90cc60db8952863b17bc6cc84b48623138c51c430f8772177436b899700a652a4212864f123906de1eb81b7260d0bae96785ea85cb17b443184ec84bf097cbae42e181ba0dc451c425f912621bc18240dd85c210141fd8401070203740b985cb0a4a21b412f82e50afa0fd4237852f0a5a04ac39d810902261c3477b893d1aa224da172c26b10f60b8417289491dee04ac21c93d5140d097e1c0840501ba172c0b9826b0fbe14943e8831d05c20b9412f95472bd2281ca2489e684bf03741c084050b9605cc2be825e81bb0e0420282e501ba0bac483857d06620b9448382e107fe239c26190ad10fe03343d795ec85d70bac2e980dd07020c74170840505ca07ec18789490afa165a187c0dd07e50bae06e8381063a0c3c170840505ca0bac18883f1148624342be85d703f6165a1f8c0dd07020b8420282e507f61004259817507e2215c42d887910e2130c2eb81fb260e2524084857d0a5d130e170840505ca10041fe890711ce15f44f88ef687e30c3c17083fb07fe0fc2259c0dd061e0b841fd83ff0a4a215c1f8c4b3096a1a94052938509950c4617083fb07fe29a4492938503f602944b284b502ea149442b42eb87020c3c170840505ca0fec20083ff28b21a7cb6c82eb0afa290c6e7934e85d70b84175870d28b21a7c20283fb08020ff41ff852d10da21cc43c852510ba152c0ba84b302563bdc4a740dd87020fc420285c90b8e0b841fe83ff0986243453481fb054a0c444a789cd10da037436791cb09e1130e17084050b9216f418783ff2e8a1434492952d228e0a944b289bb13b60f4406c86cf0486516a1f8c4050b92171c18e82e50af215f43058a55120e52245214381863a0c3c170840509860fec1c089190bae07ec98389590212136c2e385c914c22a14a4482eb0c160fc4386857910ca21bc16744db89860b840fd895907e705d418783f287030c3c170840509860ff41ff81730b9609ac43284eb0d9e0a944e8431d85c2101426182e50f320c741c084db14950e0618e82e10f3210141728381120e24942be85c909890e0620285cb0a890c7617081fb0a2e0c7420284c305ca292c4ac85890701145e202831d0b92151218ec2e10f32130c172853315090c3e170840509860b9418e85cb0b920c3c3cc8925150a07ec299430f880a0c742e482e5061e13f452a430f863a10142e585c705c20c3c17082eb0e1a0eb4279831d0b7a182c2bc84050b8e130c1fd83fd260e0424167886d10f21e141308a60863b0c741708799080a130c172859d14962a142c485170702153a2cec4050a8b15fc262c25f06d612c218ec4f309860b943058579063a292c26286090bc60cc44a444c585ca182c2bc84050baa175c52a84c5120d0c76279831d0c12178c30585790a8a165c2ce817304bd167619888e68b2f0b8420283fb08020ff498383ab02123ee4297886d10f214942a481750e7624f22a2c2e1080a130c20083ff12b213d40ba8a6111065d14438830515090c7620284c30baa175c18e84db9232145c542431d8ba613cc30585790bae097c0b984f512190b8620284c305c20b9420083fd144228cc2be831d128a4f5450283cb0e76136a237c40107fa1512202c4c314de10141728a4708de254a299ca5512ca11be1e8846e880b14cc2cb84c3215a3bdc0fd80cd02562464202887f0f5e130c48c82e5120e0ffcaf6459785c228b218ec4c305c228cc20083fd05ca28842c1831c8a9f24640fd89588a670b84516859d0a9e14cc0b983fd0b6e160c12f85970612253a2cbc2e50a9e16742cb97450b5916de172854f0b3a165c2998a432e8a29522cbc17308020ffc2e8825f1052160c46d85968b5b153c0b982e507fa29544b285830612097a2cec54f0e660f5c2b480068a9f130c5374533898605cc2e78a6f0a9e0b9420083ff04be14cc41485830256236c77b8597a83625222a7c4c305c20b945108a330b06097a299c40107fe21f4202452982e6149620083ff1059130e2c784c2860b0fec20083048987130c1708525128a17841ff84e5147e14a430284f30e22349c4e3452985c20b9451085d71202145c51645258986178417085250a06289a292c4c305c217842728a3f02ea0b94510840107fe1734416885709ea173417083fb07fe12cc25a86a5014a267c8a280ad1201130e26184a307f60b94292879b206a403c0fe841f207a01242318ec88a4b149417283ff054a1c444e4452589f2130e3cd85e105ca0fec81a900f0c0e182c261841d1fc229743298fa30a52412a28bc58909890fb62ea87990c0d0b8617083ed0332) (q (ReplayFast.packedGroup 6 0x1e3c46d881703b60b6439e82b31425076e06e818b14ea27e438e80130b12293c48f83b90bba15e41fd83fd03b6124486182ed0e550b3e1fd840105ca14d212fc18b01ba09ac545891f002629d42bf8a7f291605042f281210236097a135c0dd0eda1e74130c18b01ba247c009857908020ffc53a857f14fe550c4af8175082626c408488db260e4e9ca9e85a10b3e4ffc509425f834a03741fe83ff019a0384167418b83160c7427f818b0026160448c85f11122472c13080cd22a2062c20083ff24ba20b447a81752c12239a0cec3951e09062e009825f0026062c198819d0b7e0dac2f4826b07f60ff4a4591ab023602ec2179003098e4042135c58b148d0676009818b0662067417083fb07fa522c8d594e3023609aca688099005201dc801426b85d605d4135841a833b004c0c58331077217742bc83fb07fa46aca478365033a0bac6c1851b03b6400a0cec17507a20674135812b11b615542b94365a916046ca7191ab07f610bc01480bb01320c3ca6882eb01b23d62198ca7b0b7e16142bd8a55150a0cc4279840107fe1c444ed850b14d20dc4414817506c90dc6432846b019a0364a688964866313fc6ed826b10ca0cc413086cf01b2276c1b2cd2712c90ca6263830e85c30ee417094b90872265a182c14506090c460458305a35602ee05a80bb00510bb6323864512390bae2c3895284bf1604175418b8026062c2c0825e85d7161c537425f8b8610041ff825f14660bb4175882d11220322175d1b307f6373c26382ea85db097c51985c307f610041fe83ff14c214141398891112620b442c8dd51b9e376c25a8467014a3f84bb3425f87f60ff412f8dd51b9e29bc2c28a4b08ce0bae27f8dda84bf170c255418b8026161c0c5418f813205a4adc80430051062e2e1876d01ba10041ff818b145a1e741208df9292d062e20083ff2a86254c0ba83d1033a20b4414812b1192236c8d4878f274e27bc398834b1411004e0c7818b0026097c2e1876d01ba10041ff840505d6550c19442eb8b8617bc449886f0609097e12f8a6e85c3014c9a994151239004e0c7831103160bb417580130b7e0b841b2810929162594aa18a3e80270c440c7818b05da0bac53d8a2d06e2004c4a943718912062a176c18b07c20c4406e840107fe0bb4a458a7b0b7e0ca6836879d1bf10bb6084812305c227bc1ca83c507d220f443a890885c30fec20082e085d70fec2008a852916042453782e18b7e0baa0c5c311031e062a167c2cf13a906363d788df24b9062e06e8a7f031a17740c580dd05c245d44fc42e181ba0d0c1a282ed1471063606e8a8b01ba29fc170954312be05d40c642ed855a26220c5c0dd0316257c1948a3914ea0dc454583d1012e522c4fc810905d90dc60ba840107fe0e0c4d88836865303740c5895f02ea05dc1fd83ab031a2a2c2ee948b23560ca48038ff5099e0fdca1c43298ece0fec1fe81631fe23fbc2a98557099a1b5a0c6c0dd065229d20c5c0dd0316550c51c418b831646ac0c642ed87f60dc20c6c3c507ea042406e818c83170f141fa810901ba062c0c6ca8b07360f9c41b886f14ea0fec20085c90a5d062e06e83f529b2284c2f283fb07fa062c7fa9013200e1d9c06e94d9142606342f281770e6a001c94e82ed0ad612fc48e81a50d7a08ba0c5c767031606340bb80dd08ca1b5c26784cd123a146c32980970e5511961fd83fd2006156c0434439899e24721fac0dd14ea522c54585c908ca0fce04b89f886e30e5438e855d07cd004e2f2868107ae46aca458013034d0c16182895286cb10041ff817520d90cc61fe83ff09d5047e28e814b023e4c0a188c0dd123e0c4418ec5bf12250c4606e891f031e10041ff906d0bde22448a891cb123205d447380dd123e13fc13080cd09090b3e367925d10ce13c2130c3fd07fe13b20c7c4c5031e037448f85c3124a170448682612e8a2402130c371031f09840c782cf06d6037453283110bba0fec1ff930723620c74052887310ba12e434f83f4863b03741fd8401021214bc53a42cf84c2063c167948b07f61004084836b14ba0bae297886f24390b3e130818f07f60ffc28285c1063a46aa0c7c18f059e0bac198846907f60ffc1b28a270a0a17ac9038893133e21641da947909690d9620083fd13ca0d94448889310f2456c2a4875114290cc6175818f05c303741708a7485d70b3c0c7846901ba0fec1ff9767014a0bac532833109f212d2198c0dd087229d2175c2cf2ece063c234833108d20fcc27f840107fe11f4175894e88fb4c1c2cf83fd07fe06dc1eb915d02560334a6743f388fa5d9a198c0a507f610041fe83ff14ba141425a885710f220b42a5817502560cc2167c18f024603741f9812108d20fec20083fd07fe41b46f08dcf059e3752175c1751b35063e06e83fb080229a454585050b82063c0848a7b05d614ba0c7c0dd1516170428283fb07fe12c42f6889310b212d405789bb076a063a258c0dd1516170423ec50507f60ffc18ec0a5063911be44985ec88d303742e185cd14c90dae06e836b14ea171c532443990b621c418243f58f2e50e21b5c5bf0b822972172c1750a490b3e234841e84c309841fa843905ca176c16789532612451c0c889ef13560e841b58a2d260e46c408d80b503d20c94a6589ce86d7170c20083ff20da0dac90142cf87ea10e417285c30bb6) (ReplayFast.packedGroup 6 0x69c1e280df03d20644259441388260f142be94910a7611ac9c9441387364f541e284130967503c5784413a7aa524429d8552866300fc255833115fa12cc5bd828b0fbe1f4caa2841289674f5466393a711b6456c9df8cf6866300fc2559491066232845bd83a105161f7c8ad84b28663178c1ee915d034e15c4198459781b256d4b7f457dac2e2a7a2b8c0150322309cacf8cf0895700fc25596ff106a45548a8857104e655ac92e8b508ae34f543a2800724ba155a2aec18d161d154e235941100360cf464a454b86e6571a29dc5c90b9a3432255cc6d007e12ac9ea8087810e331a26dc345037111ae38c8717196d00fe235803f012e5bfc65e883722b64f5c68c44b1864a16a408d92fe89130d0c572446b848200fa234c3b52d251196b62955e87f71224636403f807e0a9401f8cfd07f6309c2588cf10b8602c4a62889315fa456c984846a87f70a7c01f43f59af202c21adc0b105631f74aa5425d8b8617c48dc9436807f00fc23483fb04ba32241fd8b9701ae0f340ba8097197a0ac41ad835317da337c15983f5188a090cb35881104ed0fd68a3948116310ac604b8cbd07420fec5cb8c8907ea311423283d305610fd604b8cbd228e465c58c425d87ea0d4c1ab863d000e09742ab44b981d209cc7b543f585560fd45fe83a505b2320a1fac5c307ea13fc25c43f58b86136c1d585db03224c1c984872904ba3ee415686f303aa228c2bc81610bde49a4449915b07e9136ea658ac484bb170c26d91a904ba2324ad78b6e89b72d847bc8c9487f70fec64494cb055631121fdc2ab07f614ec1a9863d09b514ee1fd82ab07ae0ab429d964920020dd47548745000e10243a88d308a7705fc37686f70a7645bca6982b72b3114ee3a284db800e1024698874f298d102639a8c1a87f70aac2e183fb0872136c56b43fb86a60d5c1ad833308122b145588ae507f62bc41d281bf0e32233c159946488130d5c1ad83ab0bb646ccb4b863d260e001c08d815502c6057c05d930500ea01dc1fb89351f6e40d47648409203a113433344db8bb64c248d995a303224c1c05a82ad0de6046c0f480bb260a01ac03a816f245e15e45df87a917cd12e62f894c3112256bc5a0446988d233f2139c0d901b62d4206ec2131db900fe25c84db007e545c06e8c891a262c642a58b9681bb09cc63e8b0f1716482406b83cd27a21f7ca5a915b01b900fe26d83ab0a76025c65e965d0e520ab41558bed2d2e00fc622453b855614ec2a985c30a0a17c4448889322aa456c904943717f9155e39a8c6089b7136c2ab80971a262c64af58cbc8aaf0aac06384eb0aae13fc79245578dee3cc226dc3ab09b61194a69916f0556167cabe44db8556136c2a9cc391a1a153e1d282d889b7170c28285f11122224c8a8915b286e136a2a5d6112b9509ce1398891112645543e995cb15ae482454f44eb89d602bc0568ac489d730e40558b0e897333c467e850518da13ac25c8afc89d714142e196cf0be6224c44b915b0f8246a465084eb28bd12e605680db097115163d992088a772d445c59477168114d65cc8401878a58542a68400896b13e406c84b48a674f0c589452f85162d02296c76923f114a6aa78a9e802b175c00a451d8d5622c428e401380261e8a292c0130e25042e009810a8017004c005451d8026221228bc0130c2113c600987a089d7029475144e387860f045a844dba4ba2ff2265cea316a1131e155959f158913161458b7a892f125c26b44c38486242a25fc29f18d912e689d94e6896b462cab544b3a78633da258d59f082512ae0118b7a8913451c0c68cf084830904064448581c2567223ec43918d911ae8d48ca088d3170c1198c6c86170e6c185446785660c4a232c08719bd06360c69668887313fc142441b810e3382209c29f184d101627f877488030a7c62340f181e217f21ffc23316a10ff61fb8fce87f746a457243f5a3522efa158c3d102ea482406b824327a21cc415843f38e6a2dba1c1c29306590dc615c95ac86d70cf485d43658e6a0784847434da8d607d403c9304866304dc070414987b6052404c91a2863b17746c642eb8ba61434a9642e5a916046c8d594e3064a02d40f442d98a764f0a167c4f70d9e5c52120d20104810a8644e883f026909ae15c834d273509861cd9634810f1d14043425f86fe4e2a0edc653083903763a791708027037400985c508020ffca7082a081bb037453a80dd0026172c0ed87d12bd20fca0edc5290025062e1e096288027076c06e818b123e09849bf94390c9a097c4af80130af229d42bf8a7f291e536439596210e0a49ba130c0dd0316097c4af8013151629d438b857f0b9229fca66826129b20ef451c8a13067a504212fc18b01ba004c1e8825f1516098451c839b06f2553a12fc0dd0316004c12f8a4f0b1229d212fc1db01ba062c48f937f0e1a50e41dc85dd00260fec1fe825f147245d453a91ab29163ee42bf84cf0212046c509962114fe0b3c39a836b218a10bc05d425f81ba062c1f9818b01ba076c48f8135106a0b94546836a83b703740c5825f12be09ac545891f002629d42bf8a7f2916523c0ed8109023627e4182871d06d60b3a0edc18b01ba004c53a8589149e15fc53f825f12be0f441358a8b123e15e48d5948b291e042408d89f90e3a0b3c1b5914701760c444da842f02de0e742b983330e62)))) (q (q (ReplayFast.packedGroup 6 0x2dd42c8821d085e407c3788490823f40ac2c8851081db534419894d9228e063c076811f0972132cb5482ce89970cc4234948b2356046c05982a900520d74265946b00d609d46aa42cf98ae0b3c65a411fa28e523cb54811e81db53648a382c501da04d441a883d22a221d49d3975f0462335a076c331055203b20c7c33129b2451c2f3876d0b861e740c7811f0e5212e482582610e2e324a08fd4cd077a53440a085e508d2047a0c7c76d058a1c642d5411f823e45d4091945f0b4202cc0c780290af201dca81952a89c7170c5bc8b7727ae46e46a144cb88722eaa189c33f0625049e38e812689831644014821d293112e664e818d189503b626594d129b251ac06694cd077a451c2f285e701da1e748d586f304ea494c9f4806b0b221efc5d684c1179903b68a384b901d9132ea66837d08d253440a083b529b2179426540ed8e5203b46618cc5191e332c282898e81db138c9d38c9d01da327a271d25b2171132e1ae811f291e45d4091945f0b4202cc01480770aee4db413a82fe89835aac49c44b982f217748d5943926fe130436093ca8913162c27d85ea85131b3c144925c84ef0c4c1b6827687fb0aac04343fb807e1e5c04341bd837a00fc04382a50f2e12e21fcc345037e0ff2139d38b112106f601f85dd010e4c1c1eb83ad2e8a1e5c6c6822f03370fe40aa9304810f00fc0cd93fd0f2a021c546878507260ecc1fd82730b2606f405284cb078a122427183c50a121222271c52f181a30fc3ef87d32741132e6138afd16f633dc949828a84e7066c01f808707f64ff43ca8a8d0f0a0ecc1c984cb014a138c1e2848904e61426354852884e709cc284452996c211f45c84509968257cc61844e3984e2bf45bd8ce919ee036427e88a6899700fc0cd80870baa1e5435d850d2615122656284892c1e14a21fdc03f033617543ca80870a1a178c3044087833600fc9fe808709d6031c1f9c7951e61021e01f819b0f2a4ff42ea876702ee0ee4a1c937f0d3e1adc358870d010e138ca48948b235655fca6b872b0212029404d81c70376001c28483f3294e132a1f9c3fb07b20fca284cc39096a2d02271c79527fa3444a45822f02ae4bd2265ccb1015e12d2043c03f03364ff46788c27015e021c25a8b7a898b5224305447d8686252ca9a43ff8b121c743b240878a120f6c04342e587ba14220cdc19b19fa00fc04b8cbd07fe0b9449f8b9685cb025c65e847d19120a7c62282e516320d0c3ed85cb1a310b9623e82e5191111f604b8cbd072a49321ffc19b19fa00fc68983ff1632574c3e98837012e04d465e43ff89f213145cb83c307fe036423e8c44898b063464495e703ce337a23ec0af13bd0ffe04b8cbd072a269c14f8c8887f72e2c5a880af09961ec4a1d419b83360ffc1fd83c508fa153441b883d0fa621d4a6a975f162511f627f853a83370ffc1fd819b078a11f42a68835107a455443a975f2a9e2e4223ec3c5168209cc262419b833611f4172803e88fb0ffc23e83fa898b4f44b288757297d12fe2c38c3e88fb11f42df8439190511f627f8439045a2ff21ffc19b07f60a7c8a3847d0b8a12fc07883fe897f451c27f84c489570e642a1447d88722b5a0cdc3fb078a12ac0cd8533097e141423e44bf98724504587447d845a14ea0cdc03f09fe523c0cd847d045912ae1fd84bf09fe0a7c29984ab098b17c4b8d8891113a0e642af9151107e508c1f587312dce0ccc4db44bf807e0a7c27f948f08fa17c4b8d889106c60e544078f7318a512ae2718505161e2e2c2558c7c88fb16fc2e08d0c833730e40cd8c0c87f70fec57e857d0ab90fee01f83fb08fa2dec1e896cf297d11f6172847c87f733c4118889122aa1314678803f07f608c444891510bba0ee4abe94d3274e331a1fdc231112245541fd8b7b241212fa1fdc33107f515f614f847c8ae302e4014456989fe09fa2afc399072a2b922aed4c5184d138e27185330aba3674b148b8a8abb2b5c54f80d72d69002e09987cf0015154e1e289168a7709fc562453587865852299c5c50b822c3a259c735198d106e15983392d3110068dc80b086630f7412583b508d2018c19280e103d2578c8ae4063826e046c031403f807e0cc46238533007e0cc46238cff08362e64a3784011915106e01f841b096600fc1988c470a67532c1528c8a81db141407644b3807e347c1988c4719fe13fc11685bf1a350cc61558331007e33fc2598c8b083614d2259c41b173248243f187c1096645148a380a51d46345220dd3d508350cc61558330898f0e7c0c34331853e0cc2259cb1b09570e644d34331807e33fc01f83311a2a451c58d83991a3e171464583c10ce90cc601f8c8b0662347a235c5870abd0cc62828284807f0cc4152803e81ef01240b8403f807e0cc407b879b05d612e2204c593071d03de07b803f06621e6c155817f018e13ac798427381b22d0207bc331054a00fc198840905d609cc56b8a9f01ae497436788db01ee456c1b18532881300fc198840908d6157456b446b807e0cc4139d4910e52524423580e904e6104e3cd8f8a881307ec2638b0e866300fc25583310736104c2e88409078a45041f4883522aa0a7c29744098ba20f749ea8569078a001c8a0829f0811104e198803f0956104c25983c50a76165c54f453b878a52442cb8b61068636045c844b38736178c1ee93d522ba) (ReplayFast.packedGroup 6 0xf0c4eb44d78af625aa1dbc3b70d7a1e1a25cc5c50732169a24fcccb286e304a232c3971e0909561e786cf1a6e1e420eec49f04a901360ee8051009a265a1ddc2e32241006e155801a849b09342b9437f8eaa1d6c88e42cb8e3a2e5215ec59f251109be30b91a684b7171436a8a8e849b146c3a140a3849a028a119d1a526a61e1a107d1d5272a0cb2104d1a91729060e1378183041257020c1cfd704023f9a02dc049248d015602a805b0412083c82a40dd85960374772820b2105016e02d9074829b363c818852b200d039e5409208816f170c2e08c80805f118c22b8ee88037006c11980b7005e006c073952104660a7ca6c84ff2d465af40a640b7853e02da073c29f030502f61dd903c816f03a41508f6a80370a7c2f3879d0d7a1d24119801b030617648c987210e46096c28580b709fe0af205bc5910a160aec0bc80bd01ce4ab433d82851b0608742d880b709ad096e11996ad09fe096c37b82bc84b708cc27f825a830708cc01796e90162224444987d310b210e46358acf030631a215ec0e91eba0a8606c80db1695039e1ed8528817b050429794b70d7e142cb0384d701ce0aec1d780cb09720dfc05e40e7816e039a142c67b0cde124a119c569005e0a1414f82bd0b7e4d1c1194285803600bc14f82850ece0af42df80b1112222748a8883f05410af621c8ad4850b5a8c0588891112622748a8915b107e0a12119c23315250a861f583af06660a8421c94230e6a2b32142c2bd050a161c58b42bda3da156438b8ad485434ebc1ed846505790a16a118731050a2b54a938ada850b47b41f583330d46298c57a4187830e57a202bc3c50b4d006e1428057005e006c0e585c50162224c3e995e90601072e57d8985152d061e3e988932ebd006e142805700360a842e2839f0162224c3e9915b2bd2177c0c380a5231a16440a081cb19f50a86017805709fe2beca21889122a217a2142c05709fe0a1414f8c4a830717140b980ad0932060c291888880af13fc02b427f8b0e169a0e5c6c30bb2464ca6b86250a16135c26a81cb296d015e13f82a1005e16b42df80568b5b0a1414f8ad4854300bc142829f159504be2e2897e80af0a84058401b89fe00bc00d80572d5a17cc448889322aa1f4c14585fc80af00bc02b80f107864d1ca5f85bf0b162c1202bc0570bce00bc00d85b70d7a16b42e285f111261f4cae9970b0bda02948c9829f01d204bc2c586f709aa415c93f901e825f04bc5c145ad952a16b431045fd96f22d64af48a968bdb2e24af48b5c8b5b2a742c28a9880af179c39485ad005e006cb5193472d4617c414f80568b6f5484288902a89f717142df8afa8777110480e430192fe2de200dc4ff053e006cb56825b8be622448a894d9029b0a1427d401ba9b2006c0178141053e05342bc825b2a421bdc8c9962129ae0a7c0a086bd0bca5344a43830124fa15dc2d895fc84b717cc44e883f1122203cb74825b1ac505362f3801b029a144437b9520829b00bc00d8141076e1af42f682bd0776521c2d085b10a361e1c39594d724fa191c18095fd05525ba42db95f72db605322f6c5fd0b6e17cc44987d30c420a142f645fda3261764b1094b72bfa013c26b401b8bce1ca400d85ad8a6614ee3ce904a803700bcb51801b0af217cc449915b113a20fc2d6401b8e52179c00d96ad0a661e74895401b805e050439496a30332096429c85e70bfa144425186bf0f3a006c2f9912722563f1c449889d0c72456c41f853b060600143e688af254a5c522fec02f0bce1e7400d910c8bef339c57b95e919350eee0a085e5077649ba00dc58b22fa0f1400d8cad05b232a200dd6a30b0e006c68545ed989e574c56545e9a74e536457545df86765cec0898cee84b718844f5825b0e620f1456587352e362b741b182bd2c0a0cb22dbd6e92dee162c0a6d71b029a0e6456f45ada9b214ee1e2853b2a4e59bc5748419193114ee29d8b170832337229dc53b0ab116762ce85ad08821d1a2d6d01508b63aea2ced0032012113c75c45978092014c0b444b9897202dc014457d878659ba298c145027614c22b8c6b50c4a24722afc55f0b862dfa2aec58718d5015e449889d22b620fc2ae83c123da015c1f4455f96b246a45bf455d969e549c5aa454381b22d5229dd1a907361c5c7828c928a67496c6528717193d14c608f91aa8a5f168499944b9897200a206ec0dd059514a615c873f0d65142638b853089f74e9c62c44e3878a0f3cb9b44cb8be652f407e44b9854e4a2a0c7c51b0e15052e3989642825f13fc1198b470b0e188208fc0b30ae1012e0a2856f00e205a2017c02f12fe16f402580a507a2268a071c2bf01c5045e213857281db17041ca85052e3503862f283dd22ba069c0a580e080af0e545b2403b8b0e2de2017c0ed08d2451c0bf85e70a72063c08f84b9291e048c15d945f0f3a3e8c059802900ae05147db80ff025e1f343e38117005e00ec01e8ec91fba403c04591f2897311a48a38b5d16be17046a1858711265d1c6b1886f16ca1cc4a4591ab0d7a042408d80b3123a00a43868537081a2d6c167c5912c0d047e076818f228e179c5bc8b7716b2161c282948f0f3a047c81a418fa28e063c09a883d10ea5d7c1188b88831f11a48a38b7916ee138c5bf85bf0b0e1c74baf85050bba522c8d5830f11260b0c084811b016621bc29b8029081a)) (q (ReplayFast.packedGroup 6 0x2fea01ac035291e0d5c2ab83d3057209ca01ad48f03ba17bc44987d31122455429c801b07a21a8ca95956b2b6e1cc4030812b06962b3462f89c1006a2fca086cb55021a073c5a8948f152617141ab973d1122224c8a888790fa61bfc30d83bd06be06145a78109292a3544095872106964afcb1b41cfa91e2a4c00d94c71665029e05b80a7021a073c0f7c587190d073e0e785810b0e320a0e7c55d05760ecc2bc858b0b0e31d49a381dd2e06048c4cb87bd027602ec285831102da1c84167834f050a1d0a086c587169d029e05b80a7021a073c6388c8b07861bfc2de85c522ea2b6a0e7c1cf291e07720e7c1cf291e1c120e7cc6d283a22441828c6a821b2d2c5a883c50dfe16fc5a740a7816e073c38480a7291e077400d810c83bb1714118410d878617bc44e883f0c61029ea4781dd159d00d61d1972f014e061401a810c83bb006ca638bf4839f0aec5a58b5507662d3c1e285bf0d465d7ca958dad1692224c39886c705720d3c0a387d3065a523c54984b922720d1c0848b2105f64dac0e781ed03de1c8401481d703ba070a384c92718e11c162f7889122a20f0ca12840315ad18c6201863084e71c142e282730bdd1c1656a82732eb91ace1558b328cd70e9416c8b4e85bb170c387425f84be0b72318cda9156d145e1d98784893f170c478440798d631c4b5282d8816f10e405b849f18960aac05b8439093e312caa18c5317e2145c2038aca8a2f02dc21c849f1896550c6298c510af616fc5f8851718ae0e9433d93c30256233c0db88710cd5145eaa183d70f2e145c2ab449f8e0a1acc63485050b82127c00d80870b021be42f58c591122224c1a791510fa602e49fc8631159d127e3598c690a0a2fd4a61849f159d1ace359870587ae550c1ab82ad2c3a155a359d309159e1acc63883a70e091ace9848acf0b8a05e43b38c6b0b0e531c3518bf518b2464c1ed82b9069e009ca9487230e4219f4359470585b231aa37dcae9298e30422a4d5e5260913769958d5489671ccc25944d78b8a05cc28a857b09ae13742a44277903a203c19f82768dd715eca6346d390ea217c8a785ea893f048c369859f22de523c984945f2d8213fc37d94d1010e5b3c2f58891112645448ad93ab093e330a253c505094d18e628294c28a3b18e428e44f78b0213dca1246198b0218622abc7450aae001a26fc4df0f21154e2c08587162502de21c80b7078a154c2a686eb17e1154e21c80b7107a21d4baf8c50816f10e405b85530dd70ff427f86eb27a5154ea4785530ad22ada2a9c55309fe08b4118c5bf15a902de21c80b70e220ff205bc7050aa61c2498480b704611c462c083c50e665d1ca95870f8b7e321a385c581122902de05b830a8e0b30042e187048e13090456d470586163002380c581010d1bfeb9e942711211beea43924e846330041e2854d106e20f43e9887529aa08c456d9309190102e6091945f0da602e4059859f03d206948f081668de35b5cb5192028807171420146dd85660f1cb0946db868a3dba36ccfd3289a1c5209cc1392ca5080e1018ed120e6082c82946ad805e1ab236bc375261908161ba81068407080c10282111db5080e84482031e0d00be36b802f0c9d1b5e228845d08be3bb236acefb2db6112c77846adae6a3be20fcc6ad168501be5a186ad16c5015682e90b500aa08440fc806f1dc91b0e3df86c286270acc18943ff90360ffa368c24311e51a961ce82430d491a6e121873311e51a5e1ba8a2e86271e9440f8312892f172c34d86970a2a0294436849710591b0e4c58bda8d832f041598bc88d7b0f44a4646b98e8a577400346b58e3a044caf491af28c51ab60df8b2e821b0434005468986861a22026c3b90bba510402646ab9e1a47fc0d046a98e664eec8ef46a7a9ae4a42352c6cf10611a860df8bc88a4b0f6c754451782ee46aca4783b928724dfc138852d056b1adc395410b8216145c29282b505ad195e1e291608957173c25543858732195a12fc38504bd1a6e9d088770d2d1a6615c8776890f044c24344b790c212da34ac11d024a00a2243c71d090d1a4628a857f09c11a261a38bc0836706c40d988268d031b3c789467f8dde516233dc733286246dc9e1467589321b3c33a46798e3219de1d081aa8ceb171c399851527661e4a284c5150a1107460e880288aeb15d49fc466d881a3cea1f2c34707c919ae38b8515287d19a6b3488151071199e1d396268cbf1e6c79846338c66551a1bbc37704a255fa32ed2090fc61ebcb344657abd20d049654065866a0acc03246539daa4fe2328c007232240c43a990388c9f432c88384591df5038e12583d901c5192e1e296288c8b170cb36464389fe4f4a31fc3a914ed18de2148cc08c6b07847e646338fca2384b42463186be547a2ecc2510bb118be1b682d482230444b35462d85462ee2314c70d04f1186e9d5861a8c474eac8ef8acc89ef238427b93dc82331d1408c461ba3be2d2230cc7332e71184627f822c8c0f0e5c1cc8ac0846b08d42f945fd8a0a08b22f6c64f0ca61e022f4c5c112fd177e282825c83d707ac11f45d987b248d22dbc39b07322a8a2d8c4f70df116b605796dc8ab33cc4295c0ad015e2ada119c053046500f601e92b0860b15ecbae413b82760c1216ec3d305b903ae29c80ea805b00c401643fd80360ff2294c63f0cd9148e1cc8a0e8a37) (q (ReplayFast.packedGroup 6 0x332c5e9833f00cd084e091807f2ece02943634079808e170c2f7889322b622448aa8005038a07cc015807883e7048c1d882b9069e4dc20e2c02b038a0a9438741cf81be4dc20e2c0472d4617bc449915b005607140e796a3056217ba0e7c3d506ae0ea4b5185ef1126456c44881cf298e5cc438681f30572354417c800301bd07ce38b8aee839f25ec60c93bf157507160e294c72e621c5c57d41c5984a4efc55e40478056001403f8027008e07140918b7f26125d9c5c780a50a0a132a0e2c027054a073a023c02b004e029c2f788930fa6456c0238b95154654d45a24047804e0a945bc93bf152d00ae0e2802b008e048c1d880050b0200fc15d93470b7a170c2df96a9032e02ec2c5808b1a15071601583e1004e011c984825a805707cc0239585093e07143978347005507ce023812307620f840028027121e0cccb5782b926e1011eb6b9159008e009c11883e103e60d1c1094047924e0f840028027046217bc449889d22b620fc1f583332d5e0d2c3228a150d3e1c3427f82b903e201fc01384cb01f60294066820d0aba1a5417e8047264200a4b05972a841b16b48288b3c800b094c0028357069e08341478293023a0f24a47829589f60722149c00506ae0834a47828f09f60d3c3518ecc851f094c106948f000a0d3c19980f1051e16fca0c8aee851f4d1c129c20d291e00141ab8333004e04341098206841b00141a783570666009c106857904a6048c8ba930902d216f4095825b051e047427f85f8851f146c1cd839704bd096eb5396b7007622940f7425384a60834002834f06ae5a8c12d826986b6047212dd6a3268d094e106800506ae0ccc013823104275ca401d87db03dd08361068005069e0d5c1998066841b00141ab8333004e0834984890f16fe2ce42ef8b76841b00141ab80270666081e08685ef113a20fc1f597011671072627f80d92d6504762c38cc480cf019c2f78891112645548ad81c500f352fcaa5835f198a4f0c6654067924e5bba015c3971751001601385e7000a05bc0b8811d024a00ac03382070ece0ecc06f8079028a1acc91d86130ce656949344067805600140b8812502de40d4764900100ce094c109820c805700140b8802704d21d9c1d980df054a05c4091825b02de04ac01581c91fe909a6013800502e2048c0b785e7040e40d4129802b89fe00aa129c3d9028e18fc3804207854a1e72015c25b0be222448a885870056530c55741f38b0e2cb206fc2b903e200b434a407982a20c8c03c84dc80574e9c5ce40058af2009c15280050056523c06f812b03e6145c80096e9039309a4b5740df804e15e415280050056523c0b38109024a07cc28b8ec920025ba42f78893113a1f4c41f81c90e0a186406f41f3804e15e415280050056523c388859108ca1bcc2948371121100ae2f3879d1d924004b57802b02ce04ac0f9820704263fb4106c639207907ce30782688057049409196a30bde224c44e915b107e00ac0e4c213041a40f49958fdc80575a846d48704800b179c152849b05020f6415c81f1000a0ecc016869502ce0a5c834936b2ad2051c39093210056165421d81c91bf63b2480091e504a63fb432d88b883931bcc37b848f0866473c8fb402d82fa1762002c5e70f3a4004764849b0d3215e4b5180050bde224c8ad802d2d42081c1478fed207a0a4c14a8475099100b61e286f0800b40047648dfb060615e416285e702ce3edc0f9839305e60bbc8258fdd0c8200c4106802d039210ec3f487ef0b2a1f2c4128539000a1cbc1a444d9adc60af49684371912222748a8883f274e2da460a8da919810c8e934922f00f2054491d8011265d07ce15c832309b1041e3a8904a81bf2a9c19e8aa8804f0f741b882b9027e009c1a781f1221207cca66916f29a616a406f869502ce041c192804725220bf2389c2f325c914a6934922f26424aa42ce403d8a5222f401e416d8b22023c0b6437186e20f74a6687118232021a232c4ff0be6224c44e87d3107e1194382cb9f173a10645524465a9aa2a9c554846515490dc61ab83712a860f74382946c8e1f30aca638b00839f073c59c470984d62a92148c3a327825cba147cdfb0426082c10890011fda3f74148828e84d30f44134467da55255cc33e85728e0b186c1fd46c789fe132a359c4dd245d19aeaec8892871b1124878428f851e0e3231cc07923f918c6b7995a68c3714e408c40dd9f7e151c872406781ba4cac0334619874617140c2424d849a15ba2aec2512515155e3998eb0839f0e940e744b996f216fc30c44a7a7b60cfc5524407a7862e221a5c34b16890f4e21c80348697531455143118b0e1cba185c58b15ed0a16282854484e7090ca2540e78a0e039a12fc587188508c62e185c5154507be2c38b3e839f0b645bc410d8b8a16fc54e40a78b8616fc5ca4035806a31442df80b712fe2d1a030d1552b0100d605b803500c2029c2e1810d07fa18ecb9e410d816e00d403080a7021a2fec2c382d906be52fa086c3a505b2177c63d9309298a2b52053c66b0d65018601a85c30616157401a85c30bde224c8ad8061159e4efc635406182461db42038c6b017e0ff42538c68806b02dc053810d006a07bc1e881cf15b61714a6386ff00c1073e1ab817722ea16942de85ef0d46224412f8c6480c30ff46004035a91e00d4ba285810b0e0ff456a8c7b0c72) (ReplayFast.packedGroup 6 0x45e0e58087032222440308131008e2ce408b809483970644448806102620c14612419180c2011c098878d167104c6002804700c204c40c896ef0161064644891550516224c8ad855e826302540c881cb0262045e09d83d101b213fcaa780b1297e4f443f185990af21cc43d7811683971dac0c8c04700c20644baf8b78832302540238061112e20040028b59009a13fca658b4b05462c9c0c881bf16ea142c7e94191964e06fc1a286928263190c043410786aa07aa030c10700c2011c09885350afa00141164131aebe2cfa030c107008e2244030889d107e0642083c6cb020d04be6a98304821b5d040434107808e041c0028397021a04bc0538401041104be5af810d8b7e02c4449889d22b620fc1f5834327862d92083c4ff000a011c04a8107009a2d7c21c8621169e162c5c1850b05463f4c0df8b2c820f13fc08340f18e3e4f5c9118536812b025409780f0812b0254023820501e3025402381ca812b025410980f1019a0f0c0cf9155106a04c204ac2130b8a02540868047032108b6baf8c0a8323001409a8b3481e308b402380f104aa2a5c2f48af881e3011c116819101e2171410682cd2e15064600281912b0225fc8aa85c1106a04d45704191952206443084253800a531459a422d808e08b41298255825e0812129ca9707a213fc06c94bf1eba142c185422d8ad2084e0238005021a2a4455c83c3072a0a2c1bc94be821b1b2c02384ff021a08b2102d4c5167104860908034832317142e08a9a82435d0456b41078b7e08b205acfc1221614fc876407f866e0a62023c107008e06440838121008e01fc5fd8c7b2b3e321a03fc04700fe05e400287672916538c8d5822f0772046c06294d3013602d41eb8204816b01fc0838121008e08bca6994d1037a02dc05a8191831a532c61b40b5842631aa023c25500fe064409080b7020e13fc12991b32a8602d40de81e9260a03340238c8705ba0bd2129c25309fe097c21c82dd0459095603f8191024202dc083948b2356046c05a80bb03d209540de954329a253341de84ff04a60e5413f85790c41095605b97412e8a094a023d25d0d9e532c47080470da5094e63594cb1849084e1ca82530872317a090c10700fe00146938063037a079cb5482130702041c03f8063000a079cb548d27037a13fc39985810df217ac66e8891027e096c8a88121284606dc67d4213981632bcacf8cba83cf018c1ee81790ece522c2ee81e70772046cabf8251040b0e4438394a2820f01fc10980b7020e25cc0de95430bce1e74002872904d1041e03f8107045e53440de948b02120814109c07f1a4e0a3a083c07f00c602dc10982932a8653341de85870bce1e7400287290b7e0954002926b1ac6041c2d3429380fe0a3e4b981bc84ab13fc2df802504aa31c2109c07f00c602dc0c885bf000a522c8d583b90212046c05a80bb03d2084c0de85e529a2536403b85870e3a1ef4b1085770a2613fc4ad427f80ee4fa42b983330e625212109d48b0212018c102c0b709fe15ec2df821280c706440318137090a07a2031c3dd064a069c08d80630b520812109c2130bd509a638e904a84b745bc09f84b08463320c63d970309ed084e96787fa823b0e6423e40fb8e3a084a03fc07f2a8608c408e856904d101fe12d8231023a09a42e28005298a13fc0588c3f18162244449839f22a21f4c9d581851832042409f835329a6059c066807f01f509a6a628c2484b70f8412d808684bf10e45fd425b8e1608c608e8ac30462550c57d83c50a9a20d441e9151239621d4a118731051e05041ee80cb019a13fc05885f30b3215e408bc11709d908c608e8ac304622bec152828e8463047458980052e822b8a08ec23104b6061c05b827f04d2047409f94d305261cc414a825f007d0a5618291bd09ad09fe0029543298a301208ec005023a5314606411d800a15eca63811d180509a600280870dd6301212fc3fb075a3ee212dc231078a16fc12f825b2e3d097e1e2840284b70f141cc81730b7e27f41f48521106a20b48a884de846309fc11880b70b7e09a4aa18553052a17bc449915b27ae096c12f8ac8852b08c42df85530bde22448a8925d0c462b5a13fc231078a09fa118c5bf1a4e154c4b98087007e0fec27f823085270d4c1c1419da75645240ce427f816e0e542df834304fd0a3ea658ad484630eb41184269957a532c567425fa9962b6a12dc3ad0f2e3ee2129c3350cad08c67dc86f915e1084e19c965e840f15ec01241f38df233020f7c5b116cd073e1c5869c838b0e5c1f2411d8e6a4eac46e91b509ad01e645f9730800b0b1400283d280cf170c2df8c42808f160425f400585460012015c09102dd0016015948f0009009e37786f7287100161528067004e001401587670766011c2c3807907920a54002802b0ece0ecc0238067004e161c03c833d128d01e608e80f115dd009e033800500fe009c0f79729015653543eb87c109fe03f2033c02b291e0a9403c800500561d9c1d98047124e019c7664079800a00ac3b383b3008e009c15296af040d011e15c834f039d00ae023802b000a009c03c81f3038a084c15296ef04d1084eb5b93090bbe5a9a0e2c00500f207cc023802703de097c0e285c306b507162c38c1880f301e4b51897e80f3011c0158027054a00ea033c3c9297d011e0158005008e07140f9821300f2))))) (q (q (q (ReplayFast.packedGroup 6 0x9f4090401b803610e416e897e8037006c21c81dd12fd006e00d86bb2e8a2474386800507fa02fc08481c10aae00d40f4d74118d5006e00d96e912fd006e00d81bd07a2155cb8186fe83a300d456d812f15a900b61d7834f005a018415c906903e207420e4c0db152507062df83050a2a15ec4aa413986aa04e408f81432955006e00d800483770fc41fe41a587fa00120d1c0db0a85065e155800481cf2b3c0738c6a83231cccb734187a4ca4e340cb413381b62d3a098d13b098d04863488c7a822b1bbc7c0410f872a0d041f14107866e119a080c3952b0d03f6a6b927681e30acc12181bf066e200a073c57b11d9038e1ba972c81bf14542c084e081a7478c9058077034503460f481a48153048456740a7873e224cb2a889c812b0e54a10407f856601fa041c5c901e1019e2bf890280c30d3c06f405f8b92142202ac3c704e500be2bc802e808f05ec0714041806a315201dc769037500de1518ab4804b0ce4159949d2a95002e10e91670051001601280370016019c621800507ea302a005c025008e00dc59f800b2e8a30dc2e08285054a2fea01bc985004a011c01d8005166a00dc3138b44806f002c1d58047004a001459a804d29161e5c156943926fe0a947dc8b1f0dd2535c1a281f700aa057c01b403b808e00940028b35030e2a42012c0050016009401d805f00c2020c15683ab000a5a5c20280408107101465d4061800a017c394800b007600940238b5f014e2e541048719119245440688b5f07560d4c15696971aee2cb202fc00b00760eac0128047000a01343cb9745055a0a947dc822f00be3f747b580d7006a06fc5d9405f80c22d7a020cbeb00820fe47ee403b804a002c02380050076017ca6296a315c60fd458b405fa98a5d14b748b0d050a0a9456a4041997606fc5f5403ba98a2a72012c00b008e001401280410e5200ec02f859108d5017e2a785bf01062d9201dc0410016011c002803f0a9e15ec2df805f007618ec182403b8af61c7415282ad16aa00ec598405f80be2d92020c5bf0016011c3b383ad0f2e5d140208177291646ac15682a50d5e4dfc7dc80a52bae07d404d810307220ef40e4937f000a50e4b10869f0152161c04a85050d16510a054cb23006a0d945ab404181a6161c020839d00165d1406387970b7e02a4b5882a50ab22b4a069c00b2e8a031c3cb804720a23cc2020c00b0b7e011c02080838b0e017eb5881ee808300141298a94804b16fc0058047000a0094020858700be5ac4baf889322b609941528c7880bf161c5ad87a9170d0106012800b00820eac00285dd009a46ac3cb82ad2e8a0a94a1c937f1f723f74aeb86b70d62535c0fa81c70d1e017c47b8006804b002c2df80050b0a141c0698729004a039c0f7871d0535009600280d30a0e002c020804701061c7407e8109260e5d9c2ed80a50b0a16fc2f58025112609545c740fd8b0a04c401280d5855a2cc2041c5bf16ca0e9404193c281a7141c2c2800b008216fca4591ab021202940c880d301ce17ac44b87c129760ab4ba282a51761034e0058041291604248d580a50322011c00282ad2e8a2d740988b2a819f1cc4a55408391a621d424440418b0e01040419461298e0b645854083808216fc0058507046a020c07380cf004a0a9456d40cf800a153c37d4083808e00145518101152901062df800b008e0104a63974515320a940834041801616fc02387972e8a031c06a8507046a081428385bf0bd6224c437889122a2455444b8175046a002c023800501fa0e74109853907a255acadb8527019e034c08786f902661f3427881c1022a103c04180408427031c2f385951e8e506c2754205a0a219b454d40fd81fa07be152803481ab5d143cb85ed083902a62df811301a901060548040824f1f4446495e927b1041e56897130a8903f654a828515c103b61d29437278632ba06ac66b0bdd03469d38b6c812b2e240938b6a80c32cb45a78ecb16d900ee1a286a8801703b4023800b167201842f48c22801703b403080472e0a002c4bf803a801703b40309705008e0014102800b0a6602bc282825d0be62dfc6528893050a201c40b822c80270a8c5e9400b81da0184b828047060208140028047012a03b403097050426013429c800b0bde225c3e0889312fe1414057843b10de205c4038b590e3a043c9f5841104b607fc048868d0026041c0f7401392822d2c07e80f901a20354009425b89b62c9a005c5ef112e1f04449889122aa002c5bc8ce7050a23ec63581f385462f3a005c505015e21bc12d825f0e3a043c9f58411081a28740f983032b6e55ac06780d30015097e1428c9b006a23ec316425b96b22dd438e8255881a4faa087c71d0a32043ca1e422d98e20a8c26d8bd2842703b40309705008e17bc4489151010e0014a0d85ef112a1eac0438b5916f21c7425c8b4b0e660a8c3b18345164d081603080ed008e2ddcb82897e82631c741a2868707fe518a076c1310b824d1c076413181da0f0c0988061000a22dc60440ed8262011c0308b3d000a03b459a4131826217042fe41eb8c5e098a0e5c33d1931071616b8367038906462e08501081a1614237885910de166a098c13100c2001449f8397195e16fc188413180c2011c0028b5d06860fac41e88752ebe2e2208bc871094a220a064d4291b51018603081310322224408b80c91855) (ReplayFast.packedGroup 6 0x45d4a3683570b3e02e479982ad0de651ac93c928d0f7e2f8c2ba8ba681430014068876d192e32e4b2e857f0d520ab419f8bc0810714e401a809701a21d1409080570eda1e740419309014e0e6c05080bf055e0d641b540a1a61202e407383330cad020e0028c970f5a328c1cd865680af001401a809701a214e41e781210e8a015c0418123291e0d5c0db8ce3055a51446bf8bee8107001406d80a080af001429c8035012e03443a281210106015ca478ce30f3a0cf485d811703a5015e0028083192e32fc3d6865719720e5c2bf8057181d034600294d322de03342cf91750e660f3c050c6cf0f26237c40987af24b259a4b438c0e812f00d403380050aae2d8a041c0051a02523c6514067800a025a01ac0a100ce020c01a81fb03d1019e068813900cd034629c803500ce020c9ea81fb01a21db416287450e6602843948533198a309474c86a4822b30942ba8cee814300d404180670142175c2f1913d0a96064a068c03500ce020c2eb81fb27aa178c3b682c5076a07342348193002e04f4068807500ee045409cc3a12e7d045629c87450e5214cc399908d1f96440c29f91290b26058c31b8307216d020e0028083022a5d046374115800a020c0338c8505562ffc08a8c630e76172438f83390afe01e208ac005010632140338035027e02840db40e7800a045205fc00519b251dc60e4083ae820014033876d006a0b1429c80a70e52597435c800507560b1409f94d306a63ee48b782ad05561bb437986f7036e167cb4b8109236255f42a492c9057a05bc101840b0af2020c5f440a7800a039a033c03500ce07ec05f80a72e8231c2053c03500ce0b140974067800a02fc01a8c8d190a019c6378797014d02feba080bf006a07ec9ea82c50e66138c09780db0d9e1e4c46f88130f5e49642778c2b228e33d2097c5d70bc605dc8d594e30f2a4ff4256937f097650e208bc005228e345c68e85150b8e59a49f6849910ca0dbc4144115831a3362073d553000a451c06a40bfae8202fc01a40a7858a05dc2ee83b923562a3416186af26fe50e4052809b29ae1a7c0eb803b07ae029a05fc005058a039c680965d017e3472073c00501ce0454ba29552822b522c08483b90bba55f41e7811507ae1e5c0cd4115800a33e4a468cf281cf00142ee91471b1a03560c68cf2806b5d04073811507561e6c7dc80e9006a1db416285390e521d1408b80d502661c643998f8881ab00d407380d50229045e08a80e7058a00d43b6872901d2036438c841281cf045c5a580e729962ce2073c035022e039c08a4117822e04bc635946f184904be01a85c90cf1045e01a9147022e33bc2e68678822f00d42e482c50eda14cc33b4115822a0014162803505561db4b2e811716a62e4c5a182431e1e2e342ed80a1260d045e00282c5006a1db4394965d055604bc08b8005190a0c5466d411781b2001408b86ab18c5045e1d582c50a721d1409082ad2d2e41e408b80b7800a02da097c005058a1db4394965d07560d4c1569697283a23249eb8c411aee2fa2090c0052bb9045e1e68175074204b4159873b0342514c3ef87e30fc21e94409882105060c5a08ac00516fa00d41d08719022306ac2e48cf881cf175c1da819301422de206fc5cd035503569d680a1821201fe28a857f0b6500d6ba0800501420eac01a807f191a321c5aa879b01b23ee43558c6480ff028401a83ab01be1e6c7dc80e716e61b3c03f80d481cf0eac3cd8fb901b20aac4c9869b183d037e0028d1d058a597405fc57f0d520d141568bee806b0eac29c85dd2e8a46aca458797055a0c740528109023650e47dc957d2bae1a7c0a88035017e2d24590944f166502fe29c8745017e036406f40bf98be01cc62e4035a9160eac3cb8fb9235650e41569745063a575c08d853902a21a7c05280bf01ce2cdc01a8b1e817f0eac3cb8fb90a721d14a45937f02061d9c0bb91ab287209c41c883bd0d3e1774ba2831d2afa02940ba80d701be02fc073c39d0486492c13340df825a1cec7a840bf982e19d460c40b78d423072058d4730c350286050914701620bc45bf8c711856035c34d40b1800a02848a38b7d1a0231bc614817507a20ee48d587bd19f20294a0d870d0afe1aa446d8807022102860588b7f014231c2058d1ab29160c3c052810901624ff43ca822f26fe50e405b8b771696587c59c40b78d3e0a8405f82c50a72535c94880b6817f31a40398c6a816f02dc34d8c22816f02dcb0f8c24816f05d428a85c70e661fec7be8117022902c6002948b02122df467986bd19f1028667a80a119f502a606b86aa80e7145427c85c700e5029e0028cf318de33e461484f90932171c1ce82431065015e31486a8808f023c0b740358d9e01fa00dc767008e00b2002c01b053e001200dc1a5032e00d400d8439016e077400280570152074405f80df078a321c05380b0815310e400d80b723261c34ba080e680af10e400d80b700ae2b5413e8c7a80af006c05b85390872037c05440358872006c05b8005228e5c0c01a80bf00ae09046434057803602dc0ce8395000a0ed421c812f0af631946b1805707b645bc39883410b3e2edc09c8194817f13fc638820718d500d600291470a7210e42ee948b076e042438681c1046231aa00dc439003602fc5aa80350376001205fc005003610e401a83fd2e822d2c18e97451526)) (q (ReplayFast.packedGroup 6 0x17842c784e480530014014965d0e5201f482540298052039403ec6f3005101ce0028c291a0233cca3b8c6e805301cc0148077800a59742d540738f3a00a604b8013037a17741dc948b23560264014816302aa01cc08f937e80e7522c014815f02c6026417091ab014a025c1dc807d0f7a1c34199807300ee044203ed48b0052057c0b1809905c246ac04b804d077217743b381772afe026c039807706ba0c6408a80050d8a2f6a03bc355022a045a039c33301be03b41aa80ce80530264a458013037a00a49bf94390c9a01cc0b0815301a901ce04b802926fe50e434f94d70e1a026417091ab014a522c0848a8d2bae14448ee8073013e02a2039c005131633ac619942d195500a604c82e12916046c04b91ab0772004c0de802929b253440a0822f0d761ef405d962100ee1bdc26c4029812e013409791ab29c6522c08d8073011200a404e809702a6058404c85dd0ece004c0de807d014e528ca6b8434814f15ccb1094a280fb004c0de817700fa4a74973832c80fb1bdc151831f016501ce002809905c2025c0268013037a01cc0b78145028e04ec3d6807d02421444064407d847e528c15194d723b101ce00981bd012e522c08d809905c2538c02691ab0bba1d9c0bb8157014e02e4090898b0ab64d5c04e802900fa1efc1968073000d0486002926917b5029e00282e1009a46ac11f82a3024202ec8ea80b303da029a090d1ab077217743b381772afe02749ab859d016502668d5948b002606f42c881212872133c04c815f0dde1252090c013037a1644a45811b235602640af8121085e02ec18786f7092902668d5948b0236538c04b804d002606f4260809929a204ac048812f817204bc1e280b9017e3f3c1f3853500dd04be0688fce825746aca71948b0236130404e85910bba1d9c0bb816f0ac6048624983290921047ea6b8625038e2a342b995d723b9045e0028cab2c1a334a067c00519f233ac0678cc8822303b405f83c507ce20dc40388170222045637b802e822300146198cab03722f6a076c00519f233ac3c48bd0805f1ab401780ed0c9e115486a40ed88c25c4206fc00519461c7467c40d5a9ae1cac38184350ae503460028c292d16328a067c58927b501be002806e81931ab401790ab08b6425205fc0052ce902e6002868919460d145e840b3800a30cc5c2946f18ed02a60028ceb068632aa053c7ad1315025e155802480e70014b444063800a32342dc95d080af55240e14025804a00ee2eb8013035e06f201acc67031a3392012c29f000a0094394965d0a750096a45811b2356047c05981090ae2004c0de8531228e00d425082790e1a015c01d80250666251a02bc00504f2522c08d91ab023e451c18785310bba05dca6c85e529a21eb4b10921300ee01d40358573059e1cac0b182ed0caa0aa43614035800a451c06a8c6e804b001401a87ad000a27b40208c63072a009201dc00516a606345c64035ab02455441a80052bfe15f40208bc101ae033c9e84013802652440334013806a0a9400980350076018c0398057012e2d940d68b5e812f451c05340738076451c01a806300262d6402b926d194a0f449fc88db22b64f0c64f405780760bc404b403b8026025c02b8073007649b405380a90e66508c46d915b278603b460540b18b261dba054cb6527aa072ca1540a78e66520c1e180c9182100ee01a80970a721e5401d811880e7015c00980a70026015c6028c9d015e00d404b82e50f2a2d6464f94390d3e01ca053cca5193a567c602407f96ee567c59c40798b2606a201dc3d90bae05dc1dc948b29c64dfca1c811b0c9a1cac160852d049609441bb8029098a058c0f84013814e186cba08035012e4f542eb801300761ccc38c83a101522de459c807f0afe172433d810900f204ac0c98333068a0dd4a9d8b268077004c01a80970e32506c46d915b0ee21a7c40b88070cf217241e893d50bae02a408a8c25007615e42c983090852339a01dc50d0f6a029426d81f2802700d404b83d900764f545bf83d10e6633ec299857f28aa0d14009403b8bae05dc1dc93fd05e21e541bb803b26fe0ad4a1c40a987420ed48a38193021201fc5bc80df19dd025e0028097006a02a436f8b6281530014198806303ce303c659959f197d025e04b80a7854a00d204bd741012d02861a181bf0389025e0028097074200d438c829f1852567c679806302222df204bc0972e82001402b804d006a14e46148733291633e42bf80050546528c5e894d7068a06fc948906f02c6416a04bc0052e82340202bc29f006b00d402b9491010602840fd93ad168e314408483d1012e235c62b40a1806a015ca4880831896025c47c8c56812f025c01a80572922020c36f8b468107015c01a8083014e4eb408481fb292202841e793f911ae23845af8c930fca035c0d040a7806a015c04180a103f652440538b65193202a465d40a7810602c402b40a187561e6c7dc409780ae524409740838a72015c04193d50231020e30d8057006a020c04b8057292200d42ab94cb1669025e02b8035039a050c8a39491012e06345ae40978782035c4d392092ca20d8c3f187e50666204c470828703be15541964083a9222d6406b873301061b446024083a922327c5ac83cd02ea451c33a8c9c80af00d402b80670081015e0028035012e034402b83cf01060f5c050930928be) (q (ReplayFast.packedGroup 6 0x67c8aa822b106a089c1f181a880cb079c0d681d303ba019412a4209800a4002102c2ad040900c6018927b0cc9042e06382f91e3d022603182ad02160b140448209042607340a893a9057508260028209072a560a104c3c5047e26f411840b3abce02ca085c2ad000a019c11a81c5037602241df89bd0279018e031810a83a3019c0dc410b83a2579c1044063855a082418082a50e6a018a040c39f05660cfcb2c82d5042e085438d86850102042a180c1810412074403381b9072a45cc07d42fd81b6045a070c27101c20ac217cc2d905c606aa17bc1a9039a587c08b42f5835a059c02c42efa2aa20d42be42ed8046048a15dc067067606ea15ac7170afe515a158d25d2bce090214dc29b056a0ac415d8ef285cb185cbbd41eb83a2019c0dc81eb022a00144a341eb87b20744a66810c8143001401d80a103760b9409e40a1814200ec00281eb05ca0bb2050c03b000a07ac172812f073a0bbc4048807103220dc05042ef807600140f582e5025e06fc1ce80af04c60da40878837102e4b4c176c71d02750b962e787da83d7096401d8005015e03440a885cf03d6044c0fb41eb873a07ac0c4419b833601041a0811685c702bc055814285c3096416c80ab16050b761e283cf022d0b6605680af00b107ce020811b2bd207ca102d48f007506160c285cb04090b5e0dd81510426106c0fb42cd859a08fa0c2c3992ba606140e28113040904068c48100859f08fc11a838503f50b36ae98230859704bc056812a85770ad42238f00856b0a6c158845d088a3bd2158c46108be0e3214dc6d52db6118c22690e6853311dc97842978b424ca214acb2700462eb2004c00908450a4e29e853f1f910a3e1b9961884bb097408b83cd03a50a162d192fa850714bca3f42498c26187a0abc8db274d03ee1df878a81d717842c783ec80b303ec075815700b22a442f193d5157609245648503273e2b02124c0591522055c23880fb81d60164548815715864f542c78abb158a03ec9dc93aa81d703ac55e80591522055caf393d5157503ae0ab8ab901d62aec3cd944881d709240758ac484930164aa18a9080b32b0c124815705061e5455e8ac90e2e0162124c24915720a0c49f8abc84930a140ab85e10b1e0a0c55e83c315860a3c28786030baa0924564428f9586055c2c785e12a722b040cc8abf0b12103486d841f2d1e3e1a142cac505062af41e1873327f257549e888e31576035c41f8ab72bfe1c22141c2a5156e0f340ab879b158601e455f828315925164ba294730d3e2b0455d85c7081a1cd436784f528164ed43c942839586055c3cd8079157e162438b828328920ab42538aba85072b0c38b85c90eda055c55c87290cf244ac2c78ac482470a94091427f825e059c0ca426580c241a20f5c7d70faa202c40c81ea82470ab409182ab04ca0eac3d382650756048c7dc82410556096c156819b00825a5c0df833704fe010412081f30e3a1cd482c962120b509fe13283ab02463ee41208041055607cc08193b704a509f61d596971f9e040c39482671fb1099603382ab04b6046c156819b00821ad40f9421f9f720d4c1ba85248247048c155825a82470fdc156819b0f2e094c13e821f03e6099438b88c9119e23448a8881910164e9c26d82410246010213ec2530236019c69887190081087e05280af2366047a0bbc52b01562b4a001c38900060bda081c3ab0bba1e5c8e186b10f061d9c0bb83532356522c081906507de0e420b3d54300ed02e6a6581c680ef004c0de40298f3a01da002c0b900ce001401481670686087c15481c6843f0f148a085cb0381059e1a1813c82470ae400981230762523c0de90692b8a051ca8a832d02ce164410f40b984fa019c05c427d85460aa408b94cb035109e6241804908450016002868884e7001436041f9800a07e2138c0050d7108960028224803b001400e4269800a3d3a133c0052cb9097e002916a84bb0014ac5425b800a2ffa12ac00516a5094e0028c8c8497001458e4241800a318a11fc00515e508d60028c968463001466c422d800a334a109c005199108260028ce2840f00146844205800a343a101c005172507ee0028cda83ef001467c41f3800a32120f8c005163107be0028b8483db001455041e9800a2e320f3c00516e107760028b6283a700145be41d1800a34020e6c00519e5072e0028cea838f001460741c5800a32ca0e0c005197106ee0028ca28373001465f41b7800a30720dac005189106b60028b428357001461d41a9800a30a20d2c005188106860028bec833b00145e0419b800a2ed20cbc005174d06560028b2e832700145e4418f800a2f420c0c00517dd055e0028ac682a3001457f4145800a2c220a1c005162104f60028ae68277001458a4139800a2fa2097c005156504ae0028be2824300145ed411f800a31fa08dc00515b1045e0028c6e822b00145cd4111800a3412076c00518ed039e0028c3281cb0e8c0c040d58e52063a067c5d722ea00ea064c58d0bc20e3a05dc0bb154a02bc55640bb815602b45d140b3800a039c63140a9800a307439d8c44814f105c2578006809f1aec0da82bd009e566203fc07f16fd027e0028c0f18924f5c620409b81362d7c38b8b6481371c64165403b807600a204cc09907760b8c8588757225d0266386888b05c6448c3ae90b28113004c0de802900fb) (ReplayFast.packedGroup 6 0x540e5816703de044411280d7055a0aac09080e7037e02bc1ce824304c657c440240258f2a1434a174015802a520c012401587c203b400a80cf024d00560618025002a0f142e891412c2e2cea061c025002a030c96c8bf707ba03b42f183e1034e1cd43998101029e021a061c025078a15341f0883522a2030c47c8086818753649d38100804b030c00a9185078a0f841f4883522aa45449fc80872b02579c5c394d90201005601280c303fe030c012801500462e1a00ac0c3004a03b40a28d070292049c00a818d18f105260618025028a192c6834145818600948a3829f22fa493463c402581da0f840a28025024d05160a28261020105162e8839b01da05141d782b90fb220dc3e9915b29ce5904a7f9171014a042434f870d05fe089c9ac82c6828b0e6c1e283e9106e456c9f19170818b20d408740c381860e6409380ed07c2033a061c0ed0f2a4ff40a480c50baa030c1d991c30d3e0f148ac8b8116762e0c24c84f9015e15342e384b6818703b49fe8149018a0f8407680cf078a049c0a28179024e0f141a180c304565c9a0bccb5b2c4e329a0a4c0c501da17549fe87950a2e1434a1783e1010e08b4ba086cb16b5031607682072356538c0a4810101f61cd400382f127fa538c8d585e302f217543b3822f018a4bd404e8564840f03b41038239018e05141f94239a7fa03b211ad17f0201081e076850d01da178c2ea9260823b1ccc04340ed87c2019c01d80ed024e089408e820681db08940738135106a454492e80ec846308d48988231226908d611a874d0eb244b211ad1330e9e4492118c753225508b66108c072e8230c2076c29f01d9089e1e2839902fe574c088822d044e0fa2116d5d3045a20dc683915b2a4e340a116d6ff1a0d08ae09385cb1a05089e41b87d3024e5c2c9fe814483ff0a7c63c41a1969a2e04b0f8b3a828b0b84a764127828a049c585879503422bdc0a28127161651cc0938b0b028a068457b80eb01f506860a28127161617540ff81a127ce03ea0ffc145024e2c2c2ea8adf2e824f9c58341a183420d3c80041a183422a6419e8347068604045558adf04d607fa0d0c145024e2c2c3ca8145024e2c2c9fe81450bc6049c58585d50c1201640d08221818e0b8479841a18a1a0512093c127153205140d08209a7aa03ea093c1a1160e049caea8100824f068458383d12836236c8a8915b024e2c12102c53f2031049e0d08b070e66001c172876d11ae049c9e191c702122b7c1c982fa83ff008c56841a1828a163c0a285e103422bdc3cd9539160607fc0d08af71532008cacf8ad1053a2afa0ffc1a12a862bda0d0c1ff2c2e2a6469381a083ff4b6456841a191f22c1a012d4910049040611681a119aa4ff40808cc10342335460a82a52e8a316cb0f8ccc8343040466081a115da059c5b481ff228e3334152865d18b507fe0d08aed182a0404660816716d20a94a378c5a83430e9c0808cc103423334a8f87d7101607fc1528c5a83ff040466084c3055630520d0c1ff16d217440808cc1233a553c01187df18b61f4c14e94b3182904060d0810116d106860d081ff845a079e2f1847b01f506860d08cd5199a229460a83c503ce0d1c1548bc483cf461c66741a1845a06849fe8c148343079c0d08aed03fe324408e8cce83ff02ac11685d50766470c667869f0b9645041b4829083cf1e5411641a187c2033c11641018046316c1e2954f22aa20d42a6829f182903ee3a28cd1000d03860c0834503710356176819480530354018876d00ce00a206ac0d52a8609c206ac06701aa07b411f813d01c258349e8815101ae048a06ac06701aa07740f394810061035603383d12c8e08d4aa787df22b6463401840b38f3601e2031c58f02d1017639e82c101a9013611f81e1023500c6031803100ba0134155806300620174033804d012e02cc079c0f303760e6409e40f3872a0e7c0a840b38062018c02e804d053e03cc05981cc81e700c402e806300ce013404b80f3020208d40dd813d2ba6462407d410180c600c402e804d00ce025c079829f03fe04040d0811a83ff084c16682410fa620dc04a41a183c219a2080c0ad2a3e1f5c3e987c1106e03ec751811681e709a40ce8193025604bc0c781012a3d0136033804d033a065c139819302560e7405780a10f2e048c12183c701e605fca1c827f0d3e05d49b940f3832e090c095839d032604bc0b980f32a861a940d040f3825e0f1c0ca830d2a3d0136033804d01e609a41ae810a8207071405081c681e7019c02682f9018e1e5c1d682a5024659f478d80f303fe3c72079c34d28d603cc037404d807601341a88797054a1abc081801703ea060a0ffc1e1017f02dc11a408984c64e8c402405d806201740314065ab02065202ec0672e8a0194134803b00ba0f1413480bf07c620d441b9151102e02249d282ce811304bc0ce8139090e064a02ec29f00b90196ba2806700765d1416b403180c6022401882a300c9038639a823e817f02fc0a8839f037501961029745000a019c13894d105ae521c1f5883522a2038202ec3eb106a4544158403185460aa403180892e8a019c01d825f00c65d14074819f03fe00147ab8239045608dc1108f611ea63a947aa866100ba00c42308f5d00c65d1435d84f30dee1e141c98064833f036406d825480cb0014074825d00ce082403280d913be)))) (q (q (ReplayFast.packedGroup 6 0x5ec03c850f0f2a0a5c086821d018a02c4128810f069e04cc2d285d300de0534386936d05be0b9c00381ff072212cc0c883bd137a148c5c7413382be0594076814b00d6019403c8795018a043c1a7842b0e21043e394814d153a2de45ca960316bd03160b2806500f21e54045806b02960564236819d010e029c3a2834f0e520812058c14b00d6057c0ac816500ca143c14b810d00f21e540bd808b011e03b406280b1069e03a404d87291ece053409940c58a1e01e420486ed057902c605885e10e2102c628783330c0a1694037814d021e0a9c157406f953a2de40be8b6c80d703b4032815902ca057c19985e327aa4bd40d3850309ca033403583bd07ba01bcafb80b10b421c44937819d0e624db40a6818b179e0314635418b8316321c1308c5e8317062c96c8b1683170e641f388350316335c13b8bde851714bc9f3414d882a0532144ca97015a2dda0bec3bf0732106441b915b137a101c5c7411d823a001a0bdc17d02f60872102c09b206208147d941e383c64054816822720110a1e143826504d6407a143d007040e4012141c1a1204109ee81a900f04d640f20f6c2e50845078e0f1824104d6400a0f1d0130456401a0a5c1e300ca05640b2814b03da09e69f382138b4214bc9ca88b283db1bdc088414b810e078c0b2815925e2052c05341e383c61b7c04341e380ca05640b2842b029614ba0cec5e1264611b414b856e832b08d411590ce8223178414b81e303fd02fe3998259017d043e1ae83df05be0b9c1c8410dad924bfc1ae40ed819e0192062c6cf051209ec0f08cc280df056403285e3034e0f74a4392f480cb0ccc037834f06a600ec03294d9010e03cc06180c50d2250ac0fb40c5a85606ea032c33300de0d3c1a9803b01e601940dd966703b90196037835300ca074c1a783530076054414587df0fa657a40fb406580de0d3c1a9803b00ca03b40f682810786455406240ed80de0d3c1a9806501da0f141c2820281db0f0c29a810e80cb06740c780ed032a0bbc03240ed831e536408640bf820243da037c06706ba0d5c155931d00de02fc13c82a50246555c31a406f86ae0aac05f827902be0fdc15281232aae078408880292ece059c831806f0e52099c93c80d71eed02fe076821305560d5c05f931d26290a06ac081ec81db0f84076427981da0d5c0ce8279006204bc15595e1032d09e61ab819d0326057ca459307030216f49ce401588b20052138c45b002909ae22b8014810b021400a426988aa0052132c4530029097622f801484b3160c00a4255889e0052124c44d0029090622580148473112400a4235888e0052117c445002908b622180148457110400a4227887e0052112c43d0029088623180148413118400a420788ba00520bbc6870029053e0bb814e80bf15fc02f403582ce00d2100d5d3057507fe2c7828283df0d3c1324097aa36025a041c281010503ae075806680070dec00141e78c9209e20e5c173092d06e69788671005d06862288014827717242e8813a82f30fec0439471007d05de1498fc30a8e448a053c0a71305053e7de90f10a8243f20a4c0d901b62c820a2c4fd0029017e46b805f0e2e17241af887127e904b60bb82d917f1049e1d486310c8e1a3c37494590491041e15280e880131834004402f805e125400a40bd802a02f480741018852005207dd545048645343e840ed80ce0d72075c3b305d1039e249829b0029030e09e974102a1025e8d8803a806b048ca6581ac805b019c01a81dd0f2e070415581c7005a08040dc85c90246090c1e680d7050e20441339732806b0d14016c2ab012e065a011c1b7032e041c0e3401ba2f600b200ac0e7002a008c0e5801b04122dd2011c0e7002a006c5ba81cb27aa079c69380348037039c00a8ce70396008c093801b19d217840618ced0e2e00049df919f1a62232464d8c210b1e45548a8954124124e9c2da823518cd030e0738015003633a40e580c3004b175401240c3802a039c0e585d507a2008c0938ce50f2a0b0c61083a32c4d006e073819900361f7c061401b81ce005467380eb0202008c09385cb0fa652cc2fb8c210e66466c9e88ced01ae006c63340eb8a2a008c09385cb02e61cecaa3812d0c661f7c3f08829236a139c2a840e781f60514075954301cd03ae0a280fb01da0aac0a78c0681cf039c1558c0681cf039c07693e70ba603ac011812728da0ef41558b3b186a199c616414581ce03b4162814501d651f42d5414581f605141558c2e828b008c0938691055630c207dc145055a039c07681790292008c09380ab028a0d140df80ed01ce05e416282ad04b259ec1a980fa8293008c0938bd90d222f5a0a2c2a5055a039c076814502f205240a78bba82f3096401185e10b1e54e4110414981da05240a7d44901f505260118127074631345ad80ab24120f3412180d70fbe1f8c40387c11e99051607380ed07ae0574175946d195a329c3158ffb189904861e4962682231db41d68fb9006103b63cd80e78556039c04bd4cb0245008e01185db01da025c088801328e600fc286947e8223008c04b80fb0bc211ea04bc0ed055a03b415280ed044a04841a28067012e09f40df80e681db005406781ca818700541458b748047008c06780c28047030c0b39385014a0a9415581a1004612d4639402382ce0a9415580230341030e00a81cb0246) (q (ReplayFast.packedGroup 6 0xc601883e31d46066a039c7d710760804018c1c5012a047a013c12b031e04bc1e284aa8043143c28582a9005a009c03380210eda00c4002835502150086154850f0a1600b41518073000a0082013c02d0552143c285800500ce027c01382a300430084b11811f114a094a010c1ab038e06d412d85cd0041027e15182f680af079402b409b816a03742a0853d1f75025e5548b2717a62f0c5e683a702410226b5d8098800f001c4d687570eaa40b2042d22b0251020e14695e881034084138900480fb0514080901080eb078c02980f680ab0244032400d801a108a026d009050640b201ac035009a0e6c1f08005053e246c08f404d806a00c41f08067038a007409a883522aa53640f49209053e047a01acc37009a20dc01a915b2a4e30f2026c3e10356033c30387d8806b06ac41a9151284a01f461c402d806a008c28682eb0ba61e6cba282ab054a0ab403c93e70026182c01f80e90af2013404b8055005a1c5c3998f8b1f1a5aec94840558392068c0a481770e2e1ccc3b0404d81b20a9401a80230f360bac28680e900f205147ae402d96aa1a6c5a24023806a0aac1568123014e0b140168089009a06c41218245048e01540cc954301360bd405481b70046078440f8823102e20040404055824601341218089005a029c162803505560a941568075035a035c0838f52809b0ab415282ab006a029c1628089009a026c03a8353005a03a40cf86da809b02240168083014e0b1401a974505560a94156804d013e015403ad69b263a075437b850b290e02140cf8eaa80ab0ab415580352e8a048c04180a7005a015404482a5058a0294aab81f500ea5c8c94186d90dee142c0428ed2814b02bc38c80a4815f18d40db40a587420294057823e814b0f1c078409f824601541d085db260e46cc08480a5013e0d1436e82db286a06da04fc2c504cd0156162825f0bb60eac0c3872904ce382a026c089054a0ab40b3834d00aa05cc0268dc480ab550c0448083014e0e8409182ab00aa06dc05483c7062501560b38089005a020c05383a102460a9404f804d047e0f1c1598337274659ac3fe8805102208548bb80ef00a9027e05380830742048c01680ab04c620149d1880d227e4e840fd4089805a020c05383a1024600d415582ad032e090c04f8199013609fc0c981730156022204fc2ad01a900b605382c502460aac156809f032e02c40fc8175079a00b41a980b704e659ac0ab402d855a020c04f82ab032e029c05881f90246035c1e68243054a02e41d58257005a0ce47dc81928173065c09785d101560b2436640b182460ab4155809f032e090c04180a7074200d40cc809b04fe02dc0b985d101564e8c3e888c903120b4cb98409f814e020c09180352e8a0aac15282ad013e550c01f80b101361c6405c409b87ae059c15582a5055a026a05cc2c5068a0d3405b81e10e6e41fc8f78d7e816306fc0cc82f50ba20d4c9ce80b6813f0ab415580a703f206fc1628123006a5d1490487df22b6027a057c0ab22ee576caa240a7815e048c01a9309014d02be04181230556019c09e80fb038d029e15580b8810700d4ba2808303a1026e8b794d3043e1274a43859f24aa1bdcadd4083855600d4ba281b5073a0ab40c081bf02460a94162809b22ee20148aa8031014e482408a94d3056e020a053c2ad03020aac0da81bf058a0a94070827c8137029405591b3049500d601a809b0245020e78d9383270e4c7478e8f2904163a8201ac2ab010600d416c84d0806b029c03381230756059c04182ab054a0ab4b4b84f901b600d407483cd1ea63d7451d89df0dea02bc7b08211032d029e3cd801281370634041c2ab010606ac03381c5055a04ac0df809b054a036c053816707565a5c0748f52814f026c15580830356019c0e2839d055a04ac0df824305f2492c8bb408381360aac15282ad0f36020c06380a70176036cb1982ad155a0aac06380b30f360a948568ef702ba550c09b83d701a62f7ca43803f28da5da40808bbd02263c5a053c0b3054a0ab404280a7215a0574aa183d701a6521c01f95f702023aea053c2ab01361e6c04180c701660a9407480a7041a036c0a28f110dc61a02053c0b30136051451d40838bae020c053409b854a048c3cd809b15a6004e2eb8013014f4f9c0de409b82fe0aac152812d018e197c0914025804a026c5bc402587c2080c0678a9d004a192c5c440258406029c5ca87950a2e00940588b5e814f1db41f08203019e029a04dc2ab167e532c1528b4e812f0aac5968203016605dc042879b167e031404b944928da0d5c5b6837d067e049c85a4097972a080c5af81bf068a08643ff8807102e026c12792d31712029405585d3012e2a72062d745054a2e24b0f8b4e81635d045c840a7953a2e542e8839b078a45041f48b3f106a454492e829f169d006e1ec801a80d715cc23981fe80cb019403580b300df01ac1ab806502b205943cd860b04f218f433f879b0c161ca437a879b046101ae032816500de01ac05385e10a060caa053c06f00d60124049807102b2059404381ed014d01ae0b2806500de01ac27287950bc2182c97886f503c501ae037806b029603b4032815902ca057c087834f018a06bc05840c582be0594076814b00d6043c1a7806f00ca056410980b1810e4bc43a280a680df01ac0a580ed00ca05640b2815f0666) (ReplayFast.packedGroup 6 0x22e00280650156014401d936d01e500e603280052a2a030c01c808b012712a481b408b8306025a026c00500ea011402d80ab00a2000404592ab0099022e06980ab0ada4ae40f1407580b6001403680710116000407d81e2808b00140328093008a05ac03a856b2556001a065c75f200d01d637a8065011e001403a4093803a024a060c2f30ef5016e02d80c100ca3fc202dc1e7018240543af81e7000a030402490f100b63e940a980df01a611fc93e810280b702ac00280c103ce43c40248065021222d4065805b02071d6c87a40c1809201c4a89409d8182031c04e80dc81f715cc33780ab049903e607c820701e903e607c822f0342430207cd0cb044e439a07ac023048209ac85e4097812e2f945e380f517bd03de00280e08013192400440f5877e134a079c005114503c600286ed00b102861a7816302aa04940af80d504de002405040efa00e404c112901e81130cbc04484368047008c86490bf046a4352011c02321ca08ac8834023844a0994878400b8016008a01cc039004503b68e2802281cb4c5c01140e18dce008a031c06300450136026802280d701ac01140b38166008a06fc8b300450326064802281bb4c4c01140dba81a008a06cc0f5004503560ff80228013002401140d3852e008a068c285004501e603c8022819f033c01140cd8a06008a065c38f004503163da80228187041401140bbaa0e008a05cd47f004502de9ea8022816b183401140b1a486008a055c5e1004502a62fa80228147164c01140838f2a008a039c5e30045019e3cd802280bb143401140598c16008a02bc609004501463028022808f180401140418bf6008a01dc5d5004500ae2e98022805300a48088227200900a611781a120050096399802480434ff401140138d6e0f6429681d703b258ea005c147000200742c887950dc2011c059801301ea0cb439f873d0e620e1c9ea80c9085605bca8a828501d216942de808b033a0abc0f28057001609d4136801f0cb204a43868713077a060c14a93932c862cc2005c001028e16440b7808b2a2a0cb439f873d03ca028c0058695057e00841478326804301740098001028e5a04010805102d9008600085912bea228a009c14700021644015400180261bdc0004013828e0084011858f00264f9c145806302de0164039873f2d3e4772010c1470052008a000c001028a40aa000c001000b163c0114001828e0004002816f06a60164a3f8020806b097411781a11dcd00160a381110066000401680051fe63fd41178ff08003051c000820f00670d540324001828e4754000832d06a61b5c29781ff02d20284019879d0f7a08ca000c001028e159c2b086f3005e00d40b7816906a63f8425e84cd0f6a008201ac0350076399c1108d3c807709741038d44806b02a46a040338066008c01a87288067008c3ca802300760d3c0198728807700ec2c7929a8077163c0a38278806b01cc0d740338baa4f9a014c58f04f100961e2914b2845008e011802180ce00ec0148067007603cc01a8021000a009401981f7022e037caf48ed90fa20db48a6403380ce00ec0798021000a0b741f18835106e45443e9925d03e5009600282dd0376450c020402181060094151813f00ce00ec0798035078a008400283e3106a20dc41d91510fa6201c40b88012ba6061414f86bb016202ac019942281630704a9a81c6815757a409c81a50156136a019c7310e1a00cc36b81df016254d407281c102721d3416982168163069438e81c680430f1401a817303d604ecb7596ff2c5220d441b915103661f4c8ad94230f221bf401040838546019c01d8035037607dcaf487d5103200d40fb80670376044c079800501be0b6c14f80d0804b019c01d80f3006a001404183c507c620d441b91550fa6560401295e903b9020e0dd81f70106074a057c0af2009005600a90c91dd2092485e40158162005411690e481633bc41138ef8815f3af41169010815b3ae411c90028153398c1048e74814f3ae41328ec0814b09a480440398bc24aa401c88b281431bcc017409f8de6039a040c0811d79025675f82411d7501ce033858f028e0d3c109816e809b09ec2ff8287009901662cf85a100b1009e01380732012089480a407384ca08d48014059864215b201ac029005a0544033813d018604d40f8883522aa53641404031a142424c115909a804f4044802822b2041008633186c922e253fcaa2851c803b00b4287806700760084285850f004e0ccc03983eb0a1e142c0108059006201cc03384f3106a20ec8aa87c12b0207a41ee803501f20334065801c806b0a7c17c4031828604ac03984f300620b8c01a40598a1e142c010802700e6019c04f812f027a016408d80951b5620d202cc50f0042019c285802700e6027c050829f00b1027e033833301e6586a039c06709e6063c0e68151013e02b414f8030804f143c285802700e60734056815080e7143c285802705c600d4287850b0042009c03382cb015a0be409e834101e60f141f18835239659a414f811a804f143c03380210a16009c04f8073025602840cb409f835202840e640738a1e019c2858021004e040c1a0810a804f143c03380210a1613cc013829f006205440a1813d02363a8cacb80948063019c01881cd03760bf42e781308063019c07980730f8203e416e8031106e1f4c10080db023d))) (q (ReplayFast.packedGroup 6 0x3c5bf8b7900be1c5c34882b5021234c45ac83331672000c00d400f800a02cc00480cf00022a5c015801d001d003600486530019003e35d80eb16b2072c5bc400d800e002400686df0002001405980cf152e54d45bc400d800200140598009019e002c54b8b3900422dfc9fc88db29262de2005c6df0011001e0028007000a02cc00480cf0016509439980252c8a238ca41839901ae20fc56d95ff006d002e00280b30012033c00085b7004900060048001016e0462003c08300f1001600780050dea00240008005000e21ac02e836125e21ccc12c912321b209c4781400980020022003c0010012078c002805d0002001c024842105ca02fa003c001000e00260168086800f0964080805121e10016003800f00ce000402c8005013e021c037803302b208f43a2800a800b000433892f10002003c02c8005005e00441b04007805a001c004800100190026000800f010e002405f400b829e026c11a820701150026003800f0012039c024800103d9002600780e0800f001c000800f0372008c11d8014800f0514000800f00b2020c0038009001605ac036801308f20222009c00f0051002e02c947500e200e2004c015005e05bc03d88c0800f003c0039353213e003c026400782e2012445a4005801e00040028009008a008c03a929f016205e4ab0805904b2040487286e1000d002600280e101cd001e12c821a800b000403b80052e46478a002c00100ee019435f80cd057a21ac33892f1241605a49a98650800302ac00280cd000e0004004841d04de002400381db03fa0014328400980121bdc0058005000e09ea005c6f50013001c0028009001600548f5934b01b2001c00080050156034c06a804b02de5a7c1ac92b88017001c0048005255600d2004c005005e005c0114007803a028c0648013000e05c40b780090ad6002c0178053248e0262005c0a3003a0382004c0e7091a014c0044007803a028c0698059011e001c21380df028e1bcc0054017884e001a009c0c9003a028c02a801701aa006405b801304de00bc2cb8424803300740518055002e018c02c80a101a602ac05c85a50192034406c8019003e4df200cd0572d1e021200bc0c9003a01540518013005e039c2b580170636491c328401780aa007406480a3002600bc073856b02821944923968f20ad004e00e80f680231bb4062400f8022028c002800f017602448f18671003200c430e8017012a02a4020805d0125003e008800f0106011c01f400f8026028c0138dfb001d009e00880a3004e5b640ed80e5007d009e00880a30056020403e40138022028c0098069015d00460028011053201740468013808e028c37a80bc802300ec00980050146004496e82e52442009a008c04f002600440028165005a021c39990a7007a49fc0f38056807b028c0028165005a021c39980770532056c7e081611f4e03fc85384a321a2016c01e86e5223a1354b5d92770552010c04e405786fe444a027c08d0026028c02792dd004f1bcc013404f800a00b408e4013802600ee05181448027028c002802d010e0a6408090ee80230014051803b0106015c14c804f09d2051400880ed0dd2009a008c0830076028c02b804f09d201cc2d7800505320594016808702b600443a2806b04761ba407e80e480230a6401080830076004419680e325ce088c8e1968f055e4bbc009401180c21a9c0084061918a4c04114869701b50046008969100c101f602e803f8062001401f80a300f900c60518005012219c40184081809e015a018c0810062029a04acde71ba208ac1388dd7053234aa018c08104120292008c011006101a6056822504d23aea008c011044a099484e4011a12e08d4848400f80ba01040548005083a107c30b8615001e0044250851f00d1024e2508068801b478c00684308123001405d91e3001b184c0064019a3c610c400c96ca811b1204195408b8e6643da033c06700b101d6015936480d301a42dd406b8e66016a032c9e923c50186030806504ca089487d4065a18608d486e4061a2220654875405ba1da444c11590d080a302541108255202500e60a283fb02020964872403581ee008e07c8022802b005401a801500723bac1128ef2809b5bc40f3805302e100a601480ee808b1bcc37a80588073005411c8269217d002e055805101a6122c05a826f0ad9001e0558005019a001c0058091011a107a003c039001601140488237000a4e5400340458072002c048800503c500e611d800b800a019402d8075008a002c3418039009a0994a3a80f502d615ac003404d800a1a0c245842d011e02ac028803b0b4a016406c8065000a001c451856b238e1ca4956816b0caa0bcc02680fa8073002c02d8065000a032c7f7400b80b6002c01c9008809b0014032816b0cfa0184ad8403980ea011407b400b80ea011402d804d01ee001402c8065091610b401c802d00d65d34005809301864da40454093800a02ac028803b01a203c406e80d900ca03a40498ff71ec2025c1a382a081274084078809280d70014032848b00d64da4079408b9fee40b43ae903880d70014032816b0ad6026432a829f255d00e6810800500b20194016848b085a023c05580510076169406880f101ba034c06c803902a601ac045873d01f656c40818659018207bc3944103838607640e740fb8d2e002c0f782d10251) (q (ReplayFast.packedGroup 1 0x33c14484f9001201fc0c6829f1695002600280b3019e00740418021018e3d12001c007001a0f440008005016600240678a970e660f3c1e58b4b16ce) (ReplayFast.packedGroup 0 0x280b30002001c005800316ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36534 : (runProg 6 (evenMask 217) (s36534,get4 s36534 0) p36534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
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
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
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
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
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
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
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
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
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
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s36534 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3512,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z3 1)⟩,⟨Z991,Z4464,Z991,Z991⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5429,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,Z6360,Z2478,Z2478⟩⟩,⟨⟨(R u8 Z147 8),Z3722,Z7586,(R u8 Z147 8)⟩,⟨Z1148,Z4676,Z1148,Z1148⟩,⟨Z1859,Z5557,Z1859,Z1859⟩,⟨Z2626,(R Z6652 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),Z4147,Z7792,(R u65 Z434 65)⟩,⟨Z1359,Z5146,Z1359,Z1359⟩,⟨Z2041,Z5745,Z2041,Z2041⟩,⟨(R Z2916 u61 61),Z6863,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4286 u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1491 93),Z5268,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2248 60),Z6128,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3206,Z7150,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,(R (R Z7462 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u88 Z1020 88),Z4515,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1761,Z5454,Z1761,Z1761⟩,⟨(R u113 Z2513 113),Z6436,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,Z7706,(R u65 Z233 65)⟩,⟨(R u88 Z1232 88),Z5068,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z1920 u103 103),Z5602,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2744,(R (R Z6716 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R u76 Z496 76),Z4172,Z7820,(R u76 Z496 76)⟩,⟨Z1396,Z5194,Z1396,Z1396⟩,⟨Z2140,Z5874,Z2140,Z2140⟩,⟨Z2979,(R (R Z6936 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R Z750 u47 47),Z4331,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u29 Z1507 29),Z5317,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2314 109),Z6212,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3319,(R (R Z7200 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z61,Z3620,(R (R Z7481 u16 16) u80 80),Z61⟩,⟨Z1042,Z4548,Z1042,Z1042⟩,⟨Z1821,(R Z5489 u106 106),Z1821,Z1821⟩,⟨(R u49 Z2531 49),Z6538,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3861,Z7735,(R Z294 u72 72)⟩,⟨(R u93 Z1293 93),Z5093,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1960,Z5653,Z1960,Z1960⟩,⟨Z2778,(R (R Z6787 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u76 Z545 76),Z4209,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1424,Z5216,Z1424,Z1424⟩,⟨Z2199,Z6002,Z2199,Z2199⟩,⟨(R (R Z3046 u124 124) u127 127),Z7011,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z900,Z4373,Z900,Z900⟩,⟨(R u29 Z1555 29),Z5347,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),Z6288,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3395,Z7375,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3679,Z7529,(R u1 Z99 1)⟩,⟨Z1114,Z4599,Z1114,Z1114⟩,⟨Z1837,Z5526,Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R Z6600 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z343,Z3885,(R Z7762 u64 64),Z343⟩,⟨Z1342,Z5118,Z1342,Z1342⟩,⟨(R u39 Z1983 39),Z5696,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6830,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R u76 Z606 76),Z4236,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1469 29),Z5241,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2229,Z6064,Z2229,Z2229⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7076 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z941,Z4426,Z941,Z941⟩,⟨Z1606,Z5384,Z1606,Z1606⟩,⟨(R u109 Z2409 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3463,(R (R Z7414 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3530,(R (R Z7447 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z998,(R Z4487 u106 106),Z998,Z998⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5434,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2485 u80 80),Z6388,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u76 Z175 76),Z3738,Z7620,(R u76 Z175 76)⟩,⟨(R Z1171 u24 24),Z4702,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1864,Z5572,Z1864,Z1864⟩,⟨(R Z2651 u56 56),Z6668,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z459,Z4152,Z7800,Z459⟩,⟨Z1369,Z5152,Z1369,Z1369⟩,⟨Z2067,(R Z5769 u106 106),Z2067,Z2067⟩,⟨(R u113 Z2933 113),(R Z6873 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z696,Z4295,Z696,Z696⟩,⟨(R u93 Z1495 93),(R Z5278 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 Z2256 60),Z6148,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u63 Z3229 63),Z7170,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R (R Z7466 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z1025,Z4520,Z1025,Z1025⟩,⟨(R u39 Z1770 39),Z5459,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2517 113),Z6496,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3793,(R Z7711 u64 64),(R u8 Z259 8)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5077,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1936,(R Z5610 u106 106),Z1936,Z1936⟩,⟨(R Z2756 u56 56),Z6742,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z510 u106 106),Z4190,Z7830,(R Z510 u106 106)⟩,⟨Z1408,Z5198,Z1408,Z1408⟩,⟨Z2152,Z5968,Z2152,Z2152⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z6940 u16 16) u80 80),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4342 u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1527 93),Z5325,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),Z6228,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3331,Z7276,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R (R Z7486 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1065,(R Z4564 u106 106),Z1065,Z1065⟩,⟨Z1825,Z5501,Z1825,Z1825⟩,⟨(R u113 Z2551 113),Z6552,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z298,Z3873,Z7741,Z298⟩,⟨Z1310,Z5100,Z1310,Z1310⟩,⟨Z1966,Z5658,Z1966,Z1966⟩,⟨(R u63 (R u39 Z2801 39) 63),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z550,Z4215,Z550,Z550⟩,⟨(R Z1434 u12 12),Z5223,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R Z2210 u47 47),Z6012,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7030 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z907,Z4383,Z907,Z907⟩,⟨(R u29 Z1565 29),Z5358,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2335 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3417,Z7386,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,Z7536,(R u1 Z104 1)⟩,⟨(R Z1121 u24 24),Z4615,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1846,Z5533,Z1846,Z1846⟩,⟨(R u49 Z2590 49),Z6608,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4124,Z7771,(R (R Z350 u72 72) u103 103)⟩,⟨Z1347,Z5125,Z1347,Z1347⟩,⟨(R u39 Z1996 39),Z5711,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6840,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4254,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1474 29),Z5248,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2233,Z6074,Z2233,Z2233⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7080 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z962,Z4432,Z962,Z962⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5398 u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2446,(R (R Z6328 u16 16) u80 80),Z2446,Z2446⟩,⟨Z3488,(R (R Z7420 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3538,(R (R Z7453 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z1005,Z4494,Z1005,Z1005⟩,⟨Z1730,Z5441,Z1730,Z1730⟩,⟨(R u49 Z2505 49),Z6406,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3758,Z7688,(R u76 Z187 76)⟩,⟨(R u88 Z1179 88),Z5058,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1868,Z5588,Z1868,Z1868⟩,⟨(R u49 Z2682 49),(R Z6688 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z476,(R Z4162 u106 106),Z7805,Z476⟩,⟨Z1380,Z5160,Z1380,Z1380⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5800 u106 106),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u60 Z2949 60),Z6893,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z719 u80 80),Z4314,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5292 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u76 Z2277 76),Z6160,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7189 u16 16) u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R (R Z7471 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z1029,Z4530,Z1029,Z1029⟩,⟨(R Z1812 u103 103),Z5467,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2523 49),Z6510,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z267,Z3813,Z7720,Z267⟩,⟨Z1254,Z5082,Z1254,Z1254⟩,⟨Z1943,Z5619,Z1943,Z1943⟩,⟨(R u120 Z2762 120),Z6770,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z535 u12 12),Z4199,(R Z7841 u64 64),(R Z535 u12 12)⟩,⟨Z1412,Z5206,Z1412,Z1412⟩,⟨Z2159,Z5978,Z2159,Z2159⟩,⟨Z2999,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4348,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1532 93),Z5331,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2322 109),Z6244,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3337,(R (R Z7301 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3647,Z7495,(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z4572,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1829,(R Z5514 u106 106),Z1829,Z1829⟩,⟨(R u113 Z2555 113),(R Z6568 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3877,Z7746,(R u8 Z303 8)⟩,⟨Z1323,Z5105,Z1323,Z1323⟩,⟨Z1971,Z5666,Z1971,Z1971⟩,⟨(R u120 Z2817 120),Z6803,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z564,(R Z4226 u106 106),Z564,Z564⟩,⟨Z1444,Z5229,Z1444,Z1444⟩,⟨(R Z2215 u47 47),(R Z6028 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u60 Z3056 60),Z7066,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z926,Z4399,Z926,Z926⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5368,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2339 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3451,(R (R Z7402 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,Z7553,(R u65 Z118 65)⟩,⟨Z1131,(R Z4652 u106 106),Z1131,Z1131⟩,⟨Z1850,Z5540,Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z6624,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4132,Z7776,(R u8 Z357 8)⟩,⟨Z1351,Z5132,Z1351,Z1351⟩,⟨(R (R u39 Z2003 39) u47 47),Z5719,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u120 Z2883 120),Z6848,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4266,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5253,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2238,Z6088,Z2238,Z2238⟩,⟨(R (R Z3180 u61 61) u64 64),Z7096,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z979,(R Z4444 u106 106),Z979,Z979⟩,⟨(R u88 Z1641 88),Z5418,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z6340 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3495,(R (R Z7435 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R (R Z7458 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z1015 u24 24),Z4507,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1737,(R Z5447 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2509 113),Z6424,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,Z7694,(R u65 Z221 65)⟩,⟨Z1186,Z5063,Z1186,Z1186⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5596,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2714 113),Z6701,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4167,(R Z7811 u64 64),(R Z483 u12 12)⟩,⟨Z1388,Z5178,Z1388,Z1388⟩,⟨(R u45 Z2090 45),(R Z5838 u106 106),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u60 Z2959 60),Z6914,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z724,Z4322,Z724,Z724⟩,⟨(R u29 Z1503 29),Z5301,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2299 45),Z6184,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3306,(R (R Z7195 u16 16) u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R (R Z7476 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u88 Z1033 88),Z4535,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1817 u103 103),Z5475,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2527 49),Z6524,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z290,Z3830,(R Z7731 u64 64),Z290⟩,⟨(R u93 Z1281 93),Z5089,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1949,(R Z5633 u106 106),Z1949,Z1949⟩,⟨(R u120 Z2773 120),(R (R Z6783 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u76 Z541 76),Z4204,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u60 Z1417 60),Z5211,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2189,Z5992,Z2189,Z2189⟩,⟨(R u63 Z3012 63),Z6999,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4362,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1536 93),Z5341,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2326 109),Z6268,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3352,Z7323,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3672,Z7519,(R u1 Z89 1)⟩,⟨Z1095,(R Z4593 u106 106),Z1095,Z1095⟩,⟨Z1833,Z5521,Z1833,Z1833⟩,⟨Z2574,Z6584,Z2574,Z2574⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3881,Z7752,(R u39 (R u8 Z309 8) 39)⟩,⟨Z1330,Z5110,Z1330,Z1330⟩,⟨Z1975,Z5675,Z1975,Z1975⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6812,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u76 Z599 76),Z4231,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1453 76),Z5236,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2221,(R (R Z6044 u16 16) u80 80),Z2221,Z2221⟩,⟨(R u60 Z3066 60),(R (R Z7072 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z932,Z4414,Z932,Z932⟩,⟨(R u93 Z1590 93),Z5376,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2363 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3456,(R (R Z7408 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,Z7564,(R u65 Z128 65)⟩,⟨(R u88 Z1135 88),(R Z4666 u106 106),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1854,Z5549,Z1854,Z1854⟩,⟨(R u113 Z2614 113),Z6636,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4138,(R Z7781 u64 64),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1355,Z5139,Z1355,Z1355⟩,⟨(R u39 (R u8 Z2034 8) 39),(R Z5733 u106 106),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u120 Z2887 120),Z6856,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4275,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),(R Z5261 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2242,(R Z6100 u64 64),Z2242,Z2242⟩,⟨Z3195,Z7126,Z3195,Z3195⟩⟩,⟨⟨Z985,Z4451,Z985,Z985⟩,⟨(R Z1655 u80 80),Z5422,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2469,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2469,Z2469⟩,⟨Z3505,(R (R Z7439 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,(R (R Z7444 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z992,Z4470,Z992,Z992⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5431,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2482,Z6366,Z2482,Z2482⟩⟩,⟨⟨(R u8 Z154 8),Z3733,(R Z7587 u64 64),(R u8 Z154 8)⟩,⟨Z1161,Z4686,Z1161,Z1161⟩,⟨Z1860,(R Z5566 u106 106),Z1860,Z1860⟩,⟨Z2628,Z6656,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),Z4148,Z7794,(R u65 Z440 65)⟩,⟨Z1360,Z5148,Z1360,Z1360⟩,⟨(R u8 Z2043 8),(R Z5754 u106 106),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u113 Z2921 113),Z6867,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4288 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5270 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2250 60),Z6132,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3207,(R Z7151 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3577,(R (R Z7463 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u88 Z1021 88),Z4516,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1762 u106 106),Z5455,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2514 113),Z6440,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z244,Z3769,Z7707,Z244⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5071,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1924,Z5603,Z1924,Z1924⟩,⟨Z2753,Z6732,Z2753,Z2753⟩⟩,⟨⟨(R u76 Z497 76),Z4182,Z7821,(R u76 Z497 76)⟩,⟨Z1401,Z5195,Z1401,Z1401⟩,⟨Z2145,Z5956,Z2145,Z2145⟩,⟨Z2990,(R (R Z6937 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R Z771 u80 80),Z4332,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1508 29),Z5318,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2315 109),Z6216,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3320,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z4555,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,(R Z5492 u106 106),Z1822,Z1822⟩,⟨(R u49 Z2532 49),Z6540,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3864,Z7738,(R Z295 u72 72)⟩,⟨Z1304,(R Z5095 u106 106),Z1304,Z1304⟩,⟨Z1961,Z5654,Z1961,Z1961⟩,⟨Z2780,(R (R Z6788 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u76 Z546 76),Z4210,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u60 Z1426 60),Z5217,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2203,Z6004,Z2203,Z2203⟩,⟨(R (R Z3047 u124 124) u127 127),Z7013,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z901,Z4374,Z901,Z901⟩,⟨(R u29 Z1556 29),Z5352,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2332 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3397,Z7377,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,Z7532,(R u1 Z100 1)⟩,⟨(R Z1116 u24 24),Z4602,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1838,Z5527,Z1838,Z1838⟩,⟨(R u49 Z2586 49),Z6602,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3886,(R Z7767 u64 64),(R Z347 u72 72)⟩,⟨Z1343,(R Z5120 u106 106),Z1343,Z1343⟩,⟨(R u39 Z1984 39),Z5700,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6833,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u76 Z607 76),Z4246,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1470 29),Z5242,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2230,Z6068,Z2230,Z2230⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7077 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z958,Z4427,Z958,Z958⟩,⟨(R (R Z1627 u16 16) u24 24),Z5385,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2412 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3464,(R (R Z7415 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R (R Z7450 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z999,Z4490,Z999,Z999⟩,⟨Z1712,(R Z5436 u106 106),Z1712,Z1712⟩,⟨(R Z2486 u80 80),Z6389,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u76 Z176 76),Z3739,(R Z7622 u64 64),(R u76 Z176 76)⟩,⟨(R Z1172 u24 24),Z4703,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1865,Z5575,Z1865,Z1865⟩,⟨(R u120 Z2660 120),(R Z6672 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z465,Z4154,Z7801,Z465⟩,⟨Z1370,Z5155,Z1370,Z1370⟩,⟨(R u120 Z2068 120),(R Z5772 u106 106),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2942,(R (R Z6886 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z714,Z4296,Z714,Z714⟩,⟨(R u93 Z1496 93),Z5279,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2259 60),Z6152,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7171 u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3593,(R (R (R Z7467 u16 16) u64 64) u80 80),Z35⟩,⟨(R u88 Z1026 88),(R Z4526 u106 106),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1789,Z5462,Z1789,Z1789⟩,⟨(R u113 Z2518 113),Z6500,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3794,Z7712,(R u8 Z261 8)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5078,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1937,Z5612,Z1937,Z1937⟩,⟨(R Z2757 u56 56),(R Z6747 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z512,Z4194,(R Z7831 u64 64),Z512⟩,⟨Z1409,Z5199,Z1409,Z1409⟩,⟨Z2156,(R (R Z5970 u16 16) u80 80),Z2156,Z2156⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z6942 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z776,(R Z4343 u106 106),Z776,Z776⟩,⟨(R u93 Z1529 93),Z5327,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2319 109),(R Z6232 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3333,(R (R Z7294 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),Z4567,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1826,Z5510,Z1826,Z1826⟩,⟨(R u113 Z2552 113),Z6556,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3874,Z7742,(R Z299 u72 72)⟩,⟨Z1315,Z5102,Z1315,Z1315⟩,⟨Z1967,Z5661,Z1967,Z1967⟩,⟨(R u63 Z2802 63),Z6793,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z551,Z4216,Z551,Z551⟩,⟨Z1440,Z5224,Z1440,Z1440⟩,⟨(R Z2211 u47 47),Z6016,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R Z3051 u127 127),(R (R Z7053 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z908,Z4386,Z908,Z908⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5361,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2336 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3422,Z7395,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,Z7537,(R u65 Z115 65)⟩,⟨(R u88 Z1122 88),Z4616,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1847,(R Z5535 u106 106),Z1847,Z1847⟩,⟨(R u49 Z2591 49),Z6612,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4126,Z7773,(R (R Z351 u72 72) u103 103)⟩,⟨Z1348,Z5127,Z1348,Z1348⟩,⟨(R (R u39 Z1998 39) u47 47),Z5712,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u120 Z2880 120),Z6841,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4256,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1475 29),Z5249,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2235,Z6076,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z967,Z4434,Z967,Z967⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5401 u106 106),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z6332 u16 16) u80 80),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3489,(R (R Z7421 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,(R (R Z7454 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z1009,Z4495,Z1009,Z1009⟩,⟨Z1733,Z5443,Z1733,Z1733⟩,⟨(R u113 Z2506 113),Z6408,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3759,Z7689,(R Z190 u72 72)⟩,⟨(R u88 Z1180 88),Z5059,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1869,(R Z5591 u106 106),Z1869,Z1869⟩,⟨(R u49 Z2688 49),Z6692,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z478,(R Z4163 u106 106),Z7806,Z478⟩,⟨Z1382,(R Z5172 u106 106),Z1382,Z1382⟩,⟨Z2083,Z5802,Z2083,Z2083⟩,⟨(R u60 Z2950 60),Z6897,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4318,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1500,(R Z5293 u106 106),Z1500,Z1500⟩,⟨(R u76 Z2286 76),Z6164,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7191 u16 16) u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R (R Z7472 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z1030,Z4531,Z1030,Z1030⟩,⟨(R Z1813 u103 103),Z5468,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2524 49),Z6512,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z281,Z3816,Z7721,Z281⟩,⟨(R u29 Z1255 29),Z5083,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1945,Z5620,Z1945,Z1945⟩,⟨(R u120 Z2764 120),(R (R Z6779 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z536 u12 12),Z4200,(R Z7842 u64 64),(R Z536 u12 12)⟩,⟨Z1413,Z5208,Z1413,Z1413⟩,⟨Z2160,Z5980,Z2160,Z2160⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6948,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4350,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1533 93),(R Z5333 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2323 109),Z6252,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3339,(R (R Z7304 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,Z7498,(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),Z4582,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,Z5515,Z1830,Z1830⟩,⟨(R u113 Z2556 113),Z6572,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3878,(R Z7747 u64 64),(R u8 Z305 8)⟩,⟨Z1327,Z5106,Z1327,Z1327⟩,⟨Z1972,Z5667,Z1972,Z1972⟩,⟨(R u120 Z2820 120),(R Z6805 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4227 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1445 76),Z5230,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2217,Z6032,Z2217,Z2217⟩,⟨(R u60 Z3060 60),(R (R Z7068 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z927,Z4402,Z927,Z927⟩,⟨(R u93 Z1580 93),Z5371,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3452,(R (R Z7403 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3712,Z7554,(R u65 Z125 65)⟩,⟨(R u88 Z1132 88),(R Z4654 u106 106),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1851,Z5542,Z1851,Z1851⟩,⟨(R u113 Z2605 113),(R Z6628 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4134,Z7778,(R u8 Z360 8)⟩,⟨Z1352,Z5133,Z1352,Z1352⟩,⟨Z2030,Z5720,Z2030,Z2030⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6849,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4268,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),Z5256,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2239,Z6092,Z2239,Z2239⟩,⟨(R (R Z3181 u61 61) u64 64),Z7099,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z980,Z4446,Z980,Z980⟩,⟨(R u88 Z1643 88),Z5419,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6341 u16 16) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3498,(R (R Z7436 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R (R Z7459 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u88 Z1016 88),Z4508,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1750,Z5448,Z1750,Z1750⟩,⟨(R u113 Z2510 113),Z6426,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,Z7697,(R u65 Z226 65)⟩,⟨Z1200,Z5064,Z1200,Z1200⟩,⟨(R u109 Z1905 109),Z5598,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),Z6704,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z486 76),Z4168,(R Z7814 u64 64),(R u76 Z486 76)⟩,⟨Z1391,Z5181,Z1391,Z1391⟩,⟨(R u109 Z2121 109),(R Z5841 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2961 60),(R (R Z6932 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4324,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u29 Z1504 29),Z5305,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2306 45),Z6192,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u120 Z3310 120),(R (R Z7196 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R (R Z7477 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u88 Z1034 88),Z4536,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1818,Z5476,Z1818,Z1818⟩,⟨(R u49 Z2528 49),Z6528,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z291,Z3841,(R Z7732 u64 64),Z291⟩,⟨(R u93 Z1286 93),Z5090,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1954,(R Z5636 u106 106),Z1954,Z1954⟩,⟨(R u120 Z2774 120),(R (R Z6784 u16 16) u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u76 Z542 76),Z4206,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1418,Z5212,Z1418,Z1418⟩,⟨Z2191,Z5996,Z2191,Z2191⟩,⟨(R u63 Z3018 63),(R Z7000 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4363,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1552,Z5342,Z1552,Z1552⟩,⟨(R u109 Z2328 109),Z6272,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3357,Z7362,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3674,Z7520,(R u1 Z90 1)⟩,⟨Z1101,(R Z4594 u106 106),Z1101,Z1101⟩,⟨Z1834,Z5522,Z1834,Z1834⟩,⟨Z2575,Z6588,Z2575,Z2575⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3882,(R Z7753 u64 64),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1333,Z5113,Z1333,Z1333⟩,⟨Z1976,(R Z5688 u106 106),Z1976,Z1976⟩,⟨(R u120 Z2871 120),Z6815,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u76 Z600 76),Z4232,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u76 Z1456 76),Z5237,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2223,Z6052,Z2223,Z2223⟩,⟨(R u60 Z3067 60),(R (R Z7073 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z933,Z4415,Z933,Z933⟩,⟨(R u93 Z1591 93),Z5377,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2364 109),(R (R Z6317 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3458,(R (R Z7409 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,Z7580,(R u65 Z129 65)⟩,⟨(R u88 Z1137 88),(R Z4667 u106 106),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1855,(R Z5552 u106 106),Z1855,Z1855⟩,⟨(R u113 Z2615 113),Z6640,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4142,Z7784,(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1356,(R Z5141 u106 106),Z1356,Z1356⟩,⟨(R u39 Z2035 39),(R Z5736 u106 106),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2893,Z6857,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4276,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),Z5262,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2243,(R (R Z6110 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3197,Z7130,Z3197,Z3197⟩⟩,⟨⟨Z986,Z4452,Z986,Z986⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5424 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2472,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2472,Z2472⟩,⟨Z3506,(R (R Z7440 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3527,(R (R Z7445 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z993,Z4471,Z993,Z993⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5432,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2483 u80 80),Z6368,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u8 Z160 8),Z3735,Z7589,(R u8 Z160 8)⟩,⟨Z1167,Z4687,Z1167,Z1167⟩,⟨Z1862,(R Z5567 u106 106),Z1862,Z1862⟩,⟨(R u60 Z2637 60),Z6660,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4150,(R Z7795 u64 64),(R u65 Z447 65)⟩,⟨Z1362,(R Z5150 u106 106),Z1362,Z1362⟩,⟨(R u8 Z2045 8),Z5756,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u113 Z2927 113),(R Z6868 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4292,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),Z5272,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2253,Z6136,Z2253,Z2253⟩,⟨Z3208,Z7154,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,(R (R Z7464 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u88 Z1022 88),Z4518,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1763 u106 106),(R Z5457 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2515 113),Z6444,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3773,Z7709,Z247⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5073,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1925,Z5606,Z1925,Z1925⟩,⟨Z2754,(R (R Z6733 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u76 Z499 76),Z4183,(R Z7822 u64 64),(R u76 Z499 76)⟩,⟨Z1406,Z5196,Z1406,Z1406⟩,⟨Z2150,Z5960,Z2150,Z2150⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z6938 u16 16) u80 80),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4334,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1509 29),(R Z5320 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2316 109),Z6220,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3323,Z7258,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R (R Z7484 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u29 Z1056 29),Z4556,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1823,Z5494,Z1823,Z1823⟩,⟨(R u113 Z2549 113),Z6544,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3866,Z7739,(R Z296 u72 72)⟩,⟨Z1307,Z5096,Z1307,Z1307⟩,⟨Z1962,(R Z5656 u106 106),Z1962,Z1962⟩,⟨Z2785,(R (R Z6790 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u76 Z547 76),Z4211,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u60 Z1428 60),Z5220,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2205,Z6006,Z2205,Z2205⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7015 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z904,Z4378,Z904,Z904⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5353,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2333 45),(R (R Z6297 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3399,Z7380,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3682,Z7533,(R u1 Z102 1)⟩,⟨(R Z1118 u24 24),Z4603,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1839,Z5530,Z1839,Z1839⟩,⟨(R u49 Z2588 49),Z6604,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4122,Z7769,(R (R Z348 u72 72) u103 103)⟩,⟨Z1344,Z5121,Z1344,Z1344⟩,⟨(R u39 Z1987 39),Z5708,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2877 120),(R Z6838 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u76 Z611 76),Z4247,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1471 29),Z5245,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2231,Z6070,Z2231,Z2231⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7078 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z959,Z4430,Z959,Z959⟩,⟨(R (R Z1628 u24 24) u64 64),Z5388,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2421 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3465,(R (R Z7416 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3533,(R (R Z7451 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z1003,Z4491,Z1003,Z1003⟩,⟨Z1723,Z5437,Z1723,Z1723⟩,⟨(R Z2487 u80 80),Z6392,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u76 Z181 76),Z3741,Z7630,(R u76 Z181 76)⟩,⟨(R Z1173 u24 24),Z4704,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1866,Z5579,Z1866,Z1866⟩,⟨(R u120 Z2673 120),Z6676,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z466,Z4155,(R Z7802 u64 64),Z466⟩,⟨Z1374,(R Z5158 u106 106),Z1374,Z1374⟩,⟨(R u120 Z2070 120),(R Z5796 u106 106),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2946,Z6888,Z2946,Z2946⟩⟩,⟨⟨Z715,Z4306,Z715,Z715⟩,⟨(R u93 Z1497 93),Z5280,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2273,Z6154,Z2273,Z2273⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7172 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3594,(R (R Z7468 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u88 Z1027 88),(R Z4527 u106 106),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1799,Z5464,Z1799,Z1799⟩,⟨(R u113 Z2519 113),Z6504,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3799,Z7715,(R u8 Z262 8)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5079,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1940,Z5615,Z1940,Z1940⟩,⟨(R Z2758 u56 56),(R (R Z6749 u16 16) u80 80),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z531,Z4195,(R Z7832 u64 64),Z531⟩,⟨Z1410,(R Z5201 u106 106),Z1410,Z1410⟩,⟨Z2157,(R (R Z5972 u16 16) u80 80),Z2157,Z2157⟩,⟨(R Z2997 u106 106),(R (R Z6943 u16 16) u80 80),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4344 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1530 93),Z5329,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2320 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3334,(R (R Z7298 u16 16) u80 80),Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z4568,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,Z5511,Z1827,Z1827⟩,⟨(R u113 Z2553 113),Z6560,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3875,Z7743,Z300⟩,⟨Z1321,Z5103,Z1321,Z1321⟩,⟨Z1968,Z5663,Z1968,Z1968⟩,⟨(R u63 Z2805 63),Z6795,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z555,Z4218,Z555,Z555⟩,⟨Z1441,Z5225,Z1441,Z1441⟩,⟨(R Z2212 u47 47),Z6020,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u60 Z3054 60),Z7057,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z920,Z4387,Z920,Z920⟩,⟨(R u29 Z1567 29),Z5364,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2337 45),(R (R Z6308 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3424,(R (R Z7398 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3707,Z7548,(R u65 Z116 65)⟩,⟨(R u88 Z1124 88),(R Z4650 u106 106),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1848,Z5536,Z1848,Z1848⟩,⟨(R u113 Z2602 113),Z6616,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4130,Z7774,(R Z352 u103 103)⟩,⟨Z1349,Z5128,Z1349,Z1349⟩,⟨(R (R u39 Z1999 39) u47 47),Z5715,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6842,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R u76 Z615 76),Z4258,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1477 29),(R Z5251 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2236,Z6080,Z2236,Z2236⟩,⟨Z3158,Z7082,Z3158,Z3158⟩⟩,⟨⟨Z970,(R Z4442 u106 106),Z970,Z970⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5403,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z6336 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3491,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3543,(R (R Z7455 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z1010 u24 24),Z4496,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1735,Z5444,Z1735,Z1735⟩,⟨(R u113 Z2507 113),Z6412,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z194,Z3760,Z7690,Z194⟩,⟨(R u88 Z1181 88),Z5060,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1870,Z5592,Z1870,Z1870⟩,⟨(R u49 Z2694 49),Z6696,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z479,(R Z4164 u106 106),(R Z7807 u64 64),Z479⟩,⟨Z1383,(R Z5173 u106 106),Z1383,Z1383⟩,⟨(R u45 Z2084 45),Z5805,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2956,(R (R Z6902 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨(R Z721 u80 80),Z4319,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5296 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6168 u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u120 Z3304 120),(R (R Z7192 u16 16) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨Z1031,Z4532,Z1031,Z1031⟩,⟨(R Z1814 u103 103),Z5471,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2525 49),Z6516,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z282,Z3817,(R Z7722 u64 64),Z282⟩,⟨(R u29 Z1261 29),Z5086,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1946,Z5623,Z1946,Z1946⟩,⟨Z2769,(R (R Z6780 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R Z537 u12 12),Z4202,(R Z7852 u64 64),(R Z537 u12 12)⟩,⟨Z1414,Z5209,Z1414,Z1414⟩,⟨Z2161,Z5986,Z2161,Z2161⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6963,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4351,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1534 93),Z5335,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2324 109),Z6256,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3341,(R (R Z7305 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3652,(R Z7500 u64 64),(R u65 Z71 65)⟩,⟨(R u93 Z1088 93),Z4583,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1831,Z5516,Z1831,Z1831⟩,⟨(R u113 Z2557 113),Z6576,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3879,Z7748,(R u8 Z306 8)⟩,⟨Z1328,(R Z5108 u106 106),Z1328,Z1328⟩,⟨Z1973,Z5670,Z1973,Z1973⟩,⟨(R (R Z2839 u103 103) u127 127),Z6807,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4228 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1447 76),Z5233,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2218,Z6036,Z2218,Z2218⟩,⟨(R u60 Z3061 60),(R (R Z7069 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z930,Z4403,Z930,Z930⟩,⟨(R u93 Z1581 93),Z5373,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2358 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3454,(R (R Z7404 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R Z7556 u64 64),(R u65 Z126 65)⟩,⟨(R u88 Z1133 88),(R Z4655 u106 106),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1852,(R Z5544 u106 106),Z1852,Z1852⟩,⟨(R u113 Z2612 113),Z6630,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z366 8),Z4135,Z7779,(R u8 Z366 8)⟩,⟨Z1353,Z5136,Z1353,Z1353⟩,⟨(R u39 Z2031 39),Z5723,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6850,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4270,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),Z5258,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2240,Z6096,Z2240,Z2240⟩,⟨(R (R Z3182 u61 61) u64 64),Z7101,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z983,Z4448,Z983,Z983⟩,⟨(R u88 Z1647 88),Z5420,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2466,(R (R Z6342 u16 16) u80 80),Z2466,Z2466⟩,⟨Z3500,(R (R Z7437 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨Z1017,Z4513,Z1017,Z1017⟩,⟨(R Z1759 u106 106),Z5449,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2511 113),Z6428,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,Z7699,(R u65 Z227 65)⟩,⟨(R u88 Z1229 88),(R Z5066 u106 106),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 Z1906 109),Z5599,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,(R Z6708 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u76 Z488 76),Z4170,Z7815,(R u76 Z488 76)⟩,⟨Z1394,Z5185,Z1394,Z1394⟩,⟨(R u109 Z2122 109),(R Z5845 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2962 60),(R (R Z6933 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4326,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u29 Z1505 29),Z5315,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6204,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7198 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨Z1035,Z4546,Z1035,Z1035⟩,⟨Z1819,Z5479,Z1819,Z1819⟩,⟨(R u49 Z2529 49),(R Z6532 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z292,Z3854,Z7733,Z292⟩,⟨(R u93 Z1287 93),Z5091,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1956,Z5638,Z1956,Z1956⟩,⟨(R u120 Z2775 120),(R (R Z6785 u16 16) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u76 Z543 76),Z4207,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u60 Z1420 60),Z5213,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2197,Z5998,Z2197,Z2197⟩,⟨Z3041,Z7006,Z3041,Z3041⟩⟩,⟨⟨Z883,Z4364,Z883,Z883⟩,⟨Z1553,Z5343,Z1553,Z1553⟩,⟨Z2329,Z6280,Z2329,Z2329⟩,⟨Z3392,Z7364,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R Z7521 u64 64),(R u1 Z91 1)⟩,⟨Z1102,(R Z4595 u106 106),Z1102,Z1102⟩,⟨Z1835,Z5523,Z1835,Z1835⟩,⟨(R u49 Z2576 49),Z6592,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3883,Z7756,(R u39 Z320 39)⟩,⟨Z1335,Z5115,Z1335,Z1335⟩,⟨(R u39 Z1978 39),(R Z5691 u106 106),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z6817 u64 64),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u76 Z601 76),Z4234,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R Z1461 u124 124),Z5238,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2224,Z6060,Z2224,Z2224⟩,⟨(R u60 Z3068 60),(R (R Z7074 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z934,Z4422,Z934,Z934⟩,⟨(R u93 Z1593 93),Z5380,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2365 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3460,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,Z7582,(R u65 Z130 65)⟩,⟨Z1140,(R Z4668 u106 106),Z1140,Z1140⟩,⟨Z1856,Z5553,Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z6644,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4143,Z7785,(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1357,Z5142,Z1357,Z1357⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5738,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u49 Z2895 49),Z6858,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4278,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z5263,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2244,(R (R Z6112 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3202,Z7135,Z3202,Z3202⟩⟩,⟨⟨Z988,Z4462,Z988,Z988⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5425,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2473,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2473,Z2473⟩,⟨Z3508,(R (R Z7441 u16 16) u80 80),Z3508,Z3508⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3528,(R (R Z7446 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z997,Z4475,Z997,Z997⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5433,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2484 u80 80),Z6384,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z165 u12 12),Z3737,(R Z7611 u64 64),(R Z165 u12 12)⟩,⟨(R Z1169 u24 24),Z4688,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1863,(R Z5570 u106 106),Z1863,Z1863⟩,⟨(R u60 Z2648 60),Z6664,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z455,Z4151,Z7797,Z455⟩,⟨Z1368,Z5151,Z1368,Z1368⟩,⟨(R u8 Z2048 8),Z5759,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u113 Z2928 113),Z6871,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z695 u16 16),Z4294,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),Z5275,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2254 60),Z6140,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3209,(R Z7157 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R (R Z7465 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z1023,Z4519,Z1023,Z1023⟩,⟨Z1765,Z5458,Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R Z6448 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z255,Z3774,Z7710,Z255⟩,⟨(R u88 Z1238 88),Z5076,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1930,Z5608,Z1930,Z1930⟩,⟨(R Z2755 u56 56),Z6735,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z502,Z4184,(R Z7826 u64 64),Z502⟩,⟨Z1407,Z5197,Z1407,Z1407⟩,⟨Z2151,Z5964,Z2151,Z2151⟩,⟨(R Z2994 u124 124),(R (R Z6939 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4336,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1510 29),Z5322,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2317 109),Z6224,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3327,Z7270,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨(R u29 Z1057 29),(R Z4563 u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1824,Z5497,Z1824,Z1824⟩,⟨(R u113 Z2550 113),Z6548,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3868,(R Z7740 u64 64),(R Z297 u72 72)⟩,⟨Z1309,Z5097,Z1309,Z1309⟩,⟨Z1963,Z5657,Z1963,Z1963⟩,⟨Z2787,(R (R Z6791 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z548 76),Z4212,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u60 Z1431 60),Z5222,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2209,Z6008,Z2209,Z2209⟩,⟨(R Z3049 u124 124),(R Z7021 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z906,Z4379,Z906,Z906⟩,⟨(R u29 Z1564 29),Z5354,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2334 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3413,(R Z7382 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3684,Z7535,(R u1 Z103 1)⟩,⟨(R Z1119 u24 24),Z4604,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1845,Z5532,Z1845,Z1845⟩,⟨(R u49 Z2589 49),Z6606,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4123,Z7770,(R (R Z349 u72 72) u103 103)⟩,⟨Z1346,Z5122,Z1346,Z1346⟩,⟨(R u39 Z1989 39),(R Z5710 u106 106),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2878 120),Z6839,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4248,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1473 29),Z5247,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2232,Z6072,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7079 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z960,Z4431,Z960,Z960⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5397 u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2435,(R (R Z6326 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3467,(R (R Z7417 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨Z1004,Z4492,Z1004,Z1004⟩,⟨Z1727,Z5438,Z1727,Z1727⟩,⟨(R u49 Z2491 49),Z6396,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3756,(R Z7632 u64 64),(R u76 Z182 76)⟩,⟨(R u88 Z1175 88),Z5057,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1867,Z5587,Z1867,Z1867⟩,⟨(R Z2678 u124 124),Z6680,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z469,Z4156,Z7803,Z469⟩,⟨Z1378,Z5159,Z1378,Z1378⟩,⟨(R u120 Z2073 120),(R Z5797 u106 106),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u60 Z2947 60),Z6890,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4308,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1498 93),Z5283,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u76 Z2275 76),Z6156,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7188 u16 16) u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R (R Z7470 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u88 Z1028 88),(R Z4528 u106 106),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1800,(R Z5466 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2521 113),Z6508,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3811,Z7716,(R u8 Z263 8)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z5081 u106 106),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1941,(R Z5618 u106 106),Z1941,Z1941⟩,⟨(R Z2760 u56 56),Z6766,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z534 u12 12),Z4198,Z7840,(R Z534 u12 12)⟩,⟨Z1411,Z5203,Z1411,Z1411⟩,⟨Z2158,Z5976,Z2158,Z2158⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z6944 u16 16) u80 80),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4346,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),Z5330,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2321 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3335,(R (R Z7300 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,Z7490,(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z4571,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z5512,Z1828,Z1828⟩,⟨(R u113 Z2554 113),Z6564,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3876,Z7745,(R u8 Z302 8)⟩,⟨Z1322,Z5104,Z1322,Z1322⟩,⟨Z1969,(R Z5665 u106 106),Z1969,Z1969⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6800,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z557,Z4219,Z557,Z557⟩,⟨(R u76 Z1442 76),(R Z5228 u106 106),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2214 u47 47),Z6024,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u60 Z3055 60),Z7062,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z923,(R Z4395 u106 106),Z923,Z923⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5366 u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2338 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3427,(R (R Z7400 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,Z7550,(R u65 Z117 65)⟩,⟨(R u88 Z1125 88),(R Z4651 u106 106),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1849,Z5537,Z1849,Z1849⟩,⟨(R u113 Z2603 113),Z6620,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4131,(R Z7775 u64 64),(R u8 Z354 8)⟩,⟨Z1350,(R Z5131 u106 106),Z1350,Z1350⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z5718 u106 106),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u120 (R u88 Z2882 88) 120),(R Z6847 u64 64),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4262,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1480 29),Z5252,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2237,Z6084,Z2237,Z2237⟩,⟨(R (R Z3179 u61 61) u64 64),Z7084,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z971,(R Z4443 u106 106),Z971,Z971⟩,⟨(R u88 Z1637 88),Z5410,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6338 u16 16) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3493,(R (R Z7434 u16 16) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R (R Z7457 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z1011 u24 24),Z4506,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1736,Z5445,Z1736,Z1736⟩,⟨(R u113 Z2508 113),Z6416,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3761,Z7691,(R u1 Z200 1)⟩,⟨(R u88 Z1182 88),Z5062,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1871,Z5593,Z1871,Z1871⟩,⟨(R u113 Z2713 113),(R Z6700 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z480 u12 12),Z4166,Z7809,(R Z480 u12 12)⟩,⟨Z1386,(R Z5176 u106 106),Z1386,Z1386⟩,⟨(R u45 Z2089 45),Z5809,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z2958 60),Z6908,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z722,Z4320,Z722,Z722⟩,⟨(R u29 Z1502 29),Z5298,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2298 45),(R (R Z6176 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u120 Z3305 120),(R (R Z7194 u16 16) u80 80),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R (R Z7474 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u88 Z1032 88),Z4534,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1815,(R Z5474 u106 106),Z1815,Z1815⟩,⟨(R u49 Z2526 49),Z6520,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z283,Z3823,Z7730,Z283⟩,⟨(R u29 Z1267 29),Z5088,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1948,(R Z5632 u106 106),Z1948,Z1948⟩,⟨(R u120 Z2771 120),(R (R Z6782 u16 16) u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u76 Z539 76),Z4203,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1415,Z5210,Z1415,Z1415⟩,⟨Z2162,Z5988,Z2162,Z2162⟩,⟨(R u60 Z3009 60),Z6998,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4352,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1535 93),Z5338,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2325 109),Z6260,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3671,Z7516,Z88⟩,⟨Z1091,Z4584,Z1091,Z1091⟩,⟨Z1832,Z5519,Z1832,Z1832⟩,⟨(R u113 Z2558 113),Z6580,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3880,Z7750,(R u8 Z308 8)⟩,⟨Z1329,Z5109,Z1329,Z1329⟩,⟨Z1974,(R Z5673 u106 106),Z1974,Z1974⟩,⟨(R u120 Z2867 120),Z6809,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u76 Z595 76),Z4230,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u76 Z1451 76),Z5235,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2220,(R (R Z6042 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u60 Z3062 60),(R (R Z7071 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z931,Z4404,Z931,Z931⟩,⟨(R u93 Z1582 93),(R Z5375 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2359 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3455,(R (R Z7405 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3715,Z7562,(R u65 Z127 65)⟩,⟨(R u88 Z1134 88),(R Z4656 u106 106),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1853,Z5546,Z1853,Z1853⟩,⟨(R u113 Z2613 113),Z6632,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4136,Z7780,(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1354,Z5138,Z1354,Z1354⟩,⟨(R u39 Z2032 39),(R Z5732 u106 106),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z6855 u64 64),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4274,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z5259,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2241,(R Z6098 u64 64),Z2241,Z2241⟩,⟨(R Z3183 u61 61),Z7104,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z984,Z4450,Z984,Z984⟩,⟨(R u88 Z1650 88),Z5421,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2467,(R (R Z6344 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3503,(R (R Z7438 u16 16) u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,(R (R Z7461 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z1018,Z4514,Z1018,Z1018⟩,⟨(R Z1760 u106 106),Z5452,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2512 113),Z6432,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,Z7705,(R u65 Z232 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5067,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u109 Z1917 109),(R Z5601 u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2734,(R Z6712 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z491,Z4171,(R Z7816 u64 64),Z491⟩,⟨Z1395,Z5193,Z1395,Z1395⟩,⟨(R Z2133 u106 106),Z5855,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2965,(R (R Z6935 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4327,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u29 Z1506 29),Z5316,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),Z6208,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3318,(R (R Z7199 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R (R Z7480 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1039,Z4547,Z1039,Z1039⟩,⟨Z1820,(R Z5488 u106 106),Z1820,Z1820⟩,⟨(R u49 Z2530 49),Z6536,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z293,Z3860,Z7734,Z293⟩,⟨(R u93 Z1292 93),Z5092,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1957,Z5645,Z1957,Z1957⟩,⟨(R u120 Z2776 120),(R (R Z6786 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u76 Z544 76),Z4208,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u60 Z1422 60),(R Z5215 u106 106),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2198,Z6000,Z2198,Z2198⟩,⟨Z3045,Z7010,Z3045,Z3045⟩⟩,⟨⟨Z894,Z4370,Z894,Z894⟩,⟨(R u29 Z1554 29),Z5346,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2330 45),Z6284,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3393,Z7370,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3677,Z7525,(R u1 Z92 1)⟩,⟨Z1113,(R Z4596 u106 106),Z1113,Z1113⟩,⟨Z1836,(R Z5525 u106 106),Z1836,Z1836⟩,⟨(R u49 Z2578 49),Z6596,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z340,Z3884,(R Z7758 u64 64),Z340⟩,⟨Z1337,Z5117,Z1337,Z1337⟩,⟨(R u39 Z1980 39),Z5693,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2874 120),Z6829,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u76 Z605 76),Z4235,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1468 29),(R Z5240 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2225,Z6062,Z2225,Z2225⟩,⟨(R u60 Z3072 60),(R (R Z7075 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z936,Z4424,Z936,Z936⟩,⟨(R Z1604 u127 127),(R Z5383 u106 106),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2381 u106 106),(R (R Z6320 u16 16) u80 80),(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3462,(R (R Z7412 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3721,Z7585,Z141⟩,⟨Z1146,Z4675,Z1146,Z1146⟩,⟨Z1857,Z5554,Z1857,Z1857⟩,⟨(R u113 Z2617 113),Z6648,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4146,(R Z7786 u64 64),(R u1 Z408 1)⟩,⟨Z1358,Z5143,Z1358,Z1358⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5741,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u49 Z2908 49),(R Z6862 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z671,Z4280,Z671,Z671⟩,⟨(R u93 Z1490 93),Z5266,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2245 60),Z6120,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3205,Z7138,Z3205,Z3205⟩⟩,⟨⟨Z989,Z4463,Z989,Z989⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5426,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2475,Z6352,Z2475,Z2475⟩,⟨Z3509,(R (R Z7442 u16 16) u80 80),Z3509,Z3509⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36534 ok36534)
