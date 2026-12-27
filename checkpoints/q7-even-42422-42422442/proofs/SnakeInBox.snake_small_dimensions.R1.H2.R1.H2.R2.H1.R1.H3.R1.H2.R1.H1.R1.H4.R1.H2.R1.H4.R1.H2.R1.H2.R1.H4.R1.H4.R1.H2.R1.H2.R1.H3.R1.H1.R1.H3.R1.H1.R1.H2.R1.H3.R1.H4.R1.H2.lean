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
private def s27597 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 7583703087) (lf 117659958689846) (lf 7583703087) (lf 7583703087)) (node (lf 1062970472298791108) (lf 698139315498287116) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1144046262788374702) (lf 15838855276) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 11476770955) (lf 1116987276527599660) (lf 11476770955) (lf 11476770955)) (node (lf 135802505339063) (lf 7896107278036934131756) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568553853078) (lf 1130500274633703462) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298276040563618513076) (lf 8781587028970692018232) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 963870385950048390) (lf 1144019866924638272) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074925) (lf 8264961099116549947444) (lf 4094074925) (lf 4094074925)) (node (lf 15101305041) (lf 1130533264412213352) (lf 15101305041) (lf 15101305041)) (lf 114852565098911132447113276)) (node (node (lf 1400875) (lf 6641602571436743295004) (lf 1400875) (lf 1400875)) (node (lf 14295801989) (lf 9150593976835685220424) (lf 14295801989) (lf 14295801989)) (node (lf 1908841) (lf 130851011411976) (lf 1908841) (lf 1908841)) (lf 3506491))) (node (node (node (lf 1597587) (lf 954848888547205148) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 123158724870216) (lf 3691421747) (lf 3691421747)) (node (lf 7584096337) (lf 90170356514852) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107217) (lf 127553281785876) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 95667109314694) (lf 1135014320159031342) (lf 95667109314694) (lf 95667109314694)) (node (lf 1515577) (lf 9150666019036560490540) (lf 1515577) (lf 1515577)) (node (lf 8120967241) (lf 1130512369932877872) (lf 8120967241) (lf 8120967241)) (node (lf 140204444672183) (lf 134153572876356) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1279055281468375052) (lf 1008922877850550356) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1564735) (lf 9298122882434240004148) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 5534653800828964536328) (lf 1925283) (lf 1925283)) (lf 3293443)) (node (node (lf 59926672416781) (lf 9150404801462079504412) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259987013) (lf 9372026969911710318676) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803273) (lf 7674521151578461880332) (lf 136905372803273) (lf 136905372803273)) (lf 3359055))) (node (node (node (lf 10000375941) (lf 11678277678) (lf 10000375941) (lf 10000375941)) (node (lf 93091568025198314593337364) (lf 131956428636256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1130485979774369812) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 8560226081394077073430) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161207443) (lf 1116991671687995444) (lf 14161207443) (lf 14161207443)) (node (lf 1116998273120780468) (lf 9150404811357684154414) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2056415) (lf 1130533261190987832) (lf 2056415) (lf 2056415)) (node (lf 2039929) (lf 135255768875116) (lf 2039929) (lf 2039929))) (node (node (lf 15033958556) (lf 1144031961552699459) (lf 15033958556) (lf 15033958556)) (node (lf 17114325167) (lf 8265105215404137693238) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 6493920521460625080328) (lf 15906709733) (lf 15906709733)) (lf 3473693)) (node (node (lf 8707655931444491223180) (lf 100067101294636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874249) (lf 9372081019704308629600) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930605) (lf 936830095883632660) (lf 68727060930605) (lf 68727060930605)) (lf 3228003))) (node (node (node (lf 10134610055) (lf 16107724912) (lf 10134610055) (lf 10134610055)) (node (lf 9002839869819446395028) (lf 9371729710346070769708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 9933119508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641320661) (lf 7674674293757002055728) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117110136283269) (lf 1116992774085738550) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564851) (lf 9298113871936450363438) (lf 1564851) (lf 1564851)) (node (lf 1843421) (lf 16845930564) (lf 1843421) (lf 1843421)) (lf 136905708437688)) (node (node (lf 125906229436549) (lf 1144050653250650179) (lf 125906229436549) (lf 125906229436549)) (node (lf 614467) (lf 9371846814931498893376) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 101164197019656) (lf 7449927751) (lf 7449927751)) (lf 3227943)) (node (node (lf 131403519221903) (lf 131953073193006) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044949476249747592) (lf 1130504670667014152) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16980484269) (lf 891813890819145784) (lf 16980484269) (lf 16980484269)) (lf 3539313)))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 7583834161) (lf 138550679928886) (lf 7583834161) (lf 7583834161)) (node (lf 1062970471896088716) (lf 1130493675819008012) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 62129856946281) (lf 6124994653782087483412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 810743601377476654) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 7896161321232462676012) (lf 100617327796375) (lf 100617327796375)) (node (lf 712789) (lf 936839992360697894) (lf 712789) (lf 712789)) (node (lf 9298276040562678857908) (lf 9076843020541638803512) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 188437) (lf 963880284506996808) (lf 188437) (lf 188437)) (node (lf 8389107757) (lf 9371810779537410097204) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 1130537662727225452) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1139548160517701820)) (node (node (lf 11611234443) (lf 7822194192156302082076) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 9372062992111659581512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487820872) (lf 792711609138413580) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3506497))) (node (node (node (lf 1409359877) (lf 1080953531236483100) (lf 1409359877) (lf 1409359877)) (node (lf 12282388627) (lf 139651399532616) (lf 12282388627) (lf 12282388627)) (node (lf 7583965257) (lf 107762542559300) (lf 7583965257) (lf 7583965257)) (node (lf 132507191877809) (lf 91269531746326) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288440841) (lf 864790095440904244) (lf 3288440841) (lf 3288440841)) (node (lf 4362543159) (lf 9372062976718496792620) (lf 4362543159) (lf 4362543159)) (node (lf 12691900407449786155080) (lf 1130531061630828592) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 140204310421719) (lf 127556637229126) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10478164998020038557708) (lf 1117009263874179139) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8523358271) (lf 9371954894725486215220) (lf 8523358271) (lf 8523358271)) (node (lf 8929278100447367282850) (lf 7674476113383164837896) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3482023)) (node (node (lf 97318390292645) (lf 8855392004271011168284) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453641) (lf 8855446079352376918102) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129425608) (lf 96766418878476) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424599))) (node (node (node (lf 13221666949) (lf 12886237248) (lf 13221666949) (lf 13221666949)) (node (lf 99517816152213) (lf 136355548954736) (lf 99517816152213) (lf 99517816152213)) (node (lf 7852433477) (lf 1130500273425743892) (lf 7852433477) (lf 7852433477)) (node (lf 16577880275) (lf 127553416003606) (lf 16577880275) (lf 16577880275))) (node (node (lf 3556941843) (lf 1144013269854871604) (lf 3556941843) (lf 3556941843)) (node (lf 516157) (lf 7896071250339426730030) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 12349300792) (lf 1728667) (lf 1728667)) (lf 66528440295481)) (node (node (lf 303139) (lf 1144037463741677664) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 9371909859828724056118) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 81372987424776) (lf 16443613413) (lf 16443613413)) (lf 3408159)) (node (node (lf 1433647) (lf 117659287601196) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 9372081032898448162936) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873069) (lf 891795199121473558) (lf 132507057873069) (lf 132507057873069)) (lf 3309929))) (node (node (node (lf 13355901063) (lf 16912449603) (lf 13355901063) (lf 13355901063)) (node (lf 31339772796967) (lf 9150395803058917769260) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839052823) (lf 1130504671606538262) (lf 5839052823) (lf 5839052823)) (node (lf 134706483601589) (lf 107763951239216) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 954862087049461892) (lf 1144014371850010678) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466539) (lf 9150548926545760272430) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 1130533262130511942) (lf 16980353237) (lf 16980353237)) (lf 2056315)) (node (node (lf 1026919682161262724) (lf 95667980976156) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663171) (lf 9372026958916594040896) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 8707745983091911983112) (lf 6912794663) (lf 6912794663)) (lf 3375405)) (node (node (lf 7010555477762724118670) (lf 100067638165556) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663115) (lf 1130512367248523272) (lf 1663115) (lf 1663115)) (node (lf 69826572574767) (lf 1098979473678565432) (lf 69826572574767) (lf 69826572574767)) (lf 3277175)))) (node (node (node (node (lf 1138823) (lf 819744752848519196) (lf 1138823) (lf 1138823)) (node (lf 132504104607919) (lf 117660629778496) (lf 132504104607919) (lf 132504104607919)) (node (lf 1504262754050588742) (lf 1130533258238197772) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 62129856913457) (lf 82473304375316) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11610988683) (lf 954858789453594670) (lf 11610988683) (lf 11610988683)) (node (lf 135802505322647) (lf 9371900847131911159852) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120885321) (lf 1130537658029604902) (lf 8120885321) (lf 8120885321)) (node (lf 66528440148023) (lf 134152767569976) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 172041) (lf 1080973874818842696) (lf 172041) (lf 172041)) (node (lf 12953559197) (lf 9371846808334429126708) (lf 12953559197) (lf 12953559197)) (node (lf 1876163) (lf 1130538762373087342) (lf 1876163) (lf 1876163)) (lf 1720444884832075838)) (node (node (lf 8633859947400709554314) (lf 9150359765465805717532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035945575462789314) (lf 9150548947436481200212) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13282196226605860044872) (lf 9530605580) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 1116978477548462108) (lf 4630618117) (lf 4630618117)) (node (lf 31339638579237) (lf 136353669906516) (lf 31339638579237) (lf 31339638579237)) (node (lf 16175079633) (lf 138004279705704) (lf 16175079633) (lf 16175079633)) (node (lf 132506789224625) (lf 96767089967126) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 149536802701320) (lf 954870335466537012) (lf 149536802701320) (lf 149536802701320)) (node (lf 66524816023605) (lf 7822230230848925761582) (lf 66524816023605) (lf 66524816023605)) (node (lf 1558312547454173258) (lf 1130537658700693552) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 140204310192311) (lf 127557308317776) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 19193643030) (lf 1144030864524427348) (lf 19193643030) (lf 19193643030)) (node (lf 516143) (lf 9298276004821570879540) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 747675612596191240) (lf 7047258181) (lf 7047258181)) (lf 3375377)) (node (node (lf 103915728511141) (lf 9298122869240100470812) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416069) (lf 9298239994716249522262) (lf 5436416069) (lf 5436416069)) (node (lf 16040960235) (lf 7305793435686459179020) (lf 16040960235) (lf 16040960235)) (lf 3391835))) (node (node (node (lf 4764803079) (lf 14228414548) (lf 4764803079) (lf 4764803079)) (node (lf 101716973625493) (lf 139654620758136) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 891797948303196180) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867093) (lf 101166076067876) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5704687637) (lf 900819985864613942) (lf 5704687637) (lf 5704687637)) (node (lf 1007679) (lf 7896107279136445759534) (lf 1007679) (lf 1007679)) (node (lf 1810525) (lf 936856485035114564) (lf 1810525) (lf 1810525)) (lf 8121131065)) (node (node (lf 1400995) (lf 1135039058432458864) (lf 1400995) (lf 1400995)) (node (lf 12953575609) (lf 9150666024534118629430) (lf 12953575609) (lf 12953575609)) (node (lf 16443547813) (lf 82472499068936) (lf 16443547813) (lf 16443547813)) (lf 3522847)) (node (node (lf 11142328850567662002214) (lf 138550008840236) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 128107132035269) (lf 137998239858696) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104396091621) (lf 10067492886) (lf 139104396091621) (lf 139104396091621)) (lf 3260781))) (node (node (node (lf 598025) (lf 783720904101576748) (lf 598025) (lf 598025)) (node (lf 65424633159703) (lf 8855256905078282829868) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 1107970730551590934) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641205973) (lf 127555160834096) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 712727) (lf 963875879145463872) (lf 712727) (lf 712727)) (node (lf 2056363) (lf 9150666020136072118318) (lf 2056363) (lf 2056363)) (node (lf 16980353181) (lf 16845946950) (lf 16980353181) (lf 16980353181)) (lf 2089211)) (node (node (lf 100617059360903) (lf 109961632350236) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953868501719538221060) (lf 8265096218100487585864) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638257831) (lf 108860778528776) (lf 15638257831) (lf 15638257831)) (lf 3506479)) (node (node (lf 8781505959783715618958) (lf 117659824472116) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027415693) (lf 1130531058946473992) (lf 14027415693) (lf 14027415693)) (node (lf 132507192090799) (lf 1044943974731415622) (lf 132507192090799) (lf 132507192090799)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 900809546141335580) (lf 1204363) (lf 1204363)) (node (lf 1080969475564880044) (lf 138551351017536) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 183625824419910) (lf 16845471756) (lf 183625824419910) (lf 183625824419910)) (node (lf 62129454063665) (lf 101165002326036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11611119757) (lf 1008901984982138926) (lf 11611119757) (lf 11611119757)) (node (lf 9076653869361651925142) (lf 9371909854331165917228) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967253) (lf 1130504673351368752) (lf 8120967253) (lf 8120967253)) (node (lf 136905775538391) (lf 8560226106682844512324) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1286299) (lf 1135017070347386952) (lf 1286299) (lf 1286299)) (node (lf 16980091061) (lf 9150539922645040398388) (lf 16980091061) (lf 16980091061)) (node (lf 1892547) (lf 16846323828) (lf 1892547) (lf 1892547)) (lf 1148555360443678910)) (node (node (lf 59926672416811) (lf 9371729701549977747484) (lf 59926672416811) (lf 59926672416811)) (node (lf 1035945575395639430) (lf 9298167936022699835476) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835915977) (lf 7674512144379207122956) (lf 136904835915977) (lf 136904835915977)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 1144000075715338268) (lf 9463472261) (lf 9463472261)) (node (lf 64325255864341) (lf 131955757547606) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 138005219229814) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919390896) (lf 101165136543766) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10134659219) (lf 1008913530995081268) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297269) (lf 9297969756748374245422) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056413) (lf 1130511270958104632) (lf 2056413) (lf 2056413)) (node (lf 9372063017957968232630) (lf 9003074085033454960744) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 19193643030) (lf 1117010363385823299) (lf 19193643030) (lf 19193643030)) (node (lf 12953575599) (lf 7896107283534492270646) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 1044913188003184648) (lf 7315693605) (lf 7315693605)) (lf 3424537)) (node (node (lf 130304812884133) (lf 9372062967922403770396) (lf 130304812884133) (lf 130304812884133)) (node (lf 4899512329) (lf 9372081014206750490710) (lf 4899512329) (lf 4899512329)) (node (lf 16040943787) (lf 129751768203276) (lf 16040943787) (lf 16040943787)) (lf 3375457))) (node (node (node (lf 9597689991) (lf 15033720928) (lf 9597689991) (lf 9597689991)) (node (lf 134702322458773) (lf 7084333445201925619756) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364932) (lf 1130533258775068692) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434676557187077582258228) (lf 129753378816036) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 117110136283283) (lf 963870381587324982) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548467) (lf 9371846805035894243374) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 1130537660042870852) (lf 8389369941) (lf 8389369941)) (lf 136905775456441)) (node (node (lf 10773348927598900822020) (lf 1135043456478969976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953526449) (lf 9372080996614564446262) (lf 12953526449) (lf 12953526449)) (node (lf 7449944167) (lf 7674638242969750470664) (lf 7449944167) (lf 7449944167)) (lf 3309861)) (node (node (lf 105015240155303) (lf 109962840309806) (lf 105015240155303) (lf 105015240155303)) (node (lf 1044949476249747652) (lf 747682759421771784) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175177901) (lf 828759097989333040) (lf 16175177901) (lf 16175177901)) (lf 3375473))) (node (node (node (lf 109960357789828) (lf 900827139401121836) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107957911) (lf 7896071249239915102252) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951430) (lf 1130500274499485732) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664461493) (lf 107764488110136) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782145159) (lf 1116998268757762112) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575925) (lf 9372062977818008420398) (lf 4362575925) (lf 4362575925)) (node (lf 139653010940118) (lf 1130534362313244752) (lf 139653010940118) (lf 139653010940118)) (lf 14020088513050675347548)) (node (node (lf 1035927981531652258) (lf 136349911810076) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14295834821) (lf 9371900862525073948744) (lf 14295834821) (lf 14295834821)) (node (lf 16577781959) (lf 8707908112678497615880) (lf 16577781959) (lf 16577781959)) (lf 3424565)) (node (node (lf 3288719405) (lf 138550545711156) (lf 3288719405) (lf 3288719405)) (node (lf 14027366541) (lf 1130538755527983112) (lf 14027366541) (lf 14027366541)) (node (lf 140203773485231) (lf 1107999867072856144) (lf 140203773485231) (lf 140203773485231)) (lf 3441021))))) (node (node (node (node (node (lf 548871) (lf 3408255) (lf 548871) (lf 548871)) (node (lf 4362477613) (lf 123157516910646) (lf 4362477613) (lf 4362477613)) (node (lf 990906280788394124) (lf 1130484879725854732) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1144046262788341934) (lf 15973073006) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 11476787339) (lf 1135001675037114412) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 8855337969871575646252) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1130504672680280102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040563618382004) (lf 9076734934150581715000) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 117659959222406) (lf 954873077803057219) (lf 117659959222406) (lf 117659959222406)) (node (lf 4094074909) (lf 9150404814656219037748) (lf 4094074909) (lf 4094074909)) (node (lf 123709958095056) (lf 15570526312) (lf 123709958095056) (lf 123709958095056)) (lf 1139548161054703836)) (node (node (lf 3154485291) (lf 6715389547731715719196) (lf 3154485291) (lf 3154485291)) (node (lf 8412670170696942895236) (lf 9298239987019668127816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454227529) (lf 134149546344456) (lf 62129454227529) (lf 62129454227529)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 954870333855924252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282405043) (lf 131954818023496) (lf 12282405043) (lf 12282405043)) (node (lf 794705) (lf 91269868142630) (lf 794705) (lf 794705)) (node (lf 132507192107185) (lf 130851816718356) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11678113930) (lf 1144009973803499566) (lf 11678113930) (lf 11678113930)) (node (lf 35737953558581) (lf 9298239971626505338924) (lf 35737953558581) (lf 35737953558581)) (node (lf 794697) (lf 936845489918836784) (lf 794697) (lf 794697)) (node (lf 136905775440087) (lf 8560226107782356140102) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1279072873654419468) (lf 1080980469741125716) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4362592311) (lf 9371909858729212428340) (lf 4362592311) (lf 4362592311)) (node (lf 1990851) (lf 6124949611188743929864) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 59926403915789) (lf 9371765730346996776988) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 9298276022413756923988) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052579048063176) (lf 9076473701182937939980) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408207))) (node (node (node (lf 11074117765) (lf 13087653934) (lf 11074117765) (lf 11074117765)) (node (lf 93091568025198314593222676) (lf 136354475212896) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8929188018558074372242) (lf 747682760227078164) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 9076734915458884042774) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 1135006073083625524) (lf 14161436819) (lf 14161436819)) (node (lf 136351858475188) (lf 9297978763947629002798) (lf 136351858475188) (lf 136351858475188)) (node (lf 1826971) (lf 1130534360702631992) (lf 1826971) (lf 1826971)) (lf 66528440393833)) (node (node (lf 15033958556) (lf 1117015863829921888) (lf 15033958556) (lf 15033958556)) (node (lf 1581121) (lf 8855401025763917086774) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 7674512142180183867400) (lf 16443580645) (lf 16443580645)) (lf 3490077)) (node (node (lf 8707709976289488486540) (lf 105564659515436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047028745) (lf 9298276037806919712880) (lf 7047028745) (lf 7047028745)) (node (lf 13429734148749317144620) (lf 1071938084704993300) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3260771))) (node (node (node (lf 11208351879) (lf 16644333688) (lf 11208351879) (lf 11208351879)) (node (lf 9002857884217955877012) (lf 7379508371979579588652) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653250196) (lf 16845537300) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905641320629) (lf 8560118009296671146032) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 810733704834072708) (lf 1116992771199623222) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564843) (lf 9371900848231422787630) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 1130517868967493702) (lf 16980386013) (lf 16980386013)) (lf 1121531563521933496)) (node (node (lf 810742502000967812) (lf 1144052854756982908) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 680003) (lf 8855401031261475225664) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 7305793433487435923464) (lf 7449927719) (lf 7449927719)) (lf 3260711)) (node (node (lf 131403384971407) (lf 136351119769646) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044949476249731208) (lf 882790748243132424) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9298240007368016167084) (lf 936849887092932664) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3195253)))) (node (node (node (node (lf 1204357) (lf 10940022812) (lf 1204357) (lf 1204357)) (node (lf 11216124835161333678124) (lf 139650191573046) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1062970472298741900) (lf 1130500272888872972) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 62129856946257) (lf 6493929535256949604372) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3020136461) (lf 819750800632234030) (lf 3020136461) (lf 3020136461)) (node (lf 135801968418983) (lf 8265096202707324796972) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510272585) (lf 1130517866820010022) (lf 6510272585) (lf 6510272585)) (node (lf 2023543) (lf 129754720993336) (lf 2023543) (lf 2023543))) (node (node (lf 3825393673) (lf 1008916280780783688) (lf 3825393673) (lf 3825393673)) (node (lf 8389107741) (lf 7822320306140008218676) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 15838961772) (lf 1892581) (lf 1892581)) (lf 9335178535360133824700)) (node (node (lf 15772000427) (lf 7895981168451274506268) (lf 15772000427) (lf 15772000427)) (node (lf 127008023060679) (lf 9372081006510169096264) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860044900) (lf 828740406157443084) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522881))) (node (node (node (lf 2483101701) (lf 1080949679992627228) (lf 2483101701) (lf 2483101701)) (node (lf 16308953267) (lf 117661971955796) (lf 16308953267) (lf 16308953267)) (node (lf 7584096337) (lf 108862054187078) (lf 7584096337) (lf 7584096337)) (node (lf 132507057856721) (lf 6789194535126662774806) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435924489) (lf 864790088998453300) (lf 5435924489) (lf 5435924489)) (node (lf 66524816023607) (lf 9372080991117006307372) (lf 66524816023607) (lf 66524816023607)) (node (lf 761931) (lf 1130533260654116912) (lf 761931) (lf 761931)) (node (lf 140204310421687) (lf 129755660517446) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10537312397) (lf 1117009268907638868) (lf 10537312397) (lf 10537312397)) (node (lf 4228309039) (lf 9150666023434607001652) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 76974940848136) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 130304007577771) (lf 9150539909450900865052) (lf 130304007577771) (lf 130304007577771)) (node (lf 7047028807) (lf 9150593984532266614870) (lf 7047028807) (lf 7047028807)) (node (lf 1117024664621465800) (lf 7674674273965792755724) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3539287))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (node (lf 134702322573461) (lf 138554572243056) (lf 134702322573461) (lf 134702322573461)) (node (lf 5704818709) (lf 828747553519894548) (lf 5704818709) (lf 5704818709)) (node (lf 16577880243) (lf 129752439291926) (lf 16577880243) (lf 16577880243))) (node (node (lf 3557007381) (lf 864791194952532022) (lf 3557007381) (lf 3557007381)) (node (lf 499763) (lf 8855301942174068244526) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 16845832248) (lf 2056395) (lf 2056395)) (lf 8121147449)) (node (node (lf 319523) (lf 1117024659922944112) (lf 319523) (lf 319523)) (node (lf 1441187619047702576) (lf 8855446061760190873654) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676933) (lf 6789077433839769534472) (lf 15906676933) (lf 15906676933)) (lf 3440927)) (node (node (lf 61026184060967) (lf 123156845821996) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035271) (lf 698134917183275016) (lf 128107132035271) (lf 128107132035271)) (node (lf 16980484331) (lf 936831195395260438) (lf 16980484331) (lf 16980484331)) (lf 3178861))) (node (node (node (lf 13356032135) (lf 16913031292) (lf 13356032135) (lf 13356032135)) (node (lf 31339772698647) (lf 9371756731943835041836) (lf 31339772698647) (lf 31339772698647)) (node (lf 7986667543) (lf 1130511268676403222) (lf 7986667543) (lf 7986667543)) (node (lf 139104933028069) (lf 108863462883376) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 954862087519248516) (lf 900825483422752832) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1466523) (lf 9298122879135705120814) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 1130534361642156102) (lf 14832803997) (lf 14832803997)) (lf 1024123)) (node (node (lf 1368103) (lf 98966515908636) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 9372062987713613070400) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 107761266884616) (lf 16040927463) (lf 16040927463)) (lf 3391789)) (node (node (lf 8781505959783715651750) (lf 105565196386356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772246155) (lf 936833943771676680) (lf 15772246155) (lf 15772246155)) (node (lf 7584210991) (lf 1107986672933322808) (lf 7584210991) (lf 7584210991)) (lf 3342711)))) (node (node (node (node (lf 1204359) (lf 819740898585133084) (lf 1204359) (lf 1204359)) (node (lf 132504104607917) (lf 123158187999296) (lf 132504104607917) (lf 132504104607917)) (node (lf 183623811153990) (lf 1130534357749841932) (lf 183623811153990) (lf 183623811153990)) (node (lf 62129722695761) (lf 6789194534027151147028) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 95118293049477) (lf 963865988708352046) (lf 95118293049477) (lf 95118293049477)) (node (lf 135801968320663) (lf 8855401020266358947884) (lf 135801968320663) (lf 135801968320663)) (node (lf 712777) (lf 1130538757541249062) (lf 712777) (lf 712777)) (node (lf 69826975031351) (lf 7674737355146901635140) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 466965) (lf 1117002666804314179) (lf 466965) (lf 466965)) (node (lf 16980123837) (lf 7896161325630509187124) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 15973179502) (lf 1876131) (lf 1876131)) (lf 14093884496544902529086)) (node (node (lf 1417261) (lf 9371720694350722990108) (lf 1417261) (lf 1417261)) (node (lf 963880284776317062) (lf 9371909876321398472788) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282196226605860028488) (lf 6051198665889813790732) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3260741))) (node (node (node (lf 2483200005) (lf 1116999920441557020) (lf 2483200005) (lf 2483200005)) (node (lf 29140480991253) (lf 138552693194836) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353737) (lf 130852286742638) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587536) (lf 7305739397988488773654) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 149538950184968) (lf 963869287243235380) (lf 149538950184968) (lf 149538950184968)) (node (lf 8120639541) (lf 7896017207143898185774) (lf 8120639541) (lf 8120639541)) (node (lf 1827037) (lf 1130538758212337712) (lf 1827037) (lf 1827037)) (node (lf 135805189939383) (lf 129756331606096) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 2342934) (lf 1144030862041055299) (lf 2342934) (lf 2342934)) (node (lf 8523341871) (lf 9372062981116543303732) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 792711608869978120) (lf 7047258149) (lf 7047258149)) (lf 3408145)) (node (node (lf 97318390243469) (lf 9371909845535072895004) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874309) (lf 9372026971011221946454) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 8560172032700990390284) (lf 15906726091) (lf 15906726091)) (lf 3490139))) (node (node (node (lf 2617434119) (lf 14227767363) (lf 2617434119) (lf 2617434119)) (node (lf 134702591025317) (lf 139654889193596) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319253) (lf 1130512368053829652) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867061) (lf 107763145932836) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801187861) (lf 954863187500105782) (lf 46732801187861) (lf 46732801187861)) (node (lf 417835) (lf 8855337970971087274030) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 1044942876092203076) (lf 6510321749) (lf 6510321749)) (lf 8121032761)) (node (node (lf 1466531) (lf 1135039060579942512) (lf 1466531) (lf 1466531)) (node (lf 12953575601) (lf 9372026953419035902006) (lf 12953575601) (lf 12953575601)) (node (lf 15369543845) (lf 90169080578056) (lf 15369543845) (lf 15369543845)) (lf 3178789)) (node (node (lf 97318524510375) (lf 139649520484396) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455598217) (lf 698139315229851656) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177957) (lf 11007016996) (lf 16175177957) (lf 16175177957)) (lf 3309933))) (node (node (node (lf 9195012228) (lf 810742501865848876) (lf 9195012228) (lf 9195012228)) (node (lf 93694038668630720082395158) (lf 9150404810258172526636) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 10403102742) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641205941) (lf 129754184122416) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5838921751) (lf 1008911880586788928) (lf 5838921751) (lf 5838921751)) (node (lf 2056347) (lf 9298239972726016966702) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 1044949473161969744) (lf 15101321431) (lf 15101321431)) (lf 2056435)) (node (node (lf 127005875364007) (lf 116558702215196) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940559313576148996) (lf 8855392028460266979400) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577847527) (lf 8560226073697495678984) (lf 16577847527) (lf 16577847527)) (lf 3244337)) (node (node (lf 8781505959233624260750) (lf 123157382692916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906463941) (lf 1130533257969762312) (lf 15906463941) (lf 15906463941)) (node (lf 140203907735783) (lf 1071965572495687750) (lf 140203907735783) (lf 140203907735783)) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 900805692213452828) (lf 1335435) (lf 1335435)) (node (lf 131954281685166) (lf 139650862661696) (lf 131954281685166) (lf 131954281685166)) (node (lf 1712209) (lf 85222084427796) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 8781587009179482718228) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 774704907278172292) (lf 1080959579020197934) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076626847213796245654) (lf 8855446056262632734764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794709) (lf 882802294390292528) (lf 794709) (lf 794709)) (node (lf 136905775538359) (lf 114362363281476) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1269907) (lf 1144024264971190339) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 9298113875234985246772) (lf 12684992669) (lf 12684992669)) (node (lf 1892515) (lf 16846340214) (lf 1892515) (lf 1892515)) (lf 1148555360443547838)) (node (node (lf 24741897609229) (lf 7379508363183486566428) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 9371954912317672259668) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 81373255860236) (lf 136905372803301) (lf 136905372803301)) (lf 3211591))) (node (node (node (lf 10000343173) (lf 1144021518205829148) (lf 10000343173) (lf 10000343173)) (node (lf 64324987297813) (lf 136353804124246) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 1269902) (lf 16309199059) (lf 16309199059)) (node (lf 1085498367650955440) (lf 107762206408726) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013707411) (lf 1080962877555081268) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 9371756733043346669614) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810587) (lf 1130512370469748792) (lf 1810587) (lf 1810587)) (node (lf 9150697582724241866934) (lf 129757942218856) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15101075613) (lf 1117010368419266646) (lf 15101075613) (lf 15101075613)) (node (lf 17114341567) (lf 9371846809433940754486) (lf 17114341567) (lf 17114341567)) (node (lf 7852564549) (lf 1071934785767456776) (lf 7852564549) (lf 7852564549)) (lf 3375389)) (node (node (lf 130303739076749) (lf 9372080982320913285148) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 9150666047623862812768) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 675621317495668756) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408225))) (node (node (node (lf 10134560903) (lf 15033172035) (lf 10134560903) (lf 10134560903)) (node (lf 6936804533563976614036) (lf 7895990184446622285868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 990909030104334484) (lf 1130534358286712852) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 112434528969722038816768052) (lf 101166210285606) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 99516339626117) (lf 963877534855512118) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548459) (lf 8265096203806836424750) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 1130538759554515012) (lf 6241820701) (lf 6241820701)) (lf 136905641238713)) (node (node (lf 88255274414894044026257412) (lf 1135043453861691459) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 869299194305118384) (lf 8265042170506912530496) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7986815079) (lf 96766150443016) (lf 7986815079) (lf 7986815079)) (lf 3326245)) (node (node (lf 97318524477583) (lf 116559910174766) (lf 97318524477583) (lf 97318524477583)) (node (lf 936859236700815496) (lf 1130494775062216712) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16980484325) (lf 891809492772634672) (lf 16980484325) (lf 16980484325)) (lf 3408241))) (node (node (node (lf 13422895238) (lf 954857689941966892) (lf 13422895238) (lf 13422895238)) (node (lf 135802102669491) (lf 8855301941074556616748) (lf 135802102669491) (lf 135802102669491)) (node (lf 999917328870719638) (lf 882795697320525860) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664330421) (lf 7674737348549831868472) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100065692762246) (lf 1135012670153392192) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362575917) (lf 9372080992216517935150) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1130537660848177232) (lf 1843297) (lf 1843297)) (lf 14020088513050675347516)) (node (node (lf 1035923583015338118) (lf 138548935098396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15369576645) (lf 8855401035659521736776) (lf 15369576645) (lf 15369576645)) (node (lf 16577781927) (lf 127552476479496) (lf 16577781927) (lf 16577781927)) (lf 3424567)) (node (node (lf 62125695688749) (lf 139650057355316) (lf 62125695688749) (lf 62125695688749)) (node (lf 15906513037) (lf 10402988040) (lf 15906513037) (lf 15906513037)) (node (lf 140203773452463) (lf 13959807056) (lf 140203773452463) (lf 140203773452463)) (lf 3506557))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62126769446957) (lf 131953610063926) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062963874826322060) (lf 698140415009931276) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1144045712696983726) (lf 16375726196) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13624270987) (lf 1144008874291871788) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669479) (lf 9298059827641410191404) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510272597) (lf 1130511269750145062) (lf 6510272597) (lf 6510272597)) (node (lf 9150688575524852891828) (lf 114361557975096) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 963870385950048390) (lf 954873085252239432) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107765) (lf 9150449850652492824628) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 16846225512) (lf 843877) (lf 843877)) (lf 1139548161054703804)) (node (node (lf 3020251147) (lf 7084324429206577840156) (lf 3020251147) (lf 3020251147)) (node (lf 1630279) (lf 9372026963314640552008) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 135249057988616) (lf 66527500738633) (lf 66527500738633)) (lf 3375425))) (node (node (node (lf 1089541) (lf 963859940924637212) (lf 1089541) (lf 1089541)) (node (lf 12148170899) (lf 136352864600136) (lf 12148170899) (lf 12148170899)) (node (lf 925777) (lf 137999850520614) (lf 925777) (lf 925777)) (node (lf 132507192074449) (lf 134150351650836) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11678113926) (lf 1144021519413788718) (lf 11678113926) (lf 11678113926)) (node (lf 3825655861) (lf 9372026947921477763116) (lf 3825655861) (lf 3825655861)) (node (lf 991329) (lf 1130517867491098672) (lf 991329) (lf 991329)) (node (lf 136905775440055) (lf 9076734941847163109446) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1279072875734867988) (lf 1080980466318344259) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 4362592303) (lf 9150593965840568942644) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 6493884492663606050824) (lf 1990819) (lf 1990819)) (lf 3416479)) (node (node (lf 90671650296583557193433100) (lf 7822320292945868685340) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436416071) (lf 9372062998708729348180) (lf 5436416071) (lf 5436416071)) (node (lf 1117024664621465828) (lf 82472767504396) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457359))) (node (node (node (lf 13221601413) (lf 12080930868) (lf 13221601413) (lf 13221601413)) (node (lf 101716973740197) (lf 138553498501216) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 1130494775867523092) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 114359276273686) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 1135006070465912884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 9371765740242601426990) (lf 136352328261814) (lf 136352328261814)) (node (lf 1728715) (lf 1130537659237564472) (lf 1728715) (lf 1728715)) (lf 8121147509)) (node (node (lf 1835200) (lf 1117015865977405536) (lf 1835200) (lf 1835200)) (node (lf 11806208975238779568176) (lf 9150548930943806783542) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 8707529810309797806088) (lf 15638241477) (lf 15638241477)) (lf 3522845)) (node (node (lf 8707709974640019669132) (lf 109962706092076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614661) (lf 9372063014101892137072) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104396091627) (lf 792716007319142422) (lf 139104396091627) (lf 139104396091627)) (lf 3178857))) (node (node (node (lf 13355835527) (lf 16644595832) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424645268) (lf 7896017206044386557996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 792718756635082774) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 9076626843361478115376) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954848892909928580) (lf 1135007172595253302) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564827) (lf 8265105211006091182126) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 1044943975603830854) (lf 15101304989) (lf 15101304989)) (lf 136905708339384)) (node (node (lf 1026919682631049378) (lf 1144052852273938499) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1614019) (lf 9298122889031309770816) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 7674728314962298044424) (lf 7986798663) (lf 7986798663)) (lf 3309863)) (node (node (lf 131403384938639) (lf 138550143057966) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663051) (lf 1130511267736879112) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1044936278150021176) (lf 1957999) (lf 1957999)) (lf 3277173)))) (node (node (node (node (lf 1335429) (lf 783715955829489692) (lf 1335429) (lf 1335429)) (node (lf 106114751783085) (lf 109964048269376) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436432455) (lf 828747552983023628) (lf 5436432455) (lf 5436432455)) (node (lf 62129856946225) (lf 6789077440436839301140) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 95118293049483) (lf 878301994572759086) (lf 95118293049483) (lf 95118293049483)) (node (lf 135801968418967) (lf 8855392013067104190508) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120967255) (lf 1130533259983028262) (lf 8120967255) (lf 8120967255)) (node (lf 69827109511255) (lf 130854232637496) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 188425) (lf 1080973872671359048) (lf 188425) (lf 188425)) (node (lf 12953559221) (lf 7896107282434980642868) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 16846258284) (lf 1925349) (lf 1925349)) (lf 2089087)) (node (node (lf 11745452171) (lf 8264916049926136627228) (lf 11745452171) (lf 11745452171)) (node (lf 118210990497927) (lf 8265105231896812109908) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040712) (lf 891790800940744716) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 1080971123422527516) (lf 4630585349) (lf 4630585349)) (node (lf 8929043885775664726162) (lf 123159530176596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206729) (lf 138001998004294) (lf 15101206729) (lf 15101206729)) (node (lf 132507057856689) (lf 7674638250666331865110) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5436219405) (lf 900818886352986164) (lf 5436219405) (lf 5436219405)) (node (lf 8120639543) (lf 6715425586424339398702) (lf 8120639543) (lf 8120639543)) (node (lf 1007709) (lf 1071953478740197424) (lf 1007709) (lf 1007709)) (node (lf 140204310323415) (lf 135253218738246) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12684861581) (lf 1135023662652096579) (lf 12684861581) (lf 12684861581)) (node (lf 516151) (lf 9298239976024551850036) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 675618018558132232) (lf 7315726437) (lf 7315726437)) (lf 3547567)) (node (node (lf 95119232770189) (lf 8855401011470265925660) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899528713) (lf 9371954913417183887446) (lf 4899528713) (lf 4899528713)) (node (lf 1117024664621449416) (lf 9076626823570268815372) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3211609))) (node (node (node (lf 1105927) (lf 13423108168) (lf 1105927) (lf 1105927)) (node (lf 103916265447589) (lf 139654083887216) (lf 103916265447589) (lf 103916265447589)) (node (lf 7852433429) (lf 1130504671472320532) (lf 7852433429) (lf 7852433429)) (node (lf 9224480056519836713138) (lf 130851950936086) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5704491029) (lf 864791188510081078) (lf 5704491029) (lf 5704491029)) (node (lf 499755) (lf 9150449847353957941294) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 891820488761327684) (lf 1663131) (lf 1663131)) (lf 8121131113)) (node (node (lf 1351843) (lf 1117024657037197379) (lf 1351843) (lf 1351843)) (node (lf 1441187619047669808) (lf 9150593966940080570422) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676901) (lf 7674521149379438624776) (lf 15906676901) (lf 15906676901)) (lf 3473695)) (node (node (lf 11142112670088899674150) (lf 131952938975276) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 114912455614601) (lf 1130480481410842632) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127639725) (lf 1071939184216621078) (lf 139104127639725) (lf 139104127639725)) (lf 3195245))) (node (node (node (lf 7305658333200028598407) (lf 17046986878) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65424767508519) (lf 7896026213243641315372) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 1130517865746268182) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028053) (lf 114361021104176) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237015) (lf 954868685058244672) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 9371909855430677545006) (lf 2056371) (lf 2056371)) (node (lf 2072797) (lf 1130537660177088582) (lf 2072797) (lf 2072797)) (lf 1040507)) (node (node (lf 10847144907794593103878) (lf 100066027552796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1613893) (lf 9372081002112122585152) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 7674737322161552801800) (lf 16577798375) (lf 16577798375)) (lf 3359023)) (node (node (lf 8781442908838841073806) (lf 109963242962996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027415749) (lf 1130517864806744072) (lf 14027415749) (lf 14027415749)) (node (lf 8523735087) (lf 12349194296) (lf 8523735087) (lf 8523735087)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 864780749122306076) (lf 1335431) (lf 1335431)) (node (lf 105564995961004) (lf 131954281152576) (lf 105564995961004) (lf 105564995961004)) (node (lf 183625824469066) (lf 1130537656284774412) (lf 183625824469066) (lf 183625824469066)) (node (lf 62129722695729) (lf 96766955749396) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10537246853) (lf 963865983540813870) (lf 10537246853) (lf 10537246853)) (node (lf 7010591510958326464662) (lf 9150548925446248644652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 991319) (lf 11141341222) (lf 991319) (lf 991319)) (node (lf 113038991888536552793096246) (lf 8560181070686570725444) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 466953) (lf 1117002671837872200) (lf 466953) (lf 466953)) (node (lf 12685058221) (lf 8265096207105371308084) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 16846274670) (lf 1925351) (lf 1925351)) (lf 140204310388959)) (node (node (lf 26941055131685) (lf 6641611578635998052380) (lf 26941055131685) (lf 26941055131685)) (node (lf 1035937878814244998) (lf 8855446078252865290324) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136905372803303) (lf 6493920523659648335884) (lf 136905372803303) (lf 136905372803303)) (lf 3293509))) (node (node (node (lf 4630683653) (lf 1134996726765027356) (lf 4630683653) (lf 4630683653)) (node (lf 31339638464533) (lf 139652204838996) (lf 31339638464533) (lf 31339638464533)) (node (lf 131956429430984) (lf 138004682358894) (lf 131956429430984) (lf 131956429430984)) (node (lf 1085498367919587504) (lf 7674674279463350894614) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 149538950479884) (lf 963869282075697204) (lf 149538950479884) (lf 149538950479884)) (node (lf 8120705081) (lf 8855247898978539700270) (lf 8120705081) (lf 8120705081)) (node (lf 1810643) (lf 11812429872) (lf 1810643) (lf 1810643)) (node (lf 9372063017957968363734) (lf 130855843250256) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 19193643030) (lf 1080981569252753494) (lf 19193643030) (lf 19193643030)) (node (lf 1040447) (lf 9372080995515052818484) (lf 1040447) (lf 1040447)) (node (lf 7852630117) (lf 828740405889007624) (lf 7852630117) (lf 7852630117)) (lf 3457297)) (node (node (lf 130304007577765) (lf 9372026939125384740892) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120437257) (lf 9298276023513268551766) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 9076689873965052117004) (lf 15906726059) (lf 15906726059)) (lf 3539291))) (node (node (node (lf 4764917767) (lf 14228676692) (lf 4764917767) (lf 4764917767)) (node (lf 134702591025301) (lf 6641611587432091074604) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 1130517865612050452) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528305913909) (lf 108862657576996) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 99516339626131) (lf 954863182198366262) (lf 99516339626131) (lf 99516339626131)) (node (lf 11585104751533025017898) (lf 9150485876150976970798) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8389402717) (lf 1130533261996294212) (lf 8389402717) (lf 8389402717)) (lf 136905775554793)) (node (node (lf 1351717) (lf 1144046257687216240) (lf 1351717) (lf 1351717)) (node (lf 12953559225) (lf 9298276005921082507318) (lf 12953559225) (lf 12953559225)) (node (lf 9003074085041038983332) (lf 8707610875103090622472) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195173)) (node (node (lf 97318524510351) (lf 100067235512366) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595131529) (lf 1130484879457419272) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057823917) (lf 891803995214495782) (lf 132507057823917) (lf 132507057823917)) (lf 3342701))) (node (node (node (lf 109960357789828) (lf 810742495423397932) (lf 109960357789828) (lf 109960357789828)) (node (lf 93696104730989123407855638) (lf 9371765739143089799212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 16845553686) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641074869) (lf 134152230699056) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 5838921751) (lf 1080969474624847936) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150015983770) (lf 9372026949020989390894) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 1130531063778312272) (lf 17114603743) (lf 17114603743)) (lf 2056427)) (node (node (lf 127005338427527) (lf 117658213859356) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681115941660810297348) (lf 9150539933640156676168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 8707800026287440527368) (lf 16040911047) (lf 16040911047)) (lf 3375413)) (node (node (lf 1450033) (lf 131953475846196) (lf 1450033) (lf 1450033)) (node (lf 13624713357) (lf 1130534357481406472) (lf 13624713357) (lf 13624713357)) (node (lf 132507192058031) (lf 13288718406) (lf 132507192058031) (lf 132507192058031)) (lf 3391869)))) (node (node (node (node (lf 1597579) (lf 900827138327379996) (lf 1597579) (lf 1597579)) (node (lf 131954281685164) (lf 116561655005256) (lf 131954281685164) (lf 131954281685164)) (node (lf 7583965257) (lf 85222218645526) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488242360368) (lf 114359142055956) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 95667109314694) (lf 1116988376039227438) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651826838) (lf 9150593961442522431532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696393) (lf 1130511270421233712) (lf 696393) (lf 696393)) (node (lf 140204444672231) (lf 127556503011396) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1269899) (lf 1144024269602144328) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 9371900851529957670964) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 639588122027458568) (lf 1990891) (lf 1990891)) (lf 1148555359906676926)) (node (node (lf 26941055082509) (lf 7896017197248293535772) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453701) (lf 9150666041026793046100) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789388489) (lf 6493929530858903093260) (lf 132506789388489) (lf 132506789388489)) (lf 3293511))) (node (node (node (lf 11074084997) (lf 11544059948) (lf 11074084997) (lf 11074084997)) (node (lf 93089501971846011145191444) (lf 138552827412566) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916691) (lf 2056334) (lf 14295916691) (lf 14295916691)) (node (lf 1085497268139327664) (lf 7674737329858134196246) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14161191059) (lf 1080962874132160564) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184565) (lf 7896026214343152943150) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827027) (lf 1130517868027969592) (lf 1827027) (lf 1827027)) (node (lf 9372063017957162926262) (lf 9076897090125446414440) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1573020) (lf 1135024762163740739) (lf 1573020) (lf 1573020)) (node (lf 12819292335) (lf 8265096208204882935862) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 9530572808) (lf 7852564517) (lf 7852564517)) (lf 3391773)) (node (node (lf 6936768500368374268044) (lf 95669054717996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047094345) (lf 9298276029010826690656) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 792714907807514644) (lf 1941613) (lf 1941613)) (lf 3490145))) (node (node (node (lf 11208302727) (lf 15033983072) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759972) (lf 8855220876281263800364) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 1130537656821645332) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 112434676557187076642734132) (lf 114360350015526) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 117108525670533) (lf 1080963977066709046) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548443) (lf 8855392014166615818286) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 13154607172) (lf 8389369885) (lf 8389369885)) (lf 136905708437736)) (node (node (lf 125906229502117) (lf 1135043458626453624) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 8855337980866691924032) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 7305739390291907379208) (lf 7047274567) (lf 7047274567)) (lf 3162407)) (node (node (lf 131403519221927) (lf 117659421818926) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560226109437932765320) (lf 792718755695558664) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590573) (lf 936845489046421552) (lf 139104127590573) (lf 139104127590573)) (lf 3457393))) (node (node (node (lf 13422895236) (lf 963864884029186092) (lf 13422895236) (lf 13422895236)) (node (lf 105015777091751) (lf 9371810775139363586092) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568553951382) (lf 1130533259848810532) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 134705544077493) (lf 9076689898154307928120) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117657878806662) (lf 1135012667535679552) (lf 117657878806662) (lf 117657878806662)) (node (lf 4362575901) (lf 7084369478396991160372) (lf 4362575901) (lf 4362575901)) (node (lf 193520556802128) (lf 1130538760359821392) (lf 193520556802128) (lf 193520556802128)) (lf 14020088513050675216444)) (node (node (lf 1035927981061849222) (lf 139648446742556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490495621) (lf 9150548940839411433544) (lf 13490495621) (lf 13490495621)) (node (lf 15503777959) (lf 9003074032256896827400) (lf 15503777959) (lf 15503777959)) (lf 3359035)) (node (node (lf 4362477615) (lf 105565330604086) (lf 4362477615) (lf 4362477615)) (node (lf 15906611397) (lf 16845438984) (lf 15906611397) (lf 15906611397)) (node (lf 1144046262788374758) (lf 1099005861957632104) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3539325))))) (node (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 7583703085) (lf 136351656640566) (lf 7583703085) (lf 7583703085)) (node (lf 1062970472298791052) (lf 738675560435449868) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1974385) (lf 16509943926) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 1144008871808360492) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669463) (lf 9371846803936382615596) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839167561) (lf 891803996086911014) (lf 5839167561) (lf 5839167561)) (node (lf 9298262528114529304756) (lf 9003056044246666379320) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1543675913) (lf 963880277192015939) (lf 1543675913) (lf 1543675913)) (node (lf 4094009373) (lf 9298023803242437673012) (lf 4094009373) (lf 4094009373)) (node (lf 942181) (lf 1130534364192292972) (lf 942181) (lf 942181)) (lf 1139548161054572732)) (node (node (lf 11745468587) (lf 7379472334386467536924) (lf 11745468587) (lf 11745468587)) (node (lf 5839069255) (lf 9298276015816687157320) (lf 5839069255) (lf 5839069255)) (node (lf 66528037642313) (lf 675618018826567692) (lf 66528037642313) (lf 66528037642313)) (lf 3408193))) (node (node (node (lf 872488965) (lf 963856087936163868) (lf 872488965) (lf 872488965)) (node (lf 16308936883) (lf 138551887888456) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 96767426281520) (lf 6510223433) (lf 6510223433)) (node (lf 132507192074417) (lf 9076545764274534137878) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 95667109314694) (lf 819754099167117364) (lf 95667109314694) (lf 95667109314694)) (node (lf 66524279136309) (lf 9298276000423524368428) (lf 66524279136309) (lf 66524279136309)) (node (lf 991305) (lf 1044931880975925296) (lf 991305) (lf 991305)) (node (lf 136905775308983) (lf 114362497499206) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1279072875734867980) (lf 1080980471888609364) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 532543) (lf 9298167918430513791028) (lf 532543) (lf 532543)) (node (lf 1597603) (lf 6789032397843495747592) (lf 1597603) (lf 1597603)) (lf 3449251)) (node (node (lf 90673421238059478307651596) (lf 7896161312436369653788) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874311) (lf 9372081013107238862932) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080992019110461640) (lf 6789194529629104635916) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3539279))) (node (node (node (lf 11074183301) (lf 12215148598) (lf 11074183301) (lf 11074183301)) (node (lf 134702591025331) (lf 139653010145376) (lf 134702591025331) (lf 134702591025331)) (node (lf 6241820693) (lf 792718756500865044) (lf 6241820693) (lf 6241820693)) (node (lf 16443662515) (lf 8707908120375079010326) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 1144013272338382900) (lf 1220629) (lf 1220629)) (node (lf 136352328261812) (lf 7379562416274619760686) (lf 136352328261812) (lf 136352328261812)) (node (lf 2056403) (lf 1130538758749208632) (lf 2056403) (lf 2056403)) (lf 8121147497)) (node (node (lf 15033958556) (lf 1135030262339436640) (lf 15033958556) (lf 15033958556)) (node (lf 11806208975238779568176) (lf 9298122883533751631926) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 9002677715489687502856) (lf 15638241445) (lf 15638241445)) (lf 3359007)) (node (node (lf 8707709976289488437388) (lf 116559775957036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147973) (lf 9372081028500401651824) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175177963) (lf 828744804338171926) (lf 16175177963) (lf 16175177963)) (lf 3211625))) (node (node (node (lf 11208417415) (lf 16912769148) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 8264952087519248678956) (lf 1499191) (lf 1499191)) (node (lf 7986667591) (lf 828747553654112278) (lf 7986667591) (lf 7986667591)) (node (lf 139104664576181) (lf 101166881374256) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 954862087519248530) (lf 1135007169977540662) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 2056383) (lf 8855401021365870575662) (lf 2056383) (lf 2056383)) (node (lf 1810645) (lf 1130531063107223622) (lf 1810645) (lf 1810645)) (lf 136905574121656)) (node (node (lf 1026915284114751620) (lf 1144052856904466556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 9371909865326282195008) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 8560172030501967134728) (lf 7986798631) (lf 7986798631)) (lf 3326247)) (node (node (lf 131404458745999) (lf 139649654702126) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925323) (lf 891797947497889800) (lf 1925323) (lf 1925323)) (node (lf 8523751535) (lf 1071957875914293304) (lf 8523751535) (lf 8523751535)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 810737553593761820) (lf 1597573) (lf 1597573)) (node (lf 132503030849709) (lf 116561118134336) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449747527) (lf 1130531059214909452) (lf 7449747527) (lf 7449747527)) (node (lf 62129856913489) (lf 7674521155976508391444) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10537246859) (lf 864786796906020910) (lf 10537246859) (lf 10537246859)) (node (lf 135802505322663) (lf 9298113870836938735660) (lf 135802505322663) (lf 135802505322663)) (node (lf 794711) (lf 1130534359494672422) (lf 794711) (lf 794711)) (node (lf 69827109511223) (lf 9076897063737167347768) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 466967) (lf 1080973869248479299) (lf 466967) (lf 466967)) (node (lf 12953559213) (lf 9298059832039456702516) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 1130537662861443182) (lf 1990885) (lf 1990885)) (lf 1720444884832141374)) (node (node (lf 15772016811) (lf 8855211860285916020764) (lf 15772016811) (lf 15772016811)) (node (lf 127007083520135) (lf 8855401042256591503444) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282196222757368004680) (lf 936826797214531596) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 1116982328255512604) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 131955623329876) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 114359612325968) (lf 16174948553) (lf 16174948553)) (node (lf 132507057660081) (lf 9076590800270807924758) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5436219401) (lf 954862087988478004) (lf 5436219401) (lf 5436219401)) (node (lf 4362543157) (lf 7084360467899201519662) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 1130534360165761072) (lf 680011) (lf 680011)) (node (lf 140204310323383) (lf 8707908152260916215888) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8117414155484147122316) (lf 1135023667417153620) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341879) (lf 9372026952319524274228) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 738668413341433864) (lf 7852597349) (lf 7852597349)) (lf 3383707)) (node (node (lf 130303739125925) (lf 9150548916650155622428) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259986953) (lf 9150666042126304673878) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 101164465455116) (lf 7449976939) (lf 7449976939)) (lf 3359067))) (node (node (node (lf 2617319431) (lf 13423370312) (lf 2617319431) (lf 2617319431)) (node (lf 134702859493557) (lf 138555109113976) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135043605) (lf 1130511268542185492) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 135249997512726) (lf 2007157) (lf 2007157))) (node (node (lf 3556941829) (lf 900819991971561526) (lf 3556941829) (lf 3556941829)) (node (lf 516147) (lf 9371810776238875213870) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 1130512371275055172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 66528306077753)) (node (node (lf 1368227) (lf 1117024662070427760) (lf 1368227) (lf 1368227)) (node (lf 1441187618913452080) (lf 9371954895824997842998) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443547845) (lf 8707538817509052563464) (lf 16443547845) (lf 16443547845)) (lf 3490079)) (node (node (lf 11142328850567662002218) (lf 136350985551916) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 128106595147913) (lf 85221681725448) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726061) (lf 1107967981235650582) (lf 15906726061) (lf 15906726061)) (lf 3244397))) (node (node (node (lf 1122313) (lf 17046683715) (lf 1122313) (lf 1122313)) (node (lf 65424767508503) (lf 8264961094718503436332) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104419007622332438) (lf 1130537656955863062) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104933028021) (lf 9076843016143592292400) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 450583) (lf 954868679756505152) (lf 450583) (lf 450583)) (node (lf 1400987) (lf 9150593962542034059310) (lf 1400987) (lf 1400987)) (node (lf 1810589) (lf 13288824902) (lf 1810589) (lf 1810589)) (lf 2072827)) (node (node (lf 10847144912192639614982) (lf 105563585773596) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11953940565910847266882) (lf 7896161336625625464904) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15638257863) (lf 8560181037701221892104) (lf 15638257863) (lf 15638257863)) (lf 3457327)) (node (node (lf 8781505959783715651726) (lf 116560312827956) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906513099) (lf 1044920334828765192) (lf 15906513099) (lf 15906513099)) (node (lf 140203907735787) (lf 936857583674327110) (lf 140203907735787) (lf 140203907735787)) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 864776894858919964) (lf 1597575) (lf 1597575)) (node (lf 131953275027628) (lf 136352327729216) (lf 131953275027628) (lf 131953275027628)) (node (lf 183625824469062) (lf 10403020812) (lf 183625824469062) (lf 183625824469062)) (node (lf 62129722499121) (lf 9002839851673342902292) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11610988677) (lf 963877534318641198) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925158) (lf 9298122878036193493036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510256201) (lf 16845684774) (lf 6510256201) (lf 6510256201)) (node (lf 140204444672243) (lf 108864805060676) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1261038683465875464) (lf 1135017065582231619) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12685058205) (lf 8855392017465150701620) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 1130538762775740532) (lf 1990887) (lf 1990887)) (lf 1148555360443678942)) (node (node (lf 26941055131661) (lf 7895990175650529263644) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486466154191170060422) (lf 9150593983432754987092) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 6789068428839538032652) (lf 132506789404873) (lf 132506789404873)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 1134992876326379548) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864357) (lf 123159664394326) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 138005085012084) (lf 5839167571) (lf 5839167571)) (node (lf 8892402629997261095088) (lf 9076626829067826954262) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 149538950479880) (lf 1008905283517022260) (lf 149538950479880) (lf 149538950479880)) (node (lf 106115288719541) (lf 9150395804158429397038) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 16845766704) (lf 1810635) (lf 1810635)) (node (lf 9372063017957968363702) (lf 135253889826896) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 2342974) (lf 1080981565829988419) (lf 2342974) (lf 2342974)) (node (lf 12953575607) (lf 9150449851752004452406) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 936826796946096136) (lf 7315693637) (lf 7315693637)) (lf 3522833)) (node (node (lf 130304007577741) (lf 9298275991627431346204) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047028805) (lf 9372062999808240975958) (lf 7047028805) (lf 7047028805)) (node (lf 16040943819) (lf 114358605185036) (lf 16040943819) (lf 16040943819)) (lf 3318163))) (node (node (node (lf 4765048839) (lf 14362894422) (lf 4765048839) (lf 4765048839)) (node (lf 103915996881045) (lf 6715398563727063498796) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 1044920335634071572) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 114360215797796) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108525670547) (lf 963870386754863158) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564861) (lf 9298059828740921819182) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 1130534361507938372) (lf 6510321693) (lf 6510321693)) (lf 136905775554745)) (node (node (lf 10773348923200854310916) (lf 1144046255204073539) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559217) (lf 9372062982216054931510) (lf 12953559217) (lf 12953559217)) (node (lf 1892455) (lf 6789194527430081380360) (lf 1892455) (lf 1892455)) (lf 3260709)) (node (node (lf 131403519221931) (lf 105564793733166) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107132035209) (lf 698140414741495816) (lf 128107132035209) (lf 128107132035209)) (node (lf 16980517101) (lf 11141234726) (lf 16980517101) (lf 16980517101)) (lf 3285391))) (node (node (node (lf 109960357789828) (lf 864785697394393132) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107957927) (lf 7379562415175108132908) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 792723704772952100) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461525) (lf 135251742343216) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782145171) (lf 1080969471201927232) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 9298276001523035996206) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 1071971070926241872) (lf 17114587351) (lf 17114587351)) (lf 2072701)) (node (node (lf 819750800901554310) (lf 123155772080156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11953940565910645915652) (lf 9298113886230101524552) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 114358336749576) (lf 16040911015) (lf 16040911015)) (lf 3391797)) (node (node (lf 35737416622125) (lf 136351522422836) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906513093) (lf 1130537656016338952) (lf 15906513093) (lf 15906513093)) (node (lf 140203907735727) (lf 1071971070053826640) (lf 140203907735727) (lf 140203907735727)) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 954852741669879836) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 117661166649416) (lf 1466419) (lf 1466419)) (node (lf 663625) (lf 137998776778774) (lf 663625) (lf 663625)) (node (lf 132507192107241) (lf 8707908119275567382548) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9597698182) (lf 1135002774548742190) (lf 9597698182) (lf 9597698182)) (node (lf 9076653868811560468630) (lf 9371954890327439704108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 991317) (lf 891809493645049904) (lf 991317) (lf 991317)) (node (lf 140204444672215) (lf 129755526299716) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1286173) (lf 963886874261880899) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 8855401024664405458996) (lf 16980091037) (lf 16980091037)) (node (lf 1925315) (lf 5460866824533992112136) (lf 1925315) (lf 1925315)) (lf 9408965512754617893054)) (node (node (lf 59926672416805) (lf 7896026204447548293148) (lf 59926672416805) (lf 59926672416805)) (node (lf 4899528773) (lf 9298239993616737894484) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899593) (lf 7305586270103599759372) (lf 136904835899593) (lf 136904835899593)) (lf 3342663))) (node (node (node (lf 13221568645) (lf 13087637548) (lf 13221568645) (lf 13221568645)) (node (lf 93091568025198314593337380) (lf 139652339056726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 698140415546802196) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 108861718052886) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 1116991674574110772) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897460) (lf 8264961095818015064110) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827019) (lf 1130531062167699512) (lf 1827019) (lf 1827019)) (node (lf 9372058511608756486326) (lf 134156257230956) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1835164) (lf 1144031964036055126) (lf 1835164) (lf 1835164)) (node (lf 17114325175) (lf 9150539923744552026166) (lf 17114325175) (lf 17114325175)) (node (lf 6778560549) (lf 5534689829625983565832) (lf 6778560549) (lf 6778560549)) (lf 3440925)) (node (node (lf 8707709976289488486564) (lf 98967589650476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436416009) (lf 9372063005305799114848) (lf 5436416009) (lf 5436416009)) (node (lf 68727060930667) (lf 828743704826544148) (lf 68727060930667) (lf 68727060930667)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 16107462768) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759956) (lf 9150368781461153497132) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 1130538756333289492) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104933028083) (lf 8707908129171172032550) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117110136348821) (lf 1080963973643788342) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056381) (lf 9150539919346505515054) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 13154345028) (lf 15101305045) (lf 15101305045)) (lf 1121531563521933496)) (node (node (lf 125905692565637) (lf 1144050655733727352) (lf 125905692565637) (lf 125905692565637)) (node (lf 581699) (lf 9298059838636526469184) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 7674674271766769500168) (lf 7047274535) (lf 7047274535)) (lf 3211559)) (node (node (lf 105015240155279) (lf 123156980039726) (lf 105015240155279) (lf 105015240155279)) (node (lf 1044945627757707400) (lf 1130500272620437512) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676909) (lf 11812323376) (lf 15906676909) (lf 15906676909)) (lf 3482023))) (node (node (node (lf 9597722763) (lf 1080958479508570156) (lf 9597722763) (lf 9597722763)) (node (lf 105015777091735) (lf 7822320301741961707564) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108003719927611542) (lf 16845668388) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9298276040563618513108) (lf 108863999754296) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 117659959222418) (lf 1144019869408149568) (lf 117659959222418) (lf 117659959222418)) (node (lf 8389140541) (lf 7896026217641687826484) (lf 8389140541) (lf 8389140541)) (node (lf 15101321425) (lf 16846028880) (lf 15101321425) (lf 15101321425)) (lf 14020088513050138345532)) (node (node (lf 8486322024707295297670) (lf 6420241642551826022428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369674949) (lf 9298122893429356281928) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266164902) (lf 129751499767816) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391803)) (node (node (lf 62126769446959) (lf 109963377180726) (lf 62126769446959) (lf 62126769446959)) (node (lf 15906414733) (lf 85221681758220) (lf 15906414733) (lf 15906414733)) (node (lf 1080995317913796782) (lf 15570419816) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p27597 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d22814c18f05e9409e016900ea04b052c2b3827102dd408e0a5856902dd40862b88f888acb0d7c2b284670711407e797879aa03b1ae435d85731f3d406e3db8764a03312fc20050178a5a163a80ac5730d7e147430250138fde1f12808c1cb02d9403e1ae853b08920dd27e5c6b70bf214a2240c36707923f2a23fc47f097a12027a7c06b1e9d403621c847ca017112c1ba460386ca180a14ec35902790a6e14d82e1053940262a186db0b51401e33f82270d0540060a59000a00b002c00380faa007001c07e50018abe014c0b74fff8c861b5c35d439186ce0e427fec0650729099634f86a101fd098613282d904c13fee76881349e5b01ac7964103897212cc19f871a81ff040c00980fe9ff31a847c34ff7829a010c0b146898172038a341c6890a1e1a0a7fac42d09c2102a7f9c55d0b1d3fc60c181ce88a311442674fef884a081c3924fed80fe026a7f5c6430d010a06140827b05e937f619e82949bcb37f46f24fe9817203f26f2cde50d9a37a26fec6d30da237f2775c1cf0dda3baa0abc149005e068c0ab4fe7817203a27f2c0df04bd3f8e03f809c8d7b3c4417a864b04591ae635c85170d793e7619c8f9c8ef71fb43bd4fe18d6e1ad4149847a887710ec3264fdf8f361f8e3f887e29ccb01fc04f4e639cca398a0c4c1510312008a7eec26d02dd3f6e00a85289d1f1b343698e8e9fb30d7c02b83888eaf1d5c3f2c7d70fc93f5e11182f49fab053c2bb85288fcf0b7426747738fce1dca7e9c58d1fa305b47e7c6010f893f360c381e89f9700fc1c14fc98a521bcc32484ce9f8f15ac2d2415b82923ca40ad437386ba0dca3f7c7ef0f313f160a481568df71bac37d4fc380b601d27e0c1e90bfd3efe37583050df53ee63798fb89f7b0d7429883b306e53eee24f8a2c9f7319142674fb78a620edc2c74fb58cf61c1a7d9c0b901c93ec6273837908053ebe37884f70d621c6a7d6c32d1f5703bc09a4fa9866204da7d3c5a1085e18f27d2c33b0de21a5c38d4f73864a3dca7d1c6770cca14a27d0c4fd06961ef43df87888e131bc419d84f50e3615cc18984e30e1216c40754f9f89ea3e6a7cec187041a07ba7cdc6f106761c727ccc44d02493e5e27687089d6b179c75a40eb8dde1c1c38486430a9214a2073c0e7001603aa03ec14d007a1544129816880f701f4003807a9f2b016c03d4f938032004c04f439980d20e627c8c6f10d2e1c6c25e864c9f1f13f43888e6f9d9e1ee239cc7ed0e710e661b384770af20e62731ce630d9639ba732c6d30d8e39927c6c6110ab216427c5c53302ad3e260a7828302f93e1e19f87189f0b0c4409f4f838a8616927c0c0fd0032027a7bfc14509ca04f27bec22b05e93dee27384069ef319d43714f7784460a5a7b8cf7101393dd602480e89ee70bfc1a54f71803203f27b7c7ef0f893db605c81008e3f1bc438f4f6b8872133a619cc351866133a7b4c3c51eb11e563db87949ecf03ec7b2c01901391eb63d687558fe21d527b1c3cb1ec315bc7ac475b81760bd2391c7230eb5021e08e80869ebf07640e982f49ebb021404f439386ce0e4a7adcf3b07bd3d661b383949eaf15d42be81ea9e9f0d9c7a74f479e46309a3a3cf470e8d3d562098f538e521d32397c72f0e8d1be637586f8900b027c00c80fa8f4b20143d24f518b6217f27a7c57d07293d362bd817c9e9702fc07d4f49817203ea7a3c8010f713d1606e80d700453d0e08f813e9e8314743404f3f89ce116a79ec5791e770d9c1cc47a98f5213f279cc3670afa0e620bfc14f0afa05fa79bc4e1085a100a3d0c8010f411f3e3f387ce9e6b190c33f4f3389c2100a798c6ef0e113cbe3f887909e5b15f40be4f2b8e7a1eea394c7290f491dae3fb876a8e5f1cbc3dc84fc8f533b943dd47278e4e1ea2794c7950f6e1d62793c30f1e1d1c6637887189e4b1e443f887c69e47047404f4f218ca60c1437e47d98b62178a30dc7d90c351fe63bc87ed0ff13c7e2b985fc8b5b061c0f545ab8b56142c2d64f1d8a2e14742fe4f1b8a1614342fe4f198e561fea78bc0890b7a3c3a3ffc5730d6d1f663ff88010fb11f7639487dc9de30c1c7784f159d9e1fca781c3031e053c4e17481f29e2305440a982f48e5b12ac39b84150e5a1e9a787c18703853c363ae87ef0f1d3c2e104820315053c26377831d0bc21c2a776c6eb1dd93c1e004809e9e0b018404f4f038dd6137432986fc9e031f6c1a44eff8e521cd405a4efd8f0e1cf63fb873c9df70bfc17d8a848eef1fdc3bb4ef986d20dac2674ef7848a3b3277ac20906953bce1b3857500d20e52778c4dd0b821bfa777c2231d9b061c18a82f48feb137409247db9dca1e1a392c6eb0612170430d87d90fb61cbc39287a10fea3b32776c4dd0df9180e2a783828c031fbc3ae40a58c02145430140a38146004405243478f0a0d1a3c5c72d0f153bae7758710900b1f7c4024eeb900a1dbe3ef876e8edb20043b64ee98172008a773c43908b93b963fb87f49dc7016404f4ed58dda3b52770c2091dbf0c9c76ec34b1db704dc76cc7851daf20043a34ed58bce0cd43888ed3826e3b46403874f8f7e1d3a767c8010ffd3b3637f84ab08293b2e3ff88010f091cae39587428e67022c09380b5069f1cf43fb8732869b108427e42c9869e0b241a64ec989ae0bf40924ec7864e04d2762c3e708013b0e15483230699) (q (ReplayFast.packedGroup 6 0x154412c8168a23b094c0b4511b80960e0a88ccf2506e542561ac8146a023012484a45638ac6404288bc12b1fd944562a3911384a205a2886c237221944460348f60a21f14fc1b951018ade4402886c53d02b1442e31883d10b4d44261f385baa20f15bc2d3510584460a62881c0611cc944061e58538a1ff15f40bd50fd805e06747e250fb8aa205a2871d0e30f8d43e6111833d053143de259847c80f300f403c50f5862a3c3a879c54702cd43c63cb872302b143be01e902ea1db11a41d28388a1d714fc7e28f2906e943a62a98168a1cf18c42d350e58aa6059a1cac05f0729438e3aa8158a1c300f403950df879a01d23ccc03706ea056422287988817157c0b64405880a12dc20550dd8bb218da86dc7c71e5e3ef283dc05520f5436632f8528a1930d640a245b58b6a432286bc33706b543563bf87baa1a7088c12d50d187b200fc7b750cf8af605ea866c18f0a51432e79285048d2b11ac34a50c981020642863cf250b11430e25290c29f6b15cc7da50c58cea1162861c48f175d43062b585410c3e169285fc13d1efe04ba82ac54120a942f62708502a037016c80d50bb8392064c10b50b989f604fa85bcf1d0d7d42d62718702a16713ec0a250b18aea3cea826c053209942be12a8458a15b1ebc39d501ba03601ca855c4e1080142a606c80c4a14f14bc367858ea14b14ec1ba50a381e203bc59c50a181e2287a84fc03f00be01d284ed0130a0901de02e8076a13715b436a9062a03f08a40624593a03e0e222c8c45b098a100a282c5930a0a164284ac4570c0541f602f83929ee3017c7b8476587d2021a002c0050ec941a602d8fc32037002c07e500b9fc214c401a87c71e5e0dd27f0c5310b193f4e80d90229fa31b9c32186e49f9714bc36785929f6b3c7435a4f9983ba15dc0bd4f8b8afa0e5a7b8c56f072d3d9e26b8f9888ab3be422a4f218ae63f2a778c57b1fc11cce1838732900b010484a48018abe3f4a23ac52d08e91fde2af8fd08fdb01847b347e980c23dc23efc06110091f5e02c80728f870eac83e460d8c1a41a23e0c1491f151efe3778fb48e131c247cf47018dd61c020acc14902b10dbe1ae836e86e30d741b8437786ba0dda1c4c35f071105b60a5816c8e271bb4389470f8dda1c3a3dec6eb1de11ede3758f208dfb1bac37e46ff8dd61bfa388c6ed0e211e361db900a8ea31e343a847458f1a1d1239bc78d0e6d1e063df87808f6b1efc3de40058f6e00123cec7b70f391cd63ef87348ef31fb43bc477f8fee1dfa390c7f70e411ebe40087ae8f671f5c3f445098f8614223d8c7c10a1112c63da84b08f5f1ebc25847818f6612c23bfc7b109610b563c082d48e431dfc16a40058e420012821c5750721408e02b90229ffb0eb4821453986ce3ff221dc6f30875055e29c81569f2f1bbc7cb4f8980ce3e22062c11b01891936379864c832305440c847178de21c5a38dc6f10e351c76378871c82f7053c0bd4179829e05e2097c119025d05a60a6816882cb05340b24167829a059a0bbc14f02ed16ee37a85ba8e0f1bbc38347058dde1c12381c6ef0e050e5e1b38396845b054c116444386d6110a0b1c14d02c51c2e377870a9ddb0c2c7764f4d80ce3d32839c57920e540860339020810705440414faf867e3eba0bfc06b02fd3c262768f08a1330ba41718296a10710e423c5081876e420a0e3c6430d7d05be2af814b210205ba0e0c1c105b6071a84bc05f1eb1402e01a900aa12b04ac849c0e32123006404d508f8aea3d627b7c05d00e51d762ae875d1ede3fca846c2c704363b3410e502f80b601ca777c33d1ddd1d0e3a182d50f7e1e023ccc22f01d11e0e02e90368ecf1e0c3b3475d82960d7c3ae879902de40bc1c4508b80763f0a844c27705e93f460a58f8d03963f42843c05900e93f4e0a581cb0c223f4a842cfcf0b19420e01a8fb71e4a402a840cfcf0b1d3d360a782931e993e0602d8f809e0f3c1c0395037829e40da805c35d0a62402a83dc35f20f511567dc84cf0182110a0dbc1b70439114622a845086eb0d741ba507f829605ba826c14b0abe4132041c5b5010541f629786cd1fe541e60a79078a0f711a41c4501182964042796c14f050a3cb283cc2831e5941de0328f3aa0eb14c42ac86110b1940de2bd90369e7301ac79c44758c2a1632238c47508e141ce1b3806908ee0e5a838c4e708b941be31385a6a0db415c2d3506b823e1fc61a1813c8f9b1fc43e65069834214dc8245067807e01d23bec8010efa0b52832c35904391e462b7879083af075c17a50638c861ad2830c51d0bfd0e561b3856f079e0e5282fc14f1e591fae34a87eb0ecd118e353829a88bf117c25a84629fbb015c7ee505d861e06f282dc6a708fd0e0e1b28382a0b300ec03950578a1a17fa82ac56d0b49414e17481e8a0a300e4039504f807201d281ec3d520794136135816ea0970a1c07f4fdd8aca406c0a58fdca09316bc2e15047825604f281cc5190a36008a80dd01b0f391e462a2903888e311c426741ab8fe21e44807408383aa06ac0418190a08b1a5c294504380a21592147c28b051e0bd23f5c7830fd541061ac821a82fb053c0be503f8ade0f1c81ec5450b5140ee0a5804f1fbb159c7ee5039878e168a81bc28502f940d61ae802d06e940ce2d885fea063187c2b585fea05f11941338100a05b187c7a8502b8e7a) (ReplayFast.packedGroup 6 0x4494786910e99e702bc72b4cad9a162f2c9098119023a178404d4ca7802e3f6a651c5710b4d30ae6858119023a026c0c981bb18ee14fc602c3731e523f123cbc4c305ca1c72053c0a707861e5a053c0a70f2f2f2c6538d0b015e0fec67940a7979630143cb8c05014e2f2c6858c2b00ca0fec6174c2b995a30140538c2b2412342c17782e523c64872615ccad0a6230145e58c2b193e328a615cf23184630ac0278800995b30140538bcb195a01ac17782e51e4607bc5f34cad80d647a46178c9f87f6342a615c4cd098612ec2649206980b301400380af1e8d30166028bcb1a16046408e80af0136436c7948fbc980b2f2c68580af2445029e5e58c05193e029c01680af0f2f334468540a79a16046408e80a7015e0fec04d8c2b032606ec3cb8cf71cad30ae9108cd0983b06ec04d40a79a16001c02080a71e5e48840578cd0814f029c08d879b185615741c484651e4603f460d8107183930ae7918c2a814f0474028804f014d327e6568c9e9f7b0fec1ff8ca31f7a326a86dcd0b032606ec3e08c76995b342c9118d0b0232047465683fb01360ffc65181930376326c7de8c770f2e33de39187c0995b011464d855d1a160fec65190db084a3f82602cbcb1a1633dc65683fb180933de68580af244a0fec67b52259a1633440169075223314c488c4cd187f60ffc6685223805a0ffc64d52218a620dca90fc6b1090548762d885750c4217fa3d4c7a90dfd48560219214a437012c90552178c46485a90ccba50bce2e7290bc57703ba40ca90ac54d0376059a81ec56d2079484e00391e4a423046c08e851f0a42008a14ec1190539483e2b985fea41706d48c8513b80c23c8a88ec5512239439e2a390e6a1ff078405150af8a5a1632638c4dd06161bfa602cca3081e327a5ffc0f50d2631c25f7cfa917d73b641a44be780d643fa5e7cbcf17fe02ac6174be3823204f25eec7450ffa1bfa5ecd13b1da23eb25ebc5410b4d2f2e85791e517ae2f2c5ff8061021a30125ebd0af17ba479402680ad01522fac5e7806500c601845f38bd917ae15a42348be30f3e1d9c9054be397b215a417782e507120e6c1d5839f01462fbc5f181eb0a8a48363129136a41705b40e480a2a15f479402d8059183a046409e82e505ba0d6c8f28007023204fc25d84c30a0642bc02c8109183542be8578c6587a601ea5eed1e5184e01640308bdd021a3192672c0ef01163012669ccd3076e3392669cccd0756334a672c39f19c948267918c2ea40f3c8c61952058cbe1932901c3b9077e3342606c1151819480632f8706a3ff046409f4f419e82178a8fec2b904bd301e0158027180d47ee2248854a3f32f9c1d08be2a3ef015c40051f580921a228f9c051071147c608a8bfaa3df16c47ea51ed86ca0d9c1ef50af8236046425d84c901ca42bc07151eb8ab61b1c2c750398cda1c1a643c11b023a40e20adc15b06e5029e61580a7190d47a608e80a68fa71f4c3ca8372a3cf0c9c1a451e59e4630ea8f1cf2303d1478607881328f7f13a418c87bea3bf171c2e98528a3bb152c2a48458a3b70c7c27891b11e62197c8e551d98dea475e2db84cea3ab05440a781e8a3a7038433a845ea37f10bc2eb84ed08720de48df84591d8a3e8a8e8c6ed09ae1dfa8e7c43908b547361b283690801472e2e885c50a51472633386790a51471e1f183db0ade3cea8e2c4d7236d470e26b91b71e5613f28e0c12f202210128dfc59707160f628dec54f20220e0c8ddc095025d46e626284bf08f946de183808b024d46d621a8404a36713ac33691b1863e1c1a8d7cecf22e9461e2789186a35b15242f1851d0d0d46ae1a091a98d3e07c627b871a83db07c417181eca34b17dc8d251a789ea46961a0871c9d973b2c3875135830244d28d1c6530caa2dda8d0c4e31e61467e2bd8178a33b1104062519b86263cc28ccc4b508f9465e0318176a32b0cd4388519389ee3e6a8c8c54d02cd457e063915ea31f192c7b2518d9ff61c4a3b8c771039d05962a68164a3171a8438d51898dda1bac5c547718e9e1dc28c3c31f1e6146161698195047d1fe632b87f8a30717dc7fc51818cde1c1a8bfc1711bf917262ea85c90a5145f6194870ea2f717b470151418ffa45028bcc3050cae1bf28bbc38508f145d619a916aa2e712fc20351718a960e0a3edc7db0dfd45be22e84c5080d1fe618287f90df904e609c82750ef61d2a8b6c57702f145ae2f38710a2d31a343875167837a45962a68168a2c715cc7ff5161887211ea8afc64f04bd45760318022a2b719443298b0aa2b301a47a4461b8c361c428abcf53082942de2b990b6a2ab0cd4769870ea2a715e41c851518bda1c428a7c68f0d262eba8a6c0cb0249452e81581248ff31fe412047a58e221e9420a514985d206fa8a3c43908b1451617181bea287136432886fca2831944776513f8f02201a89ec6930e1d44ee197868f0e1d44e606981289e373c6c89bc56b0b4d44d60b581ea82c7011c0b1513381da1a2c14c5131857616aa897c069072544b639a874ca257151c7b8c03d02cd0f3e1e78f70a25300dc8868f29201d3ba60308ee8a24f02f401151258ad205b27b2c0bb045904160308f650209448e03080fc814f0794053512189ea1c6a852c44f2149418628b9060a23f010c0b3511b8aa6446a88ac04722291e6629f87988c8f191c1164259808e))) (q (q (ReplayFast.packedGroup 6 0x4b3a96dc24905e94b663958f46a5af088c35082968fc3016c0804737816e187439b87e0a5ab130c17a4ed186720d6a2d6c5ad0bca3b42969c1ef03d215dc02e817ca5a30d0c0a252cf8bd23b4609b8ed123294b362248e78a5970c54948809904a206f2964d005205d4b1e3a6876f03994b160778274a587129c24e8b96a47313ac91c417fa33e05fc0bb806708fd4b060388a20a567088c94a8eef0de64aca95fc32305520d2295ac0c7256945be273916ea57b0aa450152bb8eae196a95cc6b10e3d4ade33791b08ee317a43b852b581120482959c2231dde0cf437a9206a5630b341a252af8bb20702956c4f70d7533ce2128cf2a557096c17a815503020692954cef901d54a9e21280b4a54b0b8c0e252a38bae3e5a950c5d9037d4a7e7fd91bca26746f48998134a5270ca4949529d8dfe3c647a3529b896645ca94cc41b016d4a5e37a818b05e94a5618a815d0ce60972949c7f30ffa09bc9175291813249aa77fceff0e9912be9488387095e11ba948c41f070e104a947d28306894a3610f877c9d9b046c1128ecca5171374185928b024946ee06d91baa5173c647765289885e17643195287885e4372942c379239d05ee033817aa4d349a43a452839db204c277ecefd069549062739240a5033b641a5527f8c9e3f9618b8fe4a4fb08646ef50578a16415a2aac5df0aa949ee1bd9244a4f30ba416d82ef219949de21280b6a4eb03c45a04227844e1932939c25d04be011c0b35271844a008a937c6730dbd488e273837924461162936cfa906621dc25eec30909ba2f74909526b89de04ba934c73d242548ce3579232a4cf080c4e5525b83d6496c0f7526587ce0fa40c85263808a0f8a866cf11219a0bd2930c04321e5497e0518ddea4bb01941ef525b80c605f292cc5a10c75495e11382f4a4ab0d941b383d8a4a7143c28586baa4a33ea44ef524f85ea3c44926c18b0a5148fe18a923ea4972fac7d65249a05e0a7a923ced9068949161f183d900be3cea77bc187062a00a477b81bca48702640a3524186f2100291fc1bf247b091417a523b945a272c26c85c10dfd48e606f812ea46f17ec294523583fa3dca919c6ab0a5148c60c59108a45f1e2c1a4522d864e04da915c31b0132070a914c5f92211489e0c585baa44b03d409a5223898a100290ec31501be0264097521389ba46da904c12b080d15561bd85548f7b1ef426e8f19236d481e29491fd02e60a5a901c1c1038a061c10d51fd8d361a94294476d8eda1e128fcc5f10bea14a28e0c4ef23813e3e3768f8e8fcf13b43f345938742164a615c3c3185542be2af90aea30b0c048c251e38cea478a606c52f1819301e29e8c06875f0ebc8fc514d86064532885c545221543b602a90eca1d700dc875513d865e44f27a3c30b1e8d30a602f8c28a24b015c892517989b245e2852c3b9204d00d601a90a49d1f1b1c74740bb849602ea872c04b21c9468618991a0a36313c48d84f8b80d63e2a3f3c6ef07ee0fb43f38f30a3df0cd476b8ecf23dd39be8ba8e6f069947be8de81350d1603b423e51e981ba04ba8f1c22301be47f28dec3350e1d457e18584dd0e7a3b94092915f1dd9457626c80cd061604928a4c69b0d4a477a887c4f5067e1c6a878c4e10862140a86dc2fb04060d12863c4ef2379421626d91b684df3b5c767813504de1c3a716c10d1c59413e33a845ca08b04dc89680b69fe703c409a4733840e1cca7edc4fd19a61ee27e0c1eb03de01fc8ae4fbd862a452412e4f6d85fe450a7a3c4dd024d3c3619d8a0c9b9f119c6e74cf78bd6380a679c0b50e62334e76b8136999b10d42014cad8bc23e5a64fc3410bee1c6264dc69d208932261698323068a09a613481cc990f0fcc1fe84ce98f715248f745938aba00b42988c7b1fe6127c24a859306e931ee01687c70f8a3cbc3f7837518ef12248f94c338682028a323cf55026502ee05d86468817013c2054c2b8a62409c36690c698530f3482747999e5e1d543cc4c2780b63db2611c9e303fa285a610c5b1183b15d42fe43af875e0eec6664c0d8ab61b0c2c74c07847605622b1d08502d900a60148bfb23ca158c1cd92131a1601645e58c1d07fe30346e945639796484c6858119023a026c60e83ff0326301c643804d00be017402c8dd3181a334c2b58563184d303608e81190136064c6028c28980f342c90983ff1846301c03a4c058a7e3012603d2131a16047408c809b0b9e064c60e8c0d009a017c02e805919a6301c2b18c209847484c685811d0232026c2ef8c0d0b4d1d4e29f80370ea5301601b8c04984331dc64d803718551d4e852823b21e1158e3a98d0b0232047404d81bb0ac51d4e26684c3097613246194563984230a461787530c02158c6114c2f806e14fc7e24c0d823204742ec809a805300a45e540a780ca3c8a014c0291a160ffc64f9202805300a464f8bca805300a40538cee980f0bbc1728fc0814f2f2c0538e65185e32d2053ccb500ca30ba014c0a71912009c0148c7b180e300488a8c0c98f7342c644802b005a32b41ff8c7a995b342c9098c1d8232047460e4c899a162f2c1fd8c89179632d46568c2f19a3018c7324cad85de0b940f580a3185d32265e58cb51a16029c2a085b10c3e32b42f183fb037633cc68583fb0ad6187c2d885ff039232240f28c2f815e30ba644cd0b07f601440578c8919a2) (ReplayFast.packedGroup 6 0x4d0e92b8144a267290c516933f22654d060a8814f03d54cfe6ec8a46a677088c0e88a9d26562a2e24f8a8aa65f13dc38f532b862e48e406f911e9da7465419a8ed299a307bc66881eaa3ab027c8ea532984b62b6c0b3532780b23992990c54d0bc54c7e3498712a637088c3398663240d40a637a90288c37179c212861aa5bb10e4963c4e706f2116277fc4251dfe3eb2956c339061a0d6a92bc30d1da206428ddc6f324ad3eee4e5820714813dae18c91808b6b139c7b54247a0a200e4008809a832306440a241a7893e2e320c8c19106321bbc0d381d106a247fc09f84f1230e46c412a82470b6a04ba7d5c4ef062e46ea577d05920a204ba0c8c13f03a24b1c4ef89cb148a069c0a282b714060c243758183034e05141a882b70de2074457782bd062e04641958a431f561d243a68fbb0e421dbc10f81cf09de0bd42f2812f010206447cd87190a3a145495652c7834e051415b82bd25fd4b0617d834aa55705ac14a4fe58cf63f928e0c67509d6470288fcadb223e096a8c5c7f30dfd376619a8dd8a2671fcc8a14dd99dae3b3c8994b4b867e462a56dc25b0aa2097a0d3c145027e0c5c0e881a706760d6c56d82168e63060c99441a783a21cc456d931f034e04fc8d8866f062e4c840c192ab06620cdc09b874d0ede4cbc5a583531bb12b6e09f83172546069a398c1a7027e46c433787bf15b5069e0d3813f062e0744398833b2557085c1ad477186621dc2398c1d1027e0c5c0d38730a383037c77347718ee204da398c21725ba0d6a0d3c13f062e48240d381d10e621ce410f91c113bd4a663a782d4a4a30b543a78136a383060c1988137148a1d2437583090e411ce612e854d24e51cc64ef83312412069c0e88aef026e1d243a68735030604fc18b81d1148a1bac1848721043e097412f90e502564a6420241178e961ce408b424b900e1c4a0d3c13f062e193c4ef824b0b7a48240d3808924721cc2692c12f194e3fa2398c331026e29143a483091dca1c0426c8a2c834f060c0fc8331148a0c240d38cd30ed1092e692813f062e277c0e8808924a21bc419d931d03ea0464993873109de4704097842f0496101c93282f4a4a3349490489df03064cec09f83170662022491c925125fe088c19b8fa90e9a1cd43b781cd039e05ac2f282972602190c33f850b0aa2153c2a1931b0d6a096c20d847701f202dc82c83df2581494618b833124a14a6620d80b7085e4b02928c1370e9a1cd43b781cf0bca47042d0842f0c6547069609299238148260e889ca9a4b277c0e8813f062e34940fa92c70676272c0c186f102320cc499387310ed202d420d8a4524a21bac184874924da1c842f284ef043e3e6c95584bf24114b1e9958d2503ea277c0e889cb03060cc497f8337258e291a991c74d0fda1dbc991532b9a4a07d40e889df0662272c0c18fa90e9a1cd43b780b1016a073c960841b0bca16843194d25827e0c5c98e835b05c20cdc97f813f03a219cc99d8fa7062e01ec9608d250256025499545b58b6a0bd299ed12d01614cee0e88aeea67305ac14b533786520d2a99ac06101f54cce2d086e6a6633f8c0038feca65f2efc5dd83330bd2073a996c4e708014bbe06692eea657059c12d53298bd649b2993c33119a54c962bd86b6a64705ac0e65321953e4b7c54d531f840207e454d52c78fda04dc0b592c6a63b0cec1ad42698e921d34390876f04d14bde3a292f6869f022c1a7531b8a92150c3195319898e12e422d5317815634d298ac73b0666334a577c9df03f2272a56dcadb093e2bba5cac49f17294c3e26d930ea6270cb4822531189b60bf4987c0cd02494c3602c805d03d145168a2835aa6170ce4106835aa613146428f85fc9bbb37745235307855a280a94fd0590076004c07247ed866a088c14b93010d1603b494f41d183a21fb419c81448fdb07443f6833b02894c163469154a5cb0c2c3fa47ed8fda05128cbc5950dc91fb60e8835103a20cdc3f6919702ee019c19b8a031c5303bc6e847ed83a20cdc3f68a02844f10fc34c8663044d1fb60e88337148e45540778e290fda375c1368dec9c534b9471452dd866e4b720e8c1d102893fee19a8ffb23294c0e1eb807aa59716c491f4b41969a1a345a04ddd9daa29020e8c1d1041a37740e88187259604fa97fd2ff148d16b619a85aca603088c14a4ddd83a208346ee52ff94862f6450141d1828a074415e813f062a290c9488fbb81be3eea96cc08925b14bf66ad8e15020e38c297dced71f594a7618584dd25394be60848d48a5ef1ff438041d1828a07446eec31506b5373e6e78dc89b1334cc6c480ab1bb94b9e1008a409bb303bc1568dd90fda38aa96ac73d1e8d432615b814483a343240e8521d89d648720e8c14525ee4b9c111816b042607d418a89df14820cc496f8a470de249443a6876f03a207342f2818125aa3e6a97bd2e704460a5c0a2821313be290496f8a4725ae1ac497aca43092a28da979c5a51f8e15b438c52f18ada1ada977c30b0fea45063a29140a5cf4b9c5018a4301de0ab471c87ed1bd94b9e0a2821325cd4bb60788dd0a5d703bc71c4b4b96962afa973d2dd235228dc09f92e701be4ba62448a2ca5cf0c54948434f9e8e0d3c05852e5866a38e409a826d25c71d3c40391bca5c30cd489e80f51ff52d2e5a58b4f25bf0cc496752dd93be29045018a470656)) (q (ReplayFast.packedGroup 6 0x377419d813f06221bc408c8f111f46005c9d792909f4704fc1888ddd06763e4c37881191e22027c7328009003a04bc07492912362172c7d1537f827e461c948c9f326fe272a145c28b1ebd040e09f83111bba0cec1ad8f751f5e1bc408c86a11ff2074c2fc85fb03ba0bd414d9369045203f46538103206315042a486de820737745a584bf0d42040c9d886a10dc93dd60518f751f334efc6f64f759bba2d2c25f86a102063fe409f831106760d6c10b8faf01324a447ba829b052e3fa405f800701d24dbc2d890310dc93dd67cc921700264dbc7ba8408a77f27cc1598a42a4eb03bc93a53bd865a4b123ecc5410fb12e6617f8ee0964f15443404b15962a2e645934b158ca62c529ddcdff0da637b29d9d2ab276614a29dcc5510d0d376e2348ddaa76f13ac22d53ad8c2639b26ccc28d275934a669481111b31351e32b80d31a8d3c1e02c8f06a6a300249a853b58012001c04f53b3994e007404e53b18b3e151421a84008bbb17743358704a75f172c07553ad817e4eae325822ca753088409cc32d027144e618184db22714e9e2a48686a74b0c6c94851e989d60c6c04991e89e97019c7a553a3866604dc3a7880722a14e86097825903794c7e197931e9e830ccc09b4b158ca22c5273aca411486291432985c120ca39d47a08e72a6ff29045218a450ca61704159937ea73f416401d801301d14e7619780ef022f045c09a539b8d4e03f29ccc31326c30cdc9b05397862640e29cac04703794e4e17f86fea70b1d2406393849f9315e47e452c58e961dec9625391865a0cd45a7538f83060c04390538d860a4e2e32986faa713176491552c584420a949625387818e09029c2c77704814e0e1528240a703024c097537f9d163d04748537d81e238e29bdc6a70dc14ce63a4874d0e421dbc10f933903994de67dc8686995b0c746565201863a48028eac01b002a47529bbc31d05e94dd61f3920ea6df139c204936f080d4dce8158fa8a557006c00a809c85a70b4c10f92ab0399006600c801301414dc634f900ca6df0de421a536d854a09d25ccc655173148de106830f246d4dae19a924aa6d308ac14b423f844208fa9b3d3671ab636a40558e6c838f1b940e386e6a6cf4d9c05680af1a554d9e6db80a91aed4d9628d85210bf948be152823c9e330fe422d477184021dc2404cfe51e3245e211cc30b1006202411c922ea6c71a9c372536185760d6a81cc4e920714d7e92b878485630ac41a4400586be00129a7ced7269d4d662769358a6bb190c35b535b86261c1a9acc5db0cd61c0a95cc33f257143662768f970e0e172c2ed90d8a6af15bc29453558bd610529a9c66d0e054d4600380a08e871d0c090423384660692002c057000a44929a7c78521b54d1676b8130a12701048494239861608e299fc2d30462069288fd11f21d13d062a48f40a677193c36f532b82e207a2983c1871e1e4bfe0df92f780864ba62a38168a5cf08ac84cc6610875074e0e99098a57b1b842a186e4a4d349a489952579dae44ca91bcd25244b1d2489951c9a68e13147d8511f8e8a1ff478146718ce219840e850fb8a861a1a874c4dd2299432633886e69fcb0c0c26d80d302491fe626e80d30ff13c5e19183489a4b0c2c26e873d1dca349277fc03b01c53b4619692249a4b3d1c78b86fe990f27cc1528a028feb012c87442398e7a3b943fa82391dd904e607a8138968308447684a8b8016004c03949498ce214a23f6c4dd06164bdc7a34739808643ea385d2e713bd19e625f84028cbb0dac1b284588cb3010c020825a8a0f141c5a08b4e8a0f141c5df86911759141e34786931755075e32e85070cb107462fc923681ab0514545831903a2432406a82b71f7604fc27891b104aa04bc0448a411dfe280a0c8c0ef1c6103560c8833915160c6437781d123fe03541ad92e904463ebc0eb90291ebe04fc3839301052e447c33386790d5e349227cce6500ca01641ee40db800e039206ad2bd04462a2c0e88191027e3f94278833923fe0c64377911f025e036c06a92571ebe461c980902f09f21fb44a444f986320ce411190290e160a5c98086670cde1bbc17a818d1e22008c8e480f900d215b422184f9190e0f7c5b8470b86321ce438552c384be011c12e511f8256447a95eca8b06324af42768706a57b2a2c33792fe8977022c77f41d7867212cc25d81d71f3548ee00e800f0135482619a813484df0cd41375133866a04da864ca8b06324a8a5c0c4e7081213142304b71a5862dc424f8b80977740147e14b95a57a284a545ca45028a0644983833d044643240e8830d056e084409f8119265640a490491330de23d7c9808a8b172a17045dd8e8b1f5640bc08a8d7e97774d1439c4b95972a2eea545ca8b153944ce0c8833d04460744995933b061244ca904c13f02324c1c15b830d03220cf411190c9269e4c1c15b813f03220cf411181d121924cac10892090612290499f87f324754d3e3788f5f25ad4d0e0ee8ff8a60f0514864835925d34ba45018a43260e03bc71c87df1bd94bd602c8deca5d304fc0c890c904220ce418681f51482280c6ee91a9146e3bfc044923925d143269a190c9028a4d0c97a8a0301de38c43ef8ddea69b44b409852f5857a06440e88fbb25fe17dc7cd84f725e94d2e28e85150d754d2621c934786f23cfa9a2c5490bc5058606d816104c1) (ReplayFast.packedGroup 6 0x1f4e29d83951cfe0dbc3c787ef0c1a396c7a6805d1c7241640848e188c1b15a47ec449780621f4c3064487a10e37b21bbc6d91cf215b41cd90a084733a6c1cf8ea683af125c0adc103090e15142a085470a561b6436a86c102b6395411c8d831aa6358401b8449046e075c88642398db215140818e551ad5056e0ad8d7f07723a7a0adce550b82354c6c18d6b089230bc01b83768207040c2cf9359144d040e24381030a8a15042a3859f0db21b540ad89ed04721b642cf85470a8215140818487141a27fc1518e791d1639442e08c048473121c36a86d90b3e151c2a085450206056c4f6859f0d421b5436c85470a821514081848702b62834345823914513b2e19387579db60b2211cc757047207d40ff820513b2271418d930684730ca48be823912e1056e506822f0a563b2c0ad82a90d1627fc35087571451056e73c8e8b1ca2170401b815a9dfb3bf47644ecb83ea08147de89c48eaf0ca47659336890f166c2cf8a2322521b542cd8545020628542438a390d4e0aa45024487890e122c3ab8a40a25344a436a86d90a8a167c2cd914516e6452e9668e90a2531b642cf85452251451636a859f0b3615142228a230eae128c5204077807601da894c56d1cf242861cf83b91ac2425c73f4f29898a12dc22c4ebf89e6458272cc4bd0a051f769f88ebe892f167c03d412989ce1162081c5450b36167c36c86d527da04a408140db8026036a094c1290fba288a094c4970fba287422f8129018e04ec850897102661374185914a8fbb01ec3ee8e55822a0ee473c47dd9ad635841cf861d821e35c48398d50892f12740948489143d04a634f8ed51451040e2c086d50db2167c2a3859b0a8215149f684970206126c72c85c102063954187914509aa07d410691b5011202649eb84e708be116406384bd098a10e4996841b0c3a122c4b884fd06163cac094461d92ea277418581290e821f7430e85e50bd23e6c51f4e55938a271c24584e7228e272224bc6d50b3e166c2a28a23092e29021bbcf2906ed125e24b848b145e395451c4e599d7e3a2c72c8e9f22520e7c7559073021e392a9f8c4491d3d1d5e517849309be116421c8a3883af1d5c0eb53ed8b3e1b542a08705144e15149f893ed14894fc62cf86d50a821c14513854509c24fc4519849d144d4fc622c8439092628f29f7c4e12032140a9f6c48b092e28f45198e5589ce451a729ce55073e394a382c3130e094fae272812ea7d3137c773502ba5ca40ac09a53e7a29a40ac7f953e585fe08142e087db25814f8e2eb828aa7c30c4c95153df86821c629eec56f07214f6e19a9168a5af0be4158522985724b5a2c9c0510b25177618e85dca3c7063c914515186664542603c31723c500ce0198c06a6830bbc01485bd05ba070a3aec0570eb93f069a08fc08f5313543d451d38d4e11e2893c6750cba474c862912708bd4f6650d92e113f94f5e251849b14394f56252848f15294f4e18486fca7a30c8417a53cf8e7a45729e6c3271fe54f2e0338fe89a3b02bc0568d1c80230044003809a9f473e8c27e53c98afa14a29e3c4a3150d4f167a68478a787131425b845ca7830ca47d053af829a4eba9dfc6591fd948e618b9238844b10f411253b194a2128451453af82a206fa99bc2ff266d4e1e2a1854704b94dfe2a28382a6a71a3c4cf4d279a4e355c0568d5ea68b20f41018848a6030394994529189de1002854c72f026521c610181fd10e1089611290a89ee315347b85271894a123c2518b7ca4bf27640fe8a0ca49f0c54927523d867e1aac9b44fbb80be01e27d1c74702693e661938eda849b093491e4f75894a128c5124b75894a126c2518b749edb018403193009c5b0bec17f88829ab335647164f01862e046473acf1124e20bd2716c9d703f2270a709cf6d05fe3c026eec3271fb52e4624784a509362e426acc20303fa26f2643ce2d1ab125266ab81111c251c2e7f2902b1da11af619893448d5f19844a4428b89d24d4a0b2d0e502ca3fdc20241d38c9e4e1a09cc145020703546ee833b0206074c15082c3235204e4520427b813206f209cc33b146e27cc5018fad044210943a681390e521a2c38c85e508ce105a0e9c1031bba04fc19d831106b604640e98c871bd9074e37880a321fe07547c986bd0e31040e6ee833b027e0c4408c86f10206074c145827b0d5e061c17a827703d11abe145827b1f76377a13dc13f0622377419d828b0206074c37881191e2239d413d818705ea09dc11581eb0bf217ec42e85df0a5109ee6ee833b02060aec73a813f0622074c37881191e2209ec0f182f504561c2c8d8854910ba074213dcddd0676040c15d813f06220a2c0e986f102323c447c38f9b0d5e0a1413d84b303d640a40c6809f002e03ac3854e75827e0a2c0e98e75030e48aa73ac13f230e040c15d870b9f7627cc73a89ca85170d6408141d382061c2c1ac925e820737747d7833b027e0c4408c86f106b63dd4106810305163e1c0e985f90bf6077417a829b26d208a407e8ca726fe15248d892908517040c1458ddd027e0c4419d835b21fe3e62145cddd0d5e04fc188833b02060d6c7ba820d1f3612cc9bf8fa31bba0cec081813f06220d6c7ba820d1f5e1abc7cd84b30de204641458f1103e60ba40c78dfd276203f400b93aea763377409f86f1067604641888f1100424ebe07592909f47)))) (q (q (q (ReplayFast.packedGroup 6 0x151c4378459070a000c37a86f309821bc40a68d1b0ada3bc429491fb1fb23242437c6f30dde096498c867e8f9f343c12c8c5a8f97316412c8d088f6333848138d188d931b240a58547241a000c37a82f10de60b9c0a6884f0a5232dc2b881eb0b86325a364c547241a3452315c5eb0bda2e122e1c1cb13b116be9818bfc85231664294414b8b06132c25c81b5020a1022001c29100060e6c0a5911b1d15160e26584b908064854200414b8522000c74585af0296445412c829100060e6c60e856d0b860fe42c186e10b55170e3158be9077e338a2d7c14b0a8e0e6c2d785ab0b5215ac2c1921524c206cc2e183f90c7118ae1d683a517d9170e14880031d15160e26584b90b064394201862b081116be14880030b5e1fd474545af8972131c827458385e2132c16f84b90bb2101c31881c28297052c148800317e20eb4673414b80060a441e183ab17d100160a5800480070e6c2c18fbb0005162e88690a08b0b132c25c921b0ad2101a2c1c3c322510eee36086c90d8632e485d8cd880f316bc30485c2800701e4886839b17e22f9487287f52236000c296852f0b0616145f98bf70bb219d45244003a21a2fc400183bd17d9000e3d8807917ca30742ba8bf509820d9c0a684b90dea132c17985531f922fe48808bdb0aae43948868bf105e20b7c37883f707f20eec0e187cb0f9a3a3430087c7000641fc2c5868f10dd1ec60a6807917ca154c8808bdb029630742ba8bf509820d9c25c86f509960bcc7e48bf90aae012c8868bf1077a2fb41fb83bb17e61f3c2d787b10c822fdc12c911d1f1a2f821ddcc1d0aea2fd48728193221a2fc417882df07ee0fe40e18bf31d1a412203cd129077601e4032805f17a101e689483bb073601e45fe51299a0a44360a685470c5d18a631485fc8357326465886cf0a0a06ac3e3510b8dea1bc430386090bfa32ba880c6f50de60d9c9e441bb8dea1bbc99081bb179a00c4910460f8c32183c65750cb8de61bc481ac57b0d69324e1b383bb0dea132c17984c10972053481a8c931f9215342a88c8d1922185485286cd219540d61dd8531005a1bcc377855b0d8e47ac84087c7188a3cbc1289035201e11149dc8c90a1771bcc37790baa1fb1b347db50eb8d9a336281ac531077640d2593c5310de61bbc12985510d0e2c9c22286c106ea3c9472850bb84a62c9a850cca92142303c1fc80af19e942860548ca89fb31bcc37886b50d6e11941338fbc9fa73e4c8914fcb8d1a346a7decfd30c1918be37a86f306ce4d5a0dac62f03693e8637a84cb05e6130425c8cdb199e0d9c7e44f8d82262f527c0cad90bce2b4a7b2c6f1261106d637a86ef03693a3637a86ef0c0e18245f981b5836a4c82745ce8b17ca0eb46674e8b873e0ee45f44e698d8e1b4c6634c839916015c6714c1d8dea1bcc0a683650aa614a223ac6f50de211d46418cb90abe41d47f08cc30c0e307223ac3670dea132c37982f3098212e40a684751f9214a42ab85751cd2335c66d86c91f1939a629890750b1e1b246884e679a0e41d466a44758a9a154423a855f191a324430a8fca88eb11d48538d089cb714c42978cd89cab10b488d4e53857a2d02124c2491ec939462af858e9bbb09447fb45638abe158a35ec32705f20d1435e87849b5f0ccc7d485ed04971d3c12547dd88561f726adc5d90c7134ae1938fa0941b0c242e087a88fbb13547ed47d588463772081c5ab020615b42d347d18632138c8c0473985563c5a391c33b0e3514de016853706e914ee12987388a6b14ec3918d70846b014429a8235009200fc30ec1150226352211ac535000e15b41cd82351eb208e611c8ea707623a5a11ac5350c3a00e40eb856d0736169c318862b007a070436a86d90076098422f800700a21f4472987d50fba08d411b8e248fbb27bc4df819f0fb91f56735839f1cd11f462b68f588c3b15b41cd8535000e14ec30e8f590e470ee474b461d9ae2440469e45358736075c360856d0daa01441488535022a1874028463f821e354229ac39b0b4e181c29d8365070611141d283ad1b0635dc1fc83f7221618946958d7f1ab636040d085350b5e170c3e887d50fca1c8c87e8d53029a4ba40b3822f062a196c0e1863f249914ee1cf83ad1ad508e61c283a50471121e1f3840685230e6c03d40518db2014429d839b141a0a442438d6085230e6c1484a0d800e00fc6b083bf075a3a147b18e7e85230eb473f9073052114ee36c80510a7635843e9c3d500f514ee36c829100a21b6429d8e7f078e41ca3c9c6a701f514ee36c8f4d1cb61b6429d879f0c1a11946f6806102223fa470c453b8a7637b22b4c1b321c914ee03087670222408c70c837784ce3d22028c6d90fa635840288e67015236bc6f6807f021a3c1471c40518db21f4c6b080510523043471c410583664982028c6d900a23a143e981d7020a0e641ed41058ada41cc73f85a70c4e103c746405183ae15b431885a70db239e436a8e910fa63584852878f0fde0ddc8a581d70d820f2c73f80510c1a396c0868f4d1c7101466b080510c6242943c987e50f1e180429d8cc9199615b423284691c723d3472d8569141a3944602804702d2059c1178257049206a432d82f50c7e0a4435f8341020a37b2602cd6102223862506d0eb217605b23e9c3770daa1b648a58e791d221f4c23283cf1cfe11a471c8f811bd9) (ReplayFast.packedGroup 6 0x3074001836f0ad615c42cb82f105ce07ac37889d9145202bc2f68cae86df000487282f105be070c044806f0836307400186ef0de20f8431b85f5245625c44ec8a27145213741859315024d06d6037841b000230740da840b0b1611d429883e106dd14c62b5856d0a6202bc2078ca08a631304263847919d6344424bc467147111d630b860b195215ac657440b8836161400041b58836130425c850303690dbe0018a22836b184c2118a4082bf1b5422e414b9a2a103c6784035813204fa016c7d718590006000841b0b05009602f90e0800306d48948ce119fe00040a58cf102be2ff2000c1b5000233fc012852d005a345437a86f10aea18142fe80350392181c1b7800306e2324c6404371809e158a016c00119fe00b401a8115198500d637a86f10aea18a2016c36719fe009400186f50de605341b885570a521544016861508163cbc01a440b80061f1c28281ab8d9a1b4c662402d805a442c0d543718b0200942968003006a3cbc3e3858d202e185488585791cc500d685281150a6d000667f8001006a14c424b8559004a18245fe83711e5e102c012852d0296000c0a685370b1a1f14300847519b215448808fa12076321229bccb9198a1e3412c8c4c881733fc012849717fa0dc4001853686e31564304852d00061f1c2c640358a62125c2ac80250c1214b400183710f8e1f147978601196e1ec41b7840b17ca2fdc3648035179a2f540d98ddc8817009479787b1000614dc2968c910b5e072420547b18de61bbc66345af99b230dc36480651fc6305229bcf2f0c9e1ec21b8c0250a5a000c2c486c12176009400183710d9a345c8578bd119210dc636090bb06e114c624b80250296333c5f4802d0ab2182400191191fc1125e0a5815f19e100f601e90871859000667f81b502be00021ddc05f21bd000667f81b50ab20094304852d000600045f2858d0f8a18041dd8c8506de045465c43bb8396102a1b7c4c1098e15f482f806b20f20a1423e8f3a800333fc0da80250c1214b40018497077614c45e6853b17ee000479787c720e900062ac80030892403c1b7800117f220047968bda8a63000c83a87c71e5e11d6001802d24410eee1dd80030b0241d43e38f2f19fe156401286090bca12e4263853720162f5412c845903ea16f431a8a2e8777000c83a87c71e5e0bcc3c6844917aa09645fb42f3822a332a0dac14b19e100960a58cf1221a00946809215036a303c65480a902be2fc2012c3670dea1bcc0a680250aea14a42a68d0c804b16bc01241bba01e3c9487e415f879a3eea012c1bb02be32dc0128d07242a3dc460980a917e9009600185590c2241d43e38f2f004a0bcc016803117e630a460842f3804a000c17981670aa2403c68442f3807a1f2a012c0032322009491041bb8296000c17882e7029a335466b8c9d0a9a44047d08c8503d60eec0e587f713b2013c1e68be482bf0d9c00186f509960bcc26084b9029a057c65b8e6720ea48542a68c1322023f240188c8f08ea34445938c0d1a1d057e65b87c71e5e000c0af8d07242a304c018878d201e1f3a0afc7c71e5e14c400185590c22057c51183cd0f9606ec01683728f972fcc3c68c2b0f95057e308855906ce1bd417884cb0de60bcc16f84c1097205340af85791f9217242a881c31a1230a46158bf282bf1f14300886506ce0bc437982df09820b9c263814d17ce15f482f806b220217240af8f3b03863f0407b847c90cb0bc417381eb0006325c0e5840b13b20f345fe48578dea0bc417386f10bfa02942bb81e89097303c0568ca88f1f00f43eb42918f1e21841488a488f1f16842cb88650a51052e0a585828d9300c41b945938b4249520a5c0030d9215740a5825910de1b043c785931f6e42043e28bd50fde00f42ae8c5a8f1f052c12c8c4f0f1e0424635478f8296096462790ef02222f920a5c6c90aba052c1c280031cb61e3c875858f0f8a1fbc83d8c6b109643bc63b8be49097131c25c84590006212c50e478f898e12e422c86c90aba052c1c280030b2631bc66d8a1d07be00f442b878f0f861b343e290810fde316e83d902f18811e3e2ae8c5d0f1a1e3c3f78c5a99b711242258bf710ae3172637c6c90b2615740018cdb089233145fb86d321de3edc63787c50fde41ea66dc6c9098e12e422c814b070a000c50e83df21de0e1426084c708f628ac2348c690da61b9c518486f8aa221ba663c55104b2094c98c868698b741ec8178c6e97a31bcc378857b050a1ada42bc03d04a22a2c074436f8a621b0c2c487c71e5e0dba425d0ef07bd210e5f981b517bd1b5602391128d93052c68245af836a34321b8c6c31a31052e364814b0b5e1b542608385098e1a2c23c84671ffa1e6c797884306e242940888cb9222a313a1b8c5af029613041c286c9098e1a2c23c86d50a8e21bc23388431ffa1e6c797800319b233141b8911508963172421c6cb14750dc601683708dab151c37a86f3029a166429484c1070a131c345847908ce215a0a5c14b0d9216bc2a386f50de60b7c17384b9029a2f442d085990a52329c00e800f25d2449c36a8c9d19b61b641ad884a8dab0b7c17388430daa1b641ad884b23f632c2425c8610412212a421c84302fa0ae408a8cc6908732cc17882e710c23d9410081eb10852f460018bd1070a1bcc26086f1098e336c2b68ef11fb232125e8c4c70972)) (q (ReplayFast.packedGroup 6 0xd941b5840c886f112426e84fd09020d943dd873d1dca10dc9728f471dda31c406380890c9e16f45c08854890314b4224837506de13741b584811dda1fec39587b525ca031c9a384fd1241120624b836f085e14b4240844906ea137432785311242249c1a687bb0e7a4b9426e811f06ca044c8a681471cf20af4458453189ce1972296c44906ea1374404840b09fa4f3c3dd44978892125a240c449092e11241ba848109ba0da41b2852d09fa1eec39e8ee51e8e31c404485bd081114b6224837509020dbc26e86f70a22148c1b2852d09ce10bc33f892b129e3a84226834d1e564b92296c44906ea12942404375892e14041ba449786ca3a6a240c94509ba1bdc288852306ca102c06a88090f6e1a0449087fb08be1cac227c0c725c90f4e21683d2889311241b7444b86520d22224c41b06ca0d9c1ed8447802e003c03943d389c20f4a205c0d511710f16252848f12750dbe1e2890b09ba0dbc27e830b06ca1eec39e8ee525ca3bb4063864f08be102a1b7c3c51216106c1b7849b120910de39e8ee525ca113c77643c586ca0dac27083c5120a103622c8f3f0c9e031c94543c589c20f4c1e2837488174c3c48243d386d20d948e684030b7a0f46044929c878b1124225928a86eb0d9466e8ce109fe3be21b7c36906ca0dac2738459265a100c32785bd01121fb2179c03924c509f62b98623206506d613e908882bf0344065897280f327bc066896a807b14cc2c64025806e0dd2001c4e326b5000626384c10de61bd4001800106ca43942a98c1d004a00f403c815f197a06d4222911b0b0a32941798cf506de15f47ea857b19c633e49438cfd08f2184424b436f86de120408a8bec86df322c6718c831fba1fdc67e857319f10bce01e80250002057c65e8c1d000644342b6857119c633f47ee8c8a836b00f4012815f197a000460e84c105ce0bb426381b519ea44342b6857108f20a5c087811318da045462a8c2717d906d601e802502be32f40da8259022631520dac03d004a057c65e8001183a155c0018cfb214e009401e8003000230743fa822f00f233ec29781b519f21f1c3f1865b0c8233f42bc857b19c6322c8fb85851949057e03c8025007a00043fa822f183a154c87280030972131c12986d519f6117462a844d0b0a32940af8cf50a5e06d467c861121ba28ba0dac5750aee15cc6718c830a5a33f20afc025007a00043fa825319f6154c36a8c55089a12e4263845d223601e460e86f10ad6165c2cc921919f101e6012803d000230743fa815f197a094c67d86cd0d8a01e20afc6cb0da601e667e856d19e900f60af8079007a096408a8f8c835711a463a407980021fd401e825304b2313403c815f98ca000203cc11117c100f600090e5007a154c36a84b9098e117472a93a507f20fdc17882df212a070a01ec00102be446c1e983d1007a0004872815f07f20bc416f83f7038607d488d83c507a20f4c72a8193183a000c179884317ee14bc5f086cf0aae130426390a703561f1c2b987cd00f22fd20d5c6e308f228c451d84851485057e000837900fb332c03d811517f900f665f811517e1009603e81b50b02009400087f50de2057c0d5803d08ea1ae201ec07d000230740d5857b0d4a15e401e804b06dd057e0008c1d035615cc2bc807d036a057c3698cbb081e330a0afc001183a06ac351815f004906ae0da807d1cd2009400087f50b023de40afc00306f2289203ec025007a00042a984b9098e01f40af402d879241f2012c1b50b0200f420d800121ca30742a983650dea1bcc26084c70902446c2c280251faa15ec307928708f228e40d5840f005906ae67584671a21009620d80010b0a154c01e911b090206d42c08c1d21ca0bc417380250c1e07ac2bf92870d161bbc3788a4d13c206ac2f686a31e6a29243668d0e83571ba437786f1145e293452589e1147213642f68333086e33ac389840d227d009626080010aa600f424084c7183a15cc23c841b0b0a06d42c0802521ca000c17386f105da102c223853104b21b540d582970dc6160c30c8a491476281c52885d90d263b02205c0010aa600f42408c1d0ae6106c2c281b50b0200942ab87f5045e439400186f30dde102c03e86e50cfd111e26080010aa600f424084c708f2106c2c281b5004a439400182e705da111c226856300fa0a5c2c185690bb233a46608c8d1fba3b022c1cca1193232047ee8cb28ad31bbc3788619147228145268a4b227a3c5437c453198a6312462c853118bd158e6768d091962345c298c5d90c32125a205c5311a1232c42ec840a8a6314bc36685310c32102c2c485d90f8a33a46468ec10fde015c2b245319942320465980570a5b19042b28fdf0cb5102e30c8a2e836b00f40128001036a0f5468092152436212a0dac07b007b0094000803d0ad2486c5f980ab182100f601e80af196d00f60128bf317be48540568bcc804b06d45fe80250f1e30b401e800108161e3c42b8607183a15cc2bb85310aae000c6128c391862015c296858d0aa31f143f785648a6f309460f8271187100f6016878f0a6d00b6000803d0792012c016403d9f7600f2298c001036a3074886856b0fa614c229bc40f186914c65f4840f17e911d633a86e686df130417386f105da131c817829508f61ae20dac5bd083600040da85850836000460e836f221a15d431b436f8002) (ReplayFast.packedGroup 6 0xa7c1388a0083771be468d84c105ce0bb4263837719c206ec63a847d08d63e2c64b829f04e22ce41db83b91a0a0f3c5fe41bb86ee1be468d81bb222234120ddc00118fe338429f803700fa1bcc377855b0d8e0edc0dd90811f6e346463187c704aa02e47978799004a010422293a709710dde37c87150afa15bc68286cd06ee0f0c5fe8731807e3f0a1bbc6f90e2a15f42b786cd00d2325c1bb873117f91b3668d8d050d8e325c26082e705da131c63a847d053e11ac1388b4502121b3436e4377800231fc68d8d050a6647ac3e286010ab6013c088907f06ee318a398c06920cd1c5629c8c3c8df315e437c909717f91be6839810d18e91b368088c628cb31bcc37892f08b27003c0a786f50de60eac1cf8d0519c215c42a2852882af000463f83a5073e33fc67083f907ee30640ab8d0c846b15cc37986f10ffe1afc2328389075608d468244b9899612e42044523a346456c587451f855e1f8a091c0cd0245146691a8ed91e811446007833d030e088c7778ecd023a4d0432c80231eda4caa225c33b265d0f1638a86b486df16ac2b6815b0b4d057e0af82b3055e285a0afc9eb056a27da03cc15f00f10dae1b58a2d091e28aa1b5c49b091228da1b3c00b20050d9632193688523003c91e81d084730bf439c400f90ca13ec007814483bb0be437c401d89ea1c5a00bc2fd0895003e1b7885d06ce003c00b81dd195a257426a8238802f003c1e28017003a0d941b7885d05221cc411c84d512ce254c96f88a086cf0dbc252885c8473003c1b7885d078a005c00e8423013e13f47ce87b91dae08e427e87b91dae0d9c1b5813721520cc419680ed111a478444b84f7243d008619b8020884f0adc7bb4369867620ea1b2c09f1f390a461b7852310b908e600783c5002e007404f8f9d22663ea4452400f86de003c09f4021856e4412007c29106de4f8411c8435052213c48cd823907f60a44007836900420c44278812f01d24adc9f083648523003c00b8427047210bc03a836f10ba181c14844278472106c1b7842710b9125e19a8ff286d308e41b78497086a0da49cb849706cb14642888367002e003c1b280730b4a0f7a1b4c49709d6147c288836906ca178c204812b0d99125e11c842f092e213a21bc5a10dc9109e41f8861141a21aa1e9c6ed066a49421d1c33b0e3108e611c836f10ba0da41b2842708063ec41d184ef09da164c1e94427916208e628f851106d20d9411c8497105a4a442f1836f10ba129424d8915272e24121d1c36906ca100c4118404847308e41b7885d084e10dc1b38365074508e61b7885d27c20da41b28879123213541848239103a4a442de86ff0ff61ed446dc4d51173108c27e48b186ce005c1b2905107b521be19985ed0f49212e178884a878b0f14432c36f10b91ec692393cc87473a6c1d18ea68cff0c3433f43c58a460f121d0c0711ad60e846b845938932164c3d8485783f237121d0c3a11af5208e28f85111045215691f835a909700040df4843860e068409343c58a3e14641e285fc90770c4c1ad4833841a1632416c51f0a220da41b2923b08061014411c4ed0bc50f161b7885d03ba0d9c1b583c509ee11e41b7885d03ba0d9c010801706d60f1423d86b101f5200619382fd1de91fde17c82af1e2d1f8e9e687dd9db2479a3e7c30d0f19077627d81450a46007400b809f00420cec8d480fd03ba4bb471488da83bb0cec35082bb05320b640ee47cd89ae0bf469541dd8a3e14643508ff905764d8414d81dd0bfd1f2e1a190b28f6320cc11c895c8a4f179420a4523802e181c00780730523149c28f85110a46128c252884f052247b2230c4e708c11e3e19893e68f1b0af41ad4569856e15a2398d3e1003a32b400b8217013a20fc43082071bbd1cae2eb91868df30abc1a446d3830649b2367c1fb0e6108de6cb8d951b2608dc0cf87008d9b0d941b593b68d930c7c097467f856e435a12fc30d04bd18de2768f6a84bf088c15b825e8aa70bfc95f448184460adc224c3370529111e2d0863c87a724bc11c882286eb0cfc914436f86ea12041e9836f002e4794377855286df0dbc223851906ce005c007836508922f5a314c4e30c2313d428143d387a6184427a90bc8c231bc400b91e50aa5158e1068f2687a7125c2b1851f0a220da41b284e106de100c2f180990c2224444a983d31059184624b856306de144428f85e306ca13841b48403013214642fe86110c52259c1e9883a8c53109475a4563885a244476a891c888f0d941b38375088e0f7a1bac3750ac630ec2b18c3d0aa50dd624b83670042005c31b86290a0613cc48480fd01e238fc1ba8e448cbb13cc23c4637892e13d4281862989c61394308c91904722072307c6870dcd16be279847a8b1b0ce47e6458b89e6140a2b1c017003a027a24bc4970ac516261d683c307723a522c2c4f7099d160e1cf83ab1acd15a6186931c8ac70d941b385348aa70da41b585528aaf0cb47d14375923a103c769436f89c2473211cc36f1e860dd41b3855704720e7c677455786ea0d9c1cf8cf084730d9c1b4836506d608e42a9c5010a6313fc267437586ce0d941ba841b04710e8e1d18d768a5b0ec41cf8d6c892f0e6c21bc017001e01d2206c3310fb9102e1868e5286df10dc1b7840d12422024205436f87a60dba240c367002e003c1b28433089301cc1ed440d89ce))) (q (q (ReplayFast.packedGroup 6 0x24169a78136914b138c87884310bae45ca450c8a51212138c45084f30a062414150814f02a62444353890b052d244615088a701ca0c4c136490b914a242427188a109e6140c48282a105ae0c84485873b1dae24440a7846301da04d2482c4e3001a007c18f918701d22412485c80f121222bc45282a10dde05440a9890b05ea4c44454833712230394453490b914a0a8442e4909801a007c8d980e31119229645288a1916622843368489115d2296006801f1142229433680e8914b138c2798503114a0c7c8c3890587f604ba458c20919e522962718897115e203c0668e19195a203c06686ef001a006c439813d0136022c1a8831318023c42450d1b1000604f244bc66d1dcd2236271828b0cda117c22e83f71cb10396072801f002a03ec975488199963c4243cc7fd0f160772435c4f726e1039600f801501f60392136c2a5055222a2072c01f001a0394071885d029e05440a9811310d60bd419082a5055222a419c833b1112231c0778fad1c121d3c1368353100e382c0e5871290d731141358c4090bb003400a801f02320394071885d01f621ac0778c67022630fa435c01f002a217407d800d023203940718811114e032c625810f187d2176172814f002a007c0a9885c81cb003400f8153029a097412d867501c9219608c86ef063e3c42430c88110e6194c441485d852a213e9cd8296909b230c15788fa907f20f4045880a907708849b641bb8d3a1a5c0dd828a85470a8c9d4482d8a523e1a356c6ad0ea916262b790768b07362468e8d370152363a296c5890a5a160c6b1482397d604d240ec22322fd1fbe37584d90efd1f8e19381fd25023ea21c3c41f070e105a3edc3271db607723e3ced91f511d1e899874711711f16075871a8f831ab4354804e8f370bfc3ed834a8f3313d4391478388ba47d422c475f84064cda3aeced71d8d1d5627b87168ea71dfc3a48ff28e33138c2798503051619b41fb91468e2b13d4271871b01d61c720dcd1571f5106be0d781b905e91c262b6864b009d1be625986788acb0eac363909d0ac9177628a82b90446145c28582e68b9b0c7490085dd1e62173402740eb8ae63cc42d880ea8d9b1a84887439380ca0e4a357c5b10aea013a338c5a10db9196681c828b05b20b5c7c887190be606ea315c37d012a100a306c4f32105003e0078ee88c13003c9274601801e39d22e4c00f1e01170e00786ae8b27003c86c458f801e4c6a0e8c00f03a115de00786708ac3003c866455f801e49e22a8c00f256514a600792328973003c7e04491801e326a1e7c00f22910e260078c7a86ef003c2e442e7801e481a11dc00f23f108d600791fc83d7003c8ed41bb801e472a0dbc00f237d06ae00791de833b003c7a24189801e3c820bbc00f031105be007870881d7003c075404f801e14a2011c00f004500ae2af804f0a6600ac0b7907f055a0a948718e5082df157c299802b0ebe18043aa87c502b20acc2c7416d8c5a06da0adc4f70d3e1c5a0abc2b91eed010602091168297433c14c817682030aa49b540578002015c63c8c0b034632aa03ecfcf02d901de11d8c0280af000403b805718f901de0cf819d1821015e0d08c08807b00f457385e715d900f62f685eb176500ce3158f80804b00cc68281bb19e201f426084c7004a00f436c805708f2052c1d6839f079e2ff201ec025006634140dd8cf109821bc4263803d00ee0eb41d28bfd19fe40f42d58a51276210c423c8491175901de1cf8ce0807b00cc68281bb00fa1304263803d0cb201dc143847a807b06ec26084c708f206ec6788025007a346c080814b98ea346c17382ed0b260dda080c03d004a00cc68281bb19e201f48108c9714761a3c811875f0eaa055a03bc6f30de215b435a403d837633c41c38025806634140dd8cf100fa1bc401e846500ae009464b90cb14523f2c51240578db2119c68d4025801e00cc68280571a2a15ac01e8465037633c403e800118fe1bd437986ef0de221345138a29201214a468c852b0a8a3384012875f2046099c34986bf1a35015e0198d0503761bc42f28a2900ae052c2f38cff0c62288a02bc5e502d60bc41738cb703d6170a01ec0331a0a06ec678807d143e00f468a856100ee1e7c3b38101192e015c0b686f10bda28a2080c4c1098e408423d40778c1a0e2464b8055204231d201ec00f143e00cc68281bb19e201f40008c7f0dea1bcc26086ef098e15ac4268a27201214a468c852b0a8a33843a98c63004a1e6c3068c97204201dc241815b17a1009601b8f2f0eaa009432b8158806706ec67884c1098e0eac11a81bb19e20eac03e86f100662f4464b8fd90a1600f435c8267050e06ac7de403d837633c40b78d150756000463f855d0982131c232847b0c1a3e5401e802b17f900ce1d5855d000231fc29986c10dae163c68c87c70f8a1d543f7803320f6318c63a8c3d01720a1c030875d0202325c232878323e62ff20b7c1bb19e20eac2ae807d0de6130437884c702de325c2bb84b91de20a143c186d70d7e2ff468c846523e6404c3e144b9837633c41d584c1098e08d668d847908ce287a0b7c3ab000231fc299805702de346c2a891ea82df015c0008c7f0756157429985731fb21b04728816f0f8a099c3f78234807b000463f86f50dde1e6c3ce87550f921f0401e81930c0e18242f18d0c879f1cc46704377992e) (ReplayFast.packedGroup 6 0x7e441e409d80ae0cdc072809d05ae054c0a682bd04ba096c0e5866f0dd20ce419d8321107a21b4420886703061bb418480ef1f5a09a471541cb802a3d2204ec6e900ae0ce419b833b002a007c0e5809d1109072e292805706760cdc28d86b70dd20ce4190814f002a007c07d877d1082218c34780ef1c4e072c8c6477d90c61a3c0778e2e81cb20f402b833b10da015c19c88410dd2039442246e980ae0cdc42340e580ae0c84072409d81f603bc45180150036027442b42379bbe072c6eb4195a5f61cea072c6ed04424e3c3a48f4080ef238432988a680af08dc03b8057032a1e3437786f101ca1e4c374865312be47549d1889c8dd3129445f40e58f1a144c29282370dde06543408d1880ef08dc0ca80570dde2564252894680af1ba43c68237032a003400d80e50276026c02b85bd0efa144c29286ef0d0201dc5ee880e80ef0534408808b0fda01dc60448118dde209468c477d8dde230c41a808b0196300a374c78d0a26149411b86ef032a1a044308d18832b20f411b878d00ea204415d86e90dde1bc40a6884510ce21b442c8847060a1354110832f18fe32dc0ca819f0efa462a408c23705be0d6a3c6c23705be1e3411b82df06b608dc15b8863108e1494378851b0d6e21b43478d1a846f05440a9823706262042417d1e505e908de11b815102a6204640882f4904b20d4329882e846f0c4418682f7001a007c0a6801b0136038c41f880b108a219c41e8f4709ba032c3a287fd06aa08da408c01523c91fe645d894b0ca625423c9c943116e194c4a340d38576034a35ec30f042617649d745ad8406082443f4537829e054400a801b26ca027c0f9833d10e10a8e41d88fe81cb003400f813b01c5034e0a78015003e054c19b884f089101d64228075054604ec06980e505420aec405886710a21fe442340e58a2614940698687003e0034071880b10ce2144065800d002a01cc32b8d47022a385a03ac01f001a0a8c09d80e301a61af400f80150b5a03f409d885d00ea0d641ab844901ca1e4a03ac01510ba007c2d680fd09be04ec03a9361102214dc26188790a0514de29b84c11e212046190835101ca204447288d709ba4f9a29bc0150036027c00f85ad01fa475429b4075801a005403a8355089220943c9c8d70926233a29bc51b029e14949b08f1121e21bc435f85370f2521e62648f191795217600f80150b5a03f426f85210a36053c292801b013e21741a8835506b20aec8ea88790d7e1814444879323ca14dc78848898866496243cc5210a3613d47cf8503086617fa42ec00d002a007c07e80730a4205440a988790de20cec27a87991f3e140c219920f23aa0d5c42e82f490f3112428d85250d7e10dc43c4449829e054c2244879904a21c64748ed511b9209607782a5103338340888d4a8f2723a444592df11b91af600f80150b5a03f4006801b116603c404f8dbb022201cc69645ad89be13cc21c87930a061af422d42a38b5a0a8c2798819115e137c412481990320abc17c82a309e616b40698513002a007c2928f7f10e21a1c281887312621b3434f80fb0dba3d8c23f4873a6be479a438c2a309e63dfc412c7930a06146c00a842d1eb1206615184f30b5a005447684df0872140c3c986bd08b6206423e8f490d9a23fc412883b9daa23d2412c51b002a10cc7ac48198d161a7c35388ff11960cbc9628fac8f2713cc00a801f22c21e4c30646bd8a3600547b44519a68e04ac7d842a3803e005407e80d310ce0a8c45488b301e24f3476b874f0f0a201c28c86bd237a231a35ec8a90d9a154c453451991520bfc3458519118e13d4366871b114e0d0413688248a330bfc0a781530a321a4c8f38889114e0a846fe42a385462122310c6931075090632782408547034c09e8867060a0abc40c82a3068b082476542a38d9a13d415782a3126a235c8d280ef0d7a224a151c2af064e3fcc76b8785068a07d40fe82a306824752151c1f50d9a13d4272889b10e2222c18d82a30a064ebc34586210e2d206619380d310ce21e4182851f127d16b62d6813c8ff308843fc45ad9032003400f844501d2034c2d68849002a007c00d887310f6258c36680fb11ca03bc04f8dba8d7b07f435e487b864e21e69af81dc90e70c9c43c91788b5b003400f844501d2034c2d64819801a007c22280e901a6206406885ad9152230c19384d910f6231c28c8889111a22ec2d688731db61d7a2d6c2ff029e083c18d93af0b5a16f419e86ff2526229a446d3e5274a21ca43dc8a901a6230c17f832702321bc427a86cd114e03bc13688250682469478888bb06364f944394825864e22240fe928e903f137c2814819819a034440740d381a6219419091b3230e46c418f88a109c6003400a801f01d204ec097808907fe4a8c40c881f11ea03444128201111e0cf407d88cb01de3842412c08919e5207e04484e3002a006c1fd850309e6027c00a851b1e760abc0688321001a36fc36d924500ea14b4656890d1e1633ca40cc8ed1162248a069c8a1001a007c071888d1032034c06586ef02a2054c484881f180204f418982f5066e0d4407288d2903f022c656887a81a70c0c06986ef261e1cec76b813d0626054400a81530036027c09b8c1b27a120662718915103e12742448819104a13cc4884915a72e04f2488c42d0a05242e21985029213003400d8cad0135)) (q (ReplayFast.packedGroup 6 0x7e44f801f108221b496f885e803f034c01580a101ca07d403b8153003e027444741538056211a04ec1f501ca028444f802b01a601dc00f85210a36144c29293b311ea148428d85ff19ed007e00a801f06b20d5c406883b01f633241358c7280ef0c9c03b88e51d8603bc94140778fe20c9c1a182ff06961e1476b815309b201dc90e87e3112101de29285130a42146c9d98075013a1a041608de91f5a01da0a9c7f10f3616f404c88d281a7227c072813910ce2104206885e805700ac0a9813e8057227c050851b0a26046410c88ed067e0d6406985a51076211401588a0867f054c0a242198f26054e44f9041029e005400f815304320cfc3da42198892227c10c813b0eae149428985210a364ecc4388879056a37b210cc5210a36227c292851327661fc410c87568893227c05080750572209410d8075057200541a9844910223fa2476c11906363c4244fc0a1042621240728867113307d4440c2ff1dbd21de26f890a8143149428985210a364ecc050821986a60d5c61d8c3d1e21028607280a1043223ec44788599f521f5676b87898f72236a10cc0e51c5a08643f1889e8433028426a87d48143028442c887681430864072878910b21e34050485981ca38b40fa8ede8f13251c47983090f111ed614b82950d6203f23c4c7e3113114de38681010a6d09be08c80e503ea09bc4228849042a087416487890f6a23b443686e910b121161a98357110109be137884491db219c474d35f266d216642c82ab117109be0728867107a0c240fa832106a6212410a834b06820cf43c2886d04de211a422c119001a054400a801b11d23c442e48357108a0abc42448e9898223b4474885891db04ec878821c91d31bc443680e510ce20f418482ab11c2217c21188e8805700941cd800d002a3414039802b17f923a60fa93c109fa21243dc82111dae3ea442048e188562832050c8ff0a42146c00a801b111e1814050917a91bb088439048d782320c44406483f907a20fc2e08db891a705440a6831b0389233e82f93c491970c4c2c94717a2da467c38b48c78c7616c431e47a9a45616f43d448c38452467245fc69b04560a6245dc4bf097a3ec495a9346887713a4336828b0ba2171438386dd05b2165421d804e916f075c8644277841e3c3a062c28304ee0312459c56b0a8e41ba458c7f50809196617f87491dae3b943c287b927260d2c30b84fc837706ec3368658915f0bf43c287871dae1cf476381090249163e15c858e835f00040d7462b89de18aa28fc2f90a3d048e26d81229153137c2c5470982a61c223ecc61f0fb1225e2748896914f00ec817484b861e4c2a213c337084d157e171855e85bf0b7c42548a38b9e48c2450c00118fd09a61958268913b1bbc95442d3859e0b4a165c2cb19110b9e19e82e691370c6c9d0458f867a163a449c2cb267d154615c8550849b0004126455f85e2157a442c4f70f821c6a42bc4fb028a0aac07284d309a24f8442b8a2f110a3b5451a888d89ee0c4c19d87c4910b215c27d836a90af0aac18984d1272e4f840728857110a0cec27b87c4910b22142528a48910b3b54432c4a514a1218e76a8a3e90af4e5c252848f147520a6115864c8f8b1f147cd4739863e3c242f08099274a096490142ab89aa0aac2478a3c855713541558a190e72294c3d284a5149d1e9619d91a88e7313541558a1909560cd476a84232746292c25284a30f4a27945278a270bca084435ec42f24b10aae26a84d712f60aac5298ed522661ce45258ed70d7a1e1408782c88e7313547638ed70f0a0c9c26b897b1daa108c52586bd208a045416442ab89aa0c9c2698a33087212ac27b8423026e1d343a58ed70e521dec3c28413070a11e48b0868b0d621a7c0768a09149e0aac13a82cb0e7120565f3829a8d7b07d40fe820313ca27442c6c187271109ee40a858d04f6039435e4237846e380a35ec30f03ea05440a681bd01321af2406c15102a61bc419d82f48d7b203444f86bd04022542406c1f502a2053418781bd01124ebc2de929d101a1af4100882890a31bbc9bb458d902a053c0a88015029a07d413d830f0b1a39940de427b909220540fa87f1063605440a6827a909f0d0417a481583ea015c9a24757910a213a072ccad001a006c072809b10ca1d5c1a9805681cb1d5c072885106a6219409f479386a605123abc14501cb039418f92a3102a0394432885710c60d0419e8757140a252c5ec89548eaf0cf43c9832104121d5a445c4e30a0521fe0fe8eca90f3252c4af92cf1139218e40a83432556086c42081fd1bbd2056072813b109103963f88863102a222c484887f01ca21e46d4488b811632b443b48858662223a43cc86310fe32b410e486390fe242442b851b0a26005400d88790b4a218c04f93ba90ff2424452487986b22142438c329064a228a42ec33d053d215e3e8807481cb05440a681f510a2039418e81bc90a305440a68313037a015a427c88f11ea4b3c47f47cd88421f3241dc14f061e0d4c64b8c951e2120960a9814d062a096a3c9c2b50f2520460a781530d4e0a5a364c64f0d91203e8cc85028fdb4dcc9094793855223823c6c4f521e11df6358847c8dd313d48d246c9818e4fa2337c08b024116b6218863c84db0c5c9f541cb89e21b22072c5ad11ea081c43b409d84da229c15788ca80af015c04e83391082) (ReplayFast.packedGroup 6 0x9421c8695018e044c79f83f907da133c664829d17951a5609d8715094e1a5238ac319121e206c76a87150826246c3d1832d013a3ebc36488e68d2b04ec1af8361102225344188ed50e2a258432387a3013a1b2434a481186c60d843d293971022259441c86eb10774b9426e90ac90230cd420946c99dca1cf497286c91dd90c8e40883191076243c191883b0632125400d89069077129c191483589e64032416c93d0926245a406c8270926206a2ebc41f08250c8e191882d06860c642eb878d21e204f41938137123613cc3a589070e4e03c4244880d12062344603851f115920b618c89130baf107c2eb43238646204621285d68647253418c890f083e0c8c40889568647138427a8b4b0c22237c20d8323082520ae9a680b6904b12244834813893a124c48f48118652104a3e6c493094e24e229cc5790a711dfe24e849f122518a6376836306c21dfa2c8c341067d0f461bc85910c9e488c79485bd07a23ec2268c64f0dfe16f49114319885a13443e6831909c60d7c1b086291202140c279894101e2191c21293e112ad0c6626883190c52106c2eb47ef863e0cfa2ebc32708270d7c1b087ee86330c9c40887cd09a20d7c1b081370e921d3439e8729082610944ab90f12546175c45284bf063e0c6492080891072232489c893290230d7c1b0841b0fdf3d5409b47cd86be0d843f7841b0f991fbe3f784d109c6140c279880b066a0d7c1b081370e9a1ca42098425091224da3f7c4d109c6140c25f84bd066a0d7c1b081370e9a1ca420984250fde2494405d3e10ff34a8c18f813c8fdf32b43df9347100a3ec23f1c2b5002d1f3620987578eae1e9a3c9c4b10eaf1d4489944d1885a134226cc4b1064e1d5a268c8690fc6134426c84df0a0612f425f84f50f26137428c88388f271f8c268886909b2137c28184f512821bac1b1836109621c363a891e089b31bac1b183610e1a1e4c48f882709b242b48ae47938dd60d8c1b080f1091224cc41084dd092a1ebc3e289290e760cb436687cc8e1b1bac272813b0a0613d449989411202136407883270f8913463f1886906c60d8426880f10e1a247c3f792248e1b1f8c26880f110d2137c28184bd097e2044375836306c2137418587af0e7622ea268c3350e1a1f8c43486eb24121f143a784d109ba201c28184bd097e202c3fc881122d2204c3c9883110560de47d885e300be4142409c8690dd60cd43e284d10a0612f425f85190ff1204628c8826901b0d8c1af869308dd202e3fc835d06be0de474b47f990d21bac19a87c509b2214a3f1c4f321791f36409915d11a91f161b1836109621d4409a47c189e61e6a3bed1e70f0a3b5c19388231f5a03b43be88e68ebf1e143af47b585fe479a3cdc4e112211e4e8ba88388eff44fc8b547578ea204da38ac35f06c2104a357c30d1fad1a560778faf16a90936095939501d106b60d6824c84ef061c16c8229037e09dc02180228b931724255886e8d030d841b1877e8b23139c9458eed018e1fec96c85908c5f172c02745e38b4210bc1f145dd854a0aa458245cd962a2c945cb86571779172619984230bda3e3a2e1c5d90ac5146e17d93c089db0cec18984ed0a35170610287cc8b2711ac2338e328b1f044c6a04577808e4ba22a8c18703e514de1708f128a5338cc2338e368a4b149406580d1134914964cd80cd1615148632086c50d29056695d8158801b0034465443b801a10ea0ddc00d0375146e00687c48a2700344464511801a2212248c00d1059112600686ae879f00343e040eb801a03aa1bbc00d0b990cfe006871485cf00342ee42a3801a1442148c00d0521003e006800e84f70034317426f801a170a11dc00d0b2508d6006858e83a300340e84219801a15da0f5c00d0aa106de00685288357003444e419d801a12420c4c00d079d05be006837682a700341734151801a08ea0a7c00d0469053600681ea828700340db40e5801a06aa069c00d033902860068188813b00340b7404f801a013a011c00d0045014e029902480ef17b4369407589e63cea02bc3331dd500360728867001a212419382ff04f63b72006c867001a05440a6805700ea0c3c04481bf0b7a01dc94e880a80ef003402b809900eb00340a8814d20ba015a00fc7c71ee500567d68ed91d85003600a88990019006e27990f0801b007c00682111091005600f800d00ea05440a785f7068207cc00a801b013d01d60728963003e003410880e511f60ca40fa820f110600ae76d92c0801b0394006802b12c63b544a8402b801a039400f8951005601d447d86f1068223b43f8407591f638b4770402b801a039400f820d110600ac4a8842b0142470c41a400d813a01d4151885f01ca007c2908513001a006c10685e300ee028600f820d06b209ba04ec85f003e0d04378802b09f602740a188ed0439027600f80e50a42144c006801b11ae08342f18077813620fa03ac7cb0057007c07285210a2604e4015807506ae203410685e31a16219c41e85c110bd01d600f91a703c20d0437880e503ea21242908513001a054400a801b0fe223b42e485e300ea01dc050809d109a3b2a050c5130a4a1a043fc8e04813b170470040778a26149434088611c0900ae09c80e503ea00ac03b88ff1102258a03bc139003e0394015886710920bfc29b402b803e0394106813b1016219c41e87bd10bd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e3c1848b2086330c6418ec4a515d10c660fc84a515290b2e1889361059603fc168ce3101de2802165c9dd03f22722158c0212796109a13bc16f04ed0a7634e801c85170c7419f425fa6761c02102d3bd1f5906ee15e92ac83570c34111915f024d050e26e873b0fe6210c638414181ae4d1a093c749100646f4904868b01da0082092c21326c103ae237814309ae0d8c1b0812701d61bac18584b10f021d143fd8eed1ece050418c88ee81d7049c09280eb08de24b424c848512b606ec49e412781d611bc09386eb03561044075893d024a06ee1af84188357123c237412788de123c0a1836106c611bc26b87810ff606ac093864f1dda12c43c58751024a03ac49e81bb05fa0c9c1a48ec7056a03b4435895a837703ac0a1836106c611bc26b87810ff606ac093864f1dda24f421c81250832256c2509347122d06ae0a1846f09ae0d841b184b10e8a049407580c70b663b2424784a50832256a093c14308de135c1b0836309621d44075812705fa0c0c18588fd118a097c7d688e6824f117c0a1836106c611bc26b87810ff603ac09385bd18e20de483889170872122c49e4127828611bc26b836106c612c43a2812701124f0c34087bb09fa106c7bd414182860d841b1846f09ae1362092c0eb08de0b2c0a184d706c60d844b286eb061616cc25887810d02031c3a287fb0f76049c77686ff09fa02243278f670b7a106c8b7893281d706ec0a0843909d2049427b820523ba0a2c383866501d61d5435681aa81d703ac2248478851713dc16b82dd0e3a4764288420589ee10e427486ef0e063cc433b82d705ba14448eb871c824b050427481bb08de0b2c10289610942246c09280c7250904960a182cb0f7e232418184e908de135c1ae836306c2049439d873d0f5e1e1c1688cdf18c20ac422b935b120108160a182cb02821efc4648303088a06ec37b846f272e225c14590391202031c18e83271dfa081444341418286047c14e814106330b2c23787150ea506ee2378513063211bc3c9846f091e4e5c165846f02862504478903903760c7449b85c110f90c66252846e85970b2c237814309ae0d8c1b091d10f7613f420d84a509460c643a98913069a25341e893e112b50c6619a846f0286135c1b183610dda128c24d82cb23a21eec27e87810ff6200c38883190b8a240c48793970c1631c448b45c5828611bc26b848f0b8a1d148a6849b063218a449b88bd0efe249218cc36306c211bc0a191d110061c442f2870f0d16135c37684a30b8a1d148a682cb06861eec27e841b0f021fec303877d0c9e3bb418c84370b420af431d91c5042621d23bec46f0286135c25185c50e8a453416586e10dba0af42d088ac859711bc0a184d70b8a1d143be82cb091e12948a684a311e223e445588eb0eff19d496e477d88de050c1b1836123a217143a2878705fa0ca41a481131d911c362ce863c8ba319d412f45c5828611bc26b836306c21bb4258443b84de1b7c2cd92e7009d0a2e499896512ae0a2c21d85d10b8a19ee3518699009d19b615b92ac8b67050c1b18361107506ae378871d0f2e0b5c0d584cf0b663cc2191c2af064e24120a1c46f0286126c252848f104220c44138439064620e43d2886b102e19b438688368cdb13a43368f6b0f05050e19181428597126c477414382860b2c24d8932859719ec0a182cb0ef9144e24d848f123d12361e785110eaa0d042ba85fe85970a74165848d0e2a0512165c4f10a260b2a047c08f012a008a3bec49b1259050e33d8143064646cc4b2848f127a106421c91c109ee231417c82af0ef91d5e7948402828719ec0a18411894a256a0a1c67b0f461dfc25284a31226050c4a685e708421d5c20847a3894a1e4e24789388eff13ac252848f12b6258449c841d0a26230447c82f9055e13dc193882301da03bc80686b111c51d4e24d84a512511c5624d848f12661e9448f470d89aa1bac1b18361064e1ebc3e28785021e1ed2246c48d1272126448f448d891a1214494467b89aa1bac1b183610846435427e45d7a7c20512191c335064511be14e885a883b13c421c867b01be117220cc93d0f4a23f21afc35f06c2056c19385e508323d4c09b441186be0d8420844138be6056a191c42308250b2e14e814484eb0b2c13a431991d6243c9f08916853b0c8c222829d0632204c4124323853a0c8c20e88f10632124c475441d883a0a7418c813b08de2504249891a88df027414e8319105a0a74375846f104e13741b1836109621d443a28fad1f5245348db88d9112a22d443e820d0cfd11be3cc868b06c60d7c078846f0e1a1eaa20ec29d06460c6420e88eb092623c220ec41d053a0c6409d880c883b107438a829d06321d4c2eb881312051d4e14e83190f9a244a2ebd39706321d4c26e8917066a175a3a9c6ed06c60d843c9441d8e2a0c8c47c88ef053a0c8c478831911d60d7c1b083350ea623f49f188f70bce107420887a70ea23fca3a9c335053a0c8c47886ed06c60d8426e87528e2b125414e8319120e1b043e64695865603bc415429d8e2a0a7419186951202104c1968faf11991c5614e83230d2a240418c88eb0f1a107447b469586460a742798ed521e223da280c3e7009d0a7627990bd09e643c418c829d0a021dfc3d2849d121e3b5448d45019206129c49489250f4a3b54499429d8a02106c27990f10632) (ReplayFast.packedGroup 6 0x50c2e9873b02a23b5c7e882bb0c1507be2e0833e839b00f40cc804b0dd20844218897500da07340f2c1e50e763b5c305867f22660d3a0f2d21302862a6433f82d0839b066401e804b042210c403686e9067225d418584dd0816050c39d87451dae1ff430582bb26c20b6416d81cd0b3601ec0f786390be205440a788bf26d20d9c0f280670b06097e84880fc83df1f640c481ef1fa60a620e6c63d0b7a062412f4179a2662a620a1c4dd229a484c532406d84220c3c2ec81870b8218e431e81bf0bea151c2d4404b833200f44ba804b00da0f443c681790286484c39d8ed7069a09a42db41798862084c051831d1bf6377c3a480ad25a9050e54a92ef151101b602584310f1a01b4051831d1bf61d2439e9213083e2a02036c4310426176431c863d0ad6181428685a88097012c28d83d100da0c743a4873d24264574544406d84260732025c43109c2012c036831d0e921d3c39e88072426296c8a88a9880db028c18782130bb2049431c863d01fe15ac302839102f201ec2dc8ec500da160c0df809701224bdc88d82250045012e27a879916960994051807b0b8900f60cc8975007a012c1aa839b085a0f440a184191f3e17ec2128dfb1f26448c0f28e451cba03bc7de90771d4d0d5602585c900960d543de8f9f0f3217ec4e4802506720c3c425820d030e168c14091310a69168e01292530d76168c32582f50a6b00a465a86151a050d561aa833f861e083469287490c1648dc5db911f067d106676a85b6869f2edc88f8b2282872ebc9778b8e8097012c28d841906aa2a4c9348bb28097012c20c835517662dec549913300e20d3c76b814286ab1ef41aa4419861e212c10692371a4a0aec3a485e286ab3b5454c404b867213d43cc8b4b0d16012c5bd8b4300e2107c1029313163e07d43e7404b89ea3e947cf81d10f32454c025837f00f614d450f404b89ea3e947cf81d10f32075c8a982651696009402583391f2607840f187cf01ce4eac20c87450ffa3bb4638864f0dce18041aa8615196a0bd2300ce210212392220cc4dd229a4574589404b9ba237d46ff83ab214500f64ba81990096028c01e84e109ea24443cc8f9f241e4d2c2dc850d0ae640cc19d86f10146454c2d18e011bea30ec6ff86af083218546ef835927760eac5be45b7976e4bbc5c9404b8096028c01ec0a5007a380a18ed1331f522bb2025c4e109ea3e7c3cc8b4b0a3609942b9920f22a640cc2dc85b700963d1c39d8ed70639012e0518b4b0112022c043840900962a4c52d8a6d09322a02025cb4b06761bc418781c50e2e01ec3fa804b00da4844300460ba266178a092c30f02490d361a685e39f5a2d2218ecfa9063917265bd84a7175d17166e88d3d00e2428a066c0cb019a2c4a2e0c40b04220c3c2ec81870b864bfc31e45b381de107c6e5451384264c72214c4290a25111e21984468b0f13a409e4569819a40aa28dc4e1085a18421e8c42d07a1144e03885870e6d13a60cc813b1421136689680b289a3176404c929a896302b46c844a187b215e49224499840201c4214869489170de42f14485841e1632237c099255d073e95881ce888b080c28d41bb841a06ea20ccbaf223e2c7a208c4230b9106660cc814486c70aa4925436189a21bf21aed3a317710b2e111915e84d33d04134899703570adc0d542699e82265c559911f15d1066651b813f03320d7451e82cb041a09a2165c2cb09aa0ce418887cf26c228e421588e109fa1ee476b8fad15fe29b418281870f510d760cc8a3d147210344ee42d58856430a0ccc13f0622066416a8211147e4c741ae82cb193e17dc19c82110d3a0d7e34b86d924b6157c2e9863486bb08449b082ca867f19b459142d5833204fc51e82d506b212944ee82d5042607d41ae833f14750d7607f8fa90dd6028c50080ef1b8e2724184835c867f28fc7fc86a10633189c37242d589aa0c4442c8aed084622e485487bb01de3b9455e93610ad20c620e6c5d91f4d066609f8199039a0b5476a8ba885ab084c9d1858d15c9073616a835303990c6619f8ae885ab066409f831905a90d4e92b87888633084c2c642d5833204fc16a83190faa0d367a0831d9f5a2af218cc4d504260c449b088db0f721eec76b8ecf1dca3d0490491bd15d21edc076868b00422aca16ad3a315d506660cc8a3684d30b544e441998332073426a826905ab238451c42699cde2a4a0e6ced51761064607f8191168d06660cc81f506b20d4c10882d5039a28f44e48309063227743768f4103064554134868b094610dc59c4319869a277216ac21106a60d640fa82d5147a4f54184831d069a03fc2528e3901de2d1216ac1f504220d4c1ac8a3d13920c244ee834d22aa03fc34584a31c7210dc85141cd86324f540e682d5061212943768ae9168a3d041aec18304d107361508337039a0c2418e834d866a1bb47a0818322aa1a2c99c41cd866a0a845da8a9715d60acc0c18f4126462c820ccc13f062207340cc82ca85ab2ed45ec8b4685a329b45ec8a948597129451d4199a6c2102c07f82d10dda0cd44e48a01147a27c41558fad061208843a4874f05aa3b940cc86fe839b04fc16581cd06390cfe3db8ab2839b04fc1658319039a03fc71880ef094a2d120e6c13f05964f5418c833703060ccc376867f1e821d243a691551bbe1dbc34587e9039a05ac14f821f07a6)) (q (ReplayFast.packedGroup 6 0x13ec05280a3114615fc21a855506d5172633d86e48aff108c6fd436b8cf61424372417fa1660c3c04c93a502fe061c106884b06a306f42a686d482ff42cc187866126c21e9405288a301464e942778099023213ec2e491e901ae0dac0bb817f06b61b84171889a82ff1e9405288a306d619b425f936f0bbe0c3c1a8817f03521c440de858305d210d484c838d194e14242bf472f89a61d1a330d0b306b21e9405288a301464e94277809909f617248f480d706d605dc37086e50cda198422b8509097e333200cc01926a203a2396d30d20a115360e1854d03791c5e0518dfa8e2b3ee487d446385a2168a07cc17101f2118a043c023011a021a388c01300b6017c23f867b27564a5a2e4c49b0b911c0e11080cb27051c061e183b71ac91bfe1938bee8c3709bc30d46bb88724312356c3d9007e0f8234ec4f723491a5e31d86390b2a05ba34ac0f901ee05da340c6730b361b9a33bc5790ada0f821b4c67d06d119b621c847900d24032332c20903fa278230dc69f0dba168430d455582ba19cc2cf85548cb71ac414d462989ee2d2a30dc43909ee1a7c43587551de611e21b5c6a306d505de0bb80910045182e88d9171038918063788187109d17ee19392d68bbb01847a445c993b628cc2068a2e8b6717742d985c9166d178e907871c8bbb16cc15a82af1605173e1548b548b930acc57e45c5942e0ab44fe45b9845a145c0be45b7896a43da2d9c2ad0bb916a6111829e8b47177c2e7804e82ef05dc01141a9a2ca06a22c3c6050c69034e1f480d28a6b098c36b825a84ab1b7412a86e48a1b000496d45098b32167c02744f18946126c5bc44e99c7204346b04499887e11f220cc10d1aed0dae21c826f0cf60da61bf812882ef05dc3b24355890a1ce2046c08d06a90cfe252849b17490b560328022852313ec09f80838056020c9f081ce833b004c00380e8817706742f983a28107073c09d84190056020c0e580bb01320cfa05dc02b039e02ec278919b0106072c1fd8e6c817700ac04181cf027613c41ac8139233602ec16a81cb07f609d670e81131d09069e0838e188107073c09d8083017604e443190c28177073c09d802b272e0daa041c1cf04ea04ec01584f126b6466c2a4823b0b96020c1b48255017619940e88491058502ee015823b034d020e278935b0672466c2a4831302321bbc1ac92f3052202ec17a8083277628ea148c491242e0a4213ac0a3005632b413a843d842e377a0d3cb91034e2eaa20cc423084a2ea21e8c1510c71073e01587f9039d0b260b9885c839f00ac1e882c9064e04dc76b8785083226b417e8cad039e0d2a20cc2c9005605141e88327026e3b5c3c28419175e0ad486d8739152510663e88cad163e0c8c54942fb811633ca164c3d1059200ac65682fb1f32200217dc2fb13150d1e216837907b50b261e8802b028a082420c8347064e10a476d82c8885332b401543478fa20d1c8c385bd064e082430d434784120d1a20cc3d1041200ac18f81450b2232b4051927c87a304f45b183d11daa2d9a1e8c02b063e2d8c0a28591195a2b243678a78868f0c9c09b8b231dae0be4157834685934b0416482b515290d7615a887e846708cc9c743558126008a17dc2fb1dc108ee18f91b126b208ec32f81d10d3a4f7a1a7c69703a1050621e814083cb17ac7f841cf83ca073a1a6cbb3229e2d0a0e6c1cd15310cfe4e4820714710c7645b819c84eb09d4573820714b509d610081f915250796101820716c5073e53c82091525073654a868f14d906c64d79353136506a63fa8408832306a40d882f482871cbc7d4402b805628f200ac199005600540a18b6503222ec43748bb906523b6c1a592c105fa2a5c24289b0832300ac0e6802b02862d940cc8191084a073a0a1c199005600540a182110dd210c45dc91330e9e201c7368ddf232a103c2f28e6b0b1218ea0e7c51b0d9a2dfc5a380712625050e0158199002a2ec40a181cd9daa2ee20a1c6f11f3e1e6409d85e5028626c454b842501161ccc39692a6802b00ac575835d039a06640158014839b00ac5b2802b15d60d7401581991f3e17940e6878d176107360158aeb033207345da842916fe10b405181e4839b146c3668b7f09322d1a098c1cd02621a2c3a68ed7003a1dbc3c285e5039d073619382a901de04c43a6874b1dae1dbc3bd878504e9005600a8b470d9a06465da8179856a3b2a0a1c30f109608340c38cb505020642015c1cd028600f40cc831d064e05e4101802a85b3080c193802a82f32a6416c87851dae05e218ec2ff063a080c76f431d8dd20bfc7708a9286170224038841f01650b6699b82031391073601e8143039a1fc2075c65b0fca03aa168c6f31ef9073619382ff090a073476e426986821bc40c38265a74a026418d811903de071428791bb0493011c0b441ef82320c6c04c93a505ea09240e241cd841228e20a1c03d033209a40f784310286296c19380a3039a04dc1328ed70ebe2bb2134c03d033207bc21885d9064e028c0a181cd026e3b5c3a78785100e09945769195266e17940fa863884cb146c3668ad101fe16cc55e41ef807a0bfc0a18ee115cd07962128dfa81d703ac28441cd864e0bfc5748137056a1f720a1c7c72469012e2198610807b0664274858712ea00f4218804b04221ba40e681ef03ca10c437481ef0422102c2d08fa71112) (ReplayFast.packedGroup 6 0x66414843f5954e1b3c5e14199a16600540cc801507ea104c9f080351f521d2439e87c509aa128c9d18b8b0f62108606f9348882700549f083f508261f1220ec1f91fe10fd627b8f9b0bca3ea43a687290f8a12ac4124199833213ec09f80a3006a13ec1fa80df2692108c21a8dfa87eb216426b419989f604fc20e863707ea17bc25584d3033217ac21081b88bdf1d1c19f43f589f604fc8ff84f70de217bc21c85b52472037c1fa8f3e8bdf13dc27688590bdd18762118fda8bdf00d426bc49b173e1b3c547444585724d8a209c4d509a64e8c5d34363a7462daa113c2270d3e104c0ad85ef0a22013c2cd86dc83f713542698b9e83334e8c5d041438856050a00ac0150c3a00540fd81990f4a2aec1b18ab527c20d4c55c4363802a18740cc801503f61e9455d8363157213547374363802a07ec0cc87a515764e5c55884d31cdd07ee00a8aaf064e135c4ca819903f61cac55c82ff091e0d8c5598aad0c522aec00a84448c3b123c55941fb802a2ad40cc8aaf002a135c4ca832703f62ae426a8659026d07ee00a831f2072126c5584199802a129455b4015833213ec31b80150c3a13ec09f81fb2382135424d874715c500560cc90b30c6e0af418687a5263a07d4247801483f718dc24d848f15c247045754199a16613ec09f81fb094a066452f8361891e1eaa0ccd3e115ee135427d830906c22b0411182b703321fcc24d93d324fe2b7a0ccc3371dae37640cc8af886c313540778fad0aae1d243c087af08360d820cccfaf033107ee85c81fb094a2bc457b88e114be1eac90e848915bd210e5308af511c22bea0ccd1e10331210626a84d315c1052e0a5848083f71efc3d741e583f6079230ec48f0331069e30e81a688db38c4735846d1ced16762ce927a904b108c20a470d885e1c321c3c387130d089634689a081b3128436e40c1844a0364060907086c33b941b047b19376471455546df8d364b9a222c4d50f56295421184448be70c9c3d84501a51a3762202c6a11ff21b7c2f785f304dd0dfe2028f7b06fe1402380c8410e022092420c3b1077a0efc6b3483f9ae60eac6b6483d80d203f241dc573009d20e64f98221140520de21c85849063004c0039300831f063c78f4381880a101c1c083e9004520be829829e86934d7c1a4482d88fe16dc2248f30901b203476845d58b36175431e482b9efe1842413d3b5210d208e4118390853b17cc14e48259d320ee46b94823872615d47a781ec90430f8c2b783da90370c1446e45478a8e098a40bc69f0039205607688348923142c2f9849090274e5c01542cb85720b2a289c30f0a25204635286e4901b1d3c403931e8ebb0adc86940cd819a267406889a684af224c9c741618c0a03a207cc6a7067a046418b82b905ce088c113875d01f240a402780f7046a2b6c0b0802304ba063412b47fb864e0d8a3aac5e50ea910fe21f92048fcb3e149b047dd8f4a05123ecc33d1fad1c0e2fa870284ef000413b475d857243e226bc2fd0fb2135c8f3873b021e1d723eccec905fa135c08991e68fab39bc53a47cd81de0cb43d347c786b237b23dec6a70f791f1621181428f7b0aec21b47b789462e2a3d7c49b094a2b7a3c9c6a70576205482d475f89461d7a0d3c1a71ac11c4624d8ba08e07165c31d42658636099226bc4d7115d0fae1f587928d5f1c442d5450d86061c0a12bc2570a1902ee28a80ba807b1bdc01e432f866e1aba079c32f01e50f162b983c485130a247a547ab806a0a423d4c3c9213d188610692ac85cf0cf417342df85be48fa079c0f30c410a8e18a82a28c37186c0ad47a7819640aa30dc4130bde186a00bc2a9002d07de19281f725811e8e34591768f271e4c565820714b11e4e10081f914f514461138673009d0fae10481fd04062972155c20d061e0ce41ad8187055509de0c38276806b42cc01a8351909608340c3830f09f60aae09f8265a74a02641a841f18bde14420bfc4e706fe116a01ac0a309f609941f5817f085e00d20bfc265216632b4187817f06b60cec155417fa16613ec0bf826523fe32b40f882c31f5e0aaa0f8c67f03e2464c1554035806a12c21f5c07b0146099427d803507d51e2e30a8eb284fb17ac5e24265a166084c27d8265195a0aaa132c2130de213dc19d8faf0e361c7413e920f027e062c13241a7834e38e23c4caf10bda2f123c0c4a3094a2b5235bc6b708fd1dfe16f830f10a907c618780a50de20cec1ad81f10586062c9654511867614423bec5750b0d1d966fd8ddf015e34f2258cdfb0962377a0f8c0a5241e07c213bc17104ee20ba3a9c1730ea51d7e7d68b3a84ef08ac0b982768b0b1bc42c2456d894a126c518438b871615b423f475b896640623aac4f725711d4e359829a8d6f10fc35b4751807e00ec22d4739811a04ac07b88c28e6f19ec23e41c3a5fe070a0bfc17f21711c4635181d70b4d1b5630e8c048cf7444423c4661841a061c18791670ac5163e4a481150b1d0aae21182aa8c1f441c23f42ab855613f40a187b913c246bc4f3460582361d6a0bfccad02fd161e31d88c70c0905fe859817f04260c3c2c3835b05c64e222c6c6d90c79161e859817f04261e942c690b3042617649d2938908de1b540c591150a16161a2aacfd10c1d0fae6ef8d3d015236421b5c1111b81021e0c5802307d6021a0bfd0b302fe0af411381bb0f4a))) (q (q (ReplayFast.packedGroup 6 0xc8e328865513f1070e30f81c28633489c0274139802a04e2189c69b1051035600a80d484af0c14375822125323b42124c015140508ee00a85068467060c18286eb0ed608ca0ccc76b04ad00d60fa8d24802b42e427d92d1006a0d4c11d80150492066425284a306264f8459880d3161d0c4e3958b06806b08ec00a8249033200d425284a31666034c588423b86260d4c00a83130492066485993e10e5e2c6a00ac4fb25a20c641a983190492066401a801516122cbc470823b14d50c6627d92d1063209240cc833f064642cc9cb82490332129476a8b2a867f0c641248199006a2c2459a9397094a2cca18cc31906250c8e76a8b2c86330664124872f1daa2c5a189c249033200d424d8b1c85f3082452642498f96092419a88570c390aae76b849683a74d240e992dc849300d400a82490dee126c15590b306220844247803d05f24d8418980d306321ee476b875e862700d451a42f989360be418284d5006a236c3dd8ee50dfa193c96e93b085f300d42528ba485570924182849b09aa00d4247803d0f560aac21184fd0f763b9437e864f25ba0be447084a317090be601a92dd278d0aae01a8ba111c22a42124d0b3006a09241558b5904420a9401a84ef1f5a126c3a48ba70eee128c5c5848f06f21eac04191cf15564b74063830104810aae1559397006a126c51a42ab891e020c00a80350286126c25184a517122aa45d28b5725ba4d2418082a504423eb43279384849300d45298035091e020c124939705760c4c2784249806a219211dc31b030e4e9404c820d037a1534124414381320d542f08562802b42e411d82ab02860be400a83350646034c19f84a315ad0c8e191833f89aa1872191c4a515ed005611d82f906c2123c0418015006a2bec53084d5094a0c8c211861d15f22b3c854832d01da1e4c56242f984760aac0a18fa91dae1ee417c80d327460c6601a842309fa13543db42f99f523b5c3dc823b2746236c01a84a517910aae11d82ab05f221043a342f984761044155c0350556126c57142ab806a3ea476b87b90936236c5d3423b867e050e0cc814304760aac18c87ab14ba0d7c1a8801506462b2c25282f886bf050c155823b0e5e2b7218cc72f15ba0c641a8c35315e50c6600a851f260a2b2c17cd39715e10aae76a823b8286005401a8af509362b8c24787ab14c2210c1808ee1094a2b3c9cb8af88287104401a8143165e1f1426984d517422f1c17c8b69272e12945e2414390ae050a0ffc1ff003d02ee07881ce806b42cc01a8351006a13ec05d87a507ea08ec09f40bba17213b415580bb06be066447084a514d102ee15580bb03320c621afc1990b950aae289803509f60aac206835f0856129447089ce8857123c015835f217210ac252857f16aa08147d680ef0d161d342ab844b0e5212ac293457f89de0464358849b0b0a10e45d1435fa172123c015842309ee046405d86f106be135424d84a509fa2e743dc861d0b6a1e8419683e5082a1d54502435f81760d7a231c187041a0c3c2b1934108c500d601a851389f604fc276c4ed09ee1ada18cc4a5165500d618c803507e90c6618c840d8f4a0fd6247802a863302ec1fa840d094a238418c440d89aa12943e28af087eb02ec25283f515ed0d7e2528bc28633103452f40bba172144c188833b01760c6464f85f70422460c1af8b40863342e428987a501060c44051831901fe4bb2289d3e10afe42e401a851304264e942ec846f222a171c31e457fa17215fc34e86b68aff06642bf801510b2172e2528b308aff0cec2bf8faf232613dc2f2871b0d1612942e582051581172e26c820514e515fe051857f0b8f10bc93844d983f21b4a112c4d91f59050621785ca81a71684217848b06f205041ec805f011e3ec406991c8836308940d841639fee058c097443b8b8e06248cb843a8b9716841bc84a1086d0c7605a912d026508662fc8219063a1b822e4cdf908ce37ba02dc05b01f910167fc82bb26c2189c20243199ff20aec350831926c10be617c82af0dfd139e31c85410c7510fe8d482e1087e0b5c34f815b105a16dc3358706844b08944dc869113450e0627383808a2b174c386419180020642285cb7516e1124628a8490887f1a6421f40bb8a1602ea126c24d01cd056629e815886270c4c00693591f2e172c2cc85c885cf018c173459d8af241da2b6ce4308d23a92210c50b0b39102e2af85ba808b011494d42258d2608921bad34306e90b9e82f817d0ae20f820fdce4508d63ada0ccc4fb028a07ec117819909f6188410685ef027d054e0a8822305720b9c0a980e50abe442219fc4fb0bad07ee85981fb045e0664205856d09aa42e424780830d3a1d1c19f8421276115b60fd93e1045e066420590b9091e129424d856d010610845d1456d894a128c5c341fba16642e435b90b90c8e15b411781990f4a470407c86cf03f61d1c38846cf8f02135436788e10fa91e063c084d31daa2e9a3c0c6cf1cde2d62367c0ef0856155a323c6370adb13ec2b6813f01be191c35bc48f0105191e9a48f748b0b13dc23e84790b0a03b41c283e50c8d19663468a0a846b0b9c3398663046a157c0728151221118a672284691d4d17be0c3826489af080c4e643d1885e1c0c072870d07a110d635b847a8827143c28586be8333123c0cc4291a71204fa12dc67f04b600040c893288333) (ReplayFast.packedGroup 6 0x89c31282bf0dc9072e27a91a501061b3417f89ff05520d0c92f85f2833b1e3405e86c50d9a27fc154819d23560d3c041843f04d2072a21fc2a90bbe072e77d8f0b0be5067656b8b9915a502f6272861102321b3427a86f10fa246c48d991870cbe0fbc1fd84cf039602f40ce844301f610fa365d0ff0f9d1b16366813113fd1ade306866d211d1ace19382ff0c0e3c2c76e46978c323aea32cc11f0a4a4b94587465780e601ec02f83d88297088c19b814a82ff05fc7f5462f861a1d72227c44f0ba1178603290b08ba7174c2f043538baa054434b433f86a60cfa30ac08b03061d0a2f1c139028a176e9f084f08baf15fc5ec85848b8b1d243a5877b04e644d4390453b978a453c5a84323864614ec527418f83d2063c0f64561872215822d2c5070566123a2c9d2e3092d038e26e80e28a771bdc1918a310cae27da295c33d105d149e5c4849f16f1148e2918e24841727d4065820a89db38c40848e14897318346cc9160895f0c6c9c044a583f213ea251c6ed0dd6112a246c5db0c5d11862d288210b550d8e1b18acc80c703fc851806288bf38d40868d5e871f0e3c052443b8bbe0dec7fa441188220efc1de83a51add104641f83c3075a3a8a1d7c9e10bda29321c7d0570a3644da1c3d1d909190dd64eb93a314350b8e17185c486e3098c11182c48643164c73e430b85ae4a92175c6910cb10b8e15a82a9140d0b76370836f0dcd09462f38af884333e643da418b89ea0b8c0c3818b0bc64482105c9f501a226a20dfc439088203a20b4c67527d1057673993ad1ce10506216888a81eb2a4c2938141014e057453d82fd064e03c49e680f50e9227d439e87d126222a8c546902b0cea031c22f81690ff629c20b4c2b921ca09820aec527028203d44fa830d057a05741908335065a0cc41ad8aa514e20dd452e415d8a4e050407a89f50fa22a8c15e8a9301e2029c8158569018e2a342e8867501fe0984373912b00c505062938141027629ea0a0ca93028212245464141864e3fcc76b878523662a8c2a9851f140a301c4fa40f5814e03d45468fe50e763b5c0a08a930e16125c53886cd154905060a0880915450506279888b093a050207ac0a7019608bc07a8a9302ba2a9419a816920561c64551416981da03bc41a86a714e1057621c84f309be1a7c40b91a910d618342ba82e50f06476413740f589be03d45528611092605062168a8281eb03c405380cb066a40ac48a8aa281c70cd49f340a7814e264407184a7130d038e27680a71322038c4c5849f131210b445440e3814e12544c840a78fe22614053898f01c63b544c940e38fe2261405387a5037e262a053c0a702d2029c4c580f101c613b48f080f50e9a1d2c4c987350e521c9c1058431028205744c18411130d0506276843101c60aec0a0843b130e0c2c94d420ba1e213b20dfc4ed09ea2d2c4c187231f3e0cec3458489040a26244c082bd0f9e086410b40f589da13d45a5898313163eb43a587270e9a1ca407a86e912fe04c44c280e30e4621dc34584af130d05a609e898b23c226443a788070e9a1ca427680e327b6264c27a8f9f10ee17941c3415d86f2138424590f10b42491425e83d90ea20e3c03940e3814e262c2448988814f006c276409789fa084409c407982764cc2031c819022a044c69f4029814e0b7419c835b014e00a42de82ef02360b7419c81c906860bac0c99341037e025c993853b23ca12e4030806300ca01e40dd815d04a2038c6218c4718a244943b087730416181c30a8fc718ad038e5fd810718e501e69a08097005216f417782dd037e046c08c84c903924c1c3fa816901c6118429580790052310c6238c5717a618541d7837085d7047404f80a7023200445e540a7841a08448328f2303b6083410884a50672078405385d703ea0b7408c82eb00c220c440e84a31f3e104c35c867524e5175e2618f770e3e046c99a85d705ba046417593be8baf175c60b86b3011604644b68bff12e91ace4e08bff1391175e08c89d312fa339450540a7a276130c26480a708f51296108820d03b60bac08e8339094a41947828294897747c466444a584220834832811b02323c8c9da87df00b2038c0d344a38232129412484a3097613ea2e9c5d30d1e175a358c30f04264a82350c221019648ba1eac3d5007e0e0a337c2230cfe0cdc15b86b3052e05cc10b456981e215a200ac0151071173600a85cc8cd7005493a4655802a4e42328c0151729191e00a8bbc89530054254463d802a2e3230fc015157d187600a8b008bf300545a645ef802a2d3a2f0c0151679175e00a8b968ba700545cd45cb802a2d6a2e3c01514cd161600a8b248aff00545944557802a29ba293c0151535144e00a8a9c8a0f00544f944fd802a277a27dc015139513c600a8a4489db00544c644d5802a291a269c0151459129600a897689470054520449b802a2882247c0151485112e00a8bc0885700545df4423802a2a7a208c693095d1036183866e82630aa4077832703fa04c209ac3350d92200c3a491bd026a1a2c40a43f580b249721c8c6f30dea013a1a7c34f06c10dde271837686c30d04890434f869e469a153c015177e2d3c1538b2886bf0e448a9856f0dc90d561aa8e8f1d0e1b2c75e43558c9e1b1474786d11d110d4e00a926686a3355c73080ab1b4d0cfe00a8a1286470c8c519865313dd)) (q (ReplayFast.packedGroup 6 0x402181b301360474040832e80c700cc15b80a10f7e19fc24d803512e2018c5c580b701162a14106821315ae4b7c5c140b7814200cc3df8b8b066a462400081550cfe07d415b8223066e00d44b880b7150a0c1c60b832f030206942808768816f305c0c840a1806619fc15b8017006a25c4972844f018e289431781ab093628a4031cf9f116643fc9dd4033806a25c400b8033018e4b944ff849b0f7e03bc03184f506763e7c0bc874d0e6a028407f8b7f092a289415e881f0f9e1b2c20d81f5016e02d608a8dc681431e647cf857309ea137c21c86a906d2013c0e8812680c700d44b880170066031c97287bf13fe0cb424d8b8b1f5a1d343a78729100e018c27984391152106c8788b830bce105c3d1871280c700d44b880170066031c97287bf13fe2e2c7d6874f100e0cb41868b7f101a1a4c05a82bd1b5e179c56b8b41170500ce4ff832d0936028401987bf00563b443a7880700c602d65149169144900ce050849b27d219a433a84df0872116c9f484f3115202d408d935d264a15e48b090f107da1f7c01285b505ca0bbc68981f30065046e45484df0872116c27988350cda03ec08d83ed004a16d205ac4f30ffe1ada050c49b09be13d43cc8f9f00c602d49f484390d5219f41e780a1024f028c61d91d8816b1e6426f901d0cd2192422e406389be19d415e85d11dce01ec0314017816a126c04e80170e763b5c09391331621049e24d80b509c6027439d8ecf0e7a3dac3df8a250a4e46f4093868f13fd05e67d691e113fe3ebc5bf40b5816a1cec76b8131a3c200aa05ac0b50e763b5c7d78178816b28a40f781f7016a289400b873b1dae1cf424d803512e2125c09a8131161907be0f78b8a83ef287401a897103ee02d48a08a2483ef02d4512849f16ed07be05a8a25002e1cf40988b0e816b126c39d8ed703f61cec76b802b02f20aec35386e50dc2150c05a867f084e00842b8817b0422169a05ac6a70f4a126c00b873b1dae2c4490480ed106a07ba00bc73b1dae126c05a801703ee00ac0fdced1092e27fc3668a2883ef02d439d8ed7093602745148497143d005e05a849b144a07dc0ca809d1452005c39d8ecf1dae125c8ba8b7a83ef1d143fe80351e0625c20cac49516fd05e67d689fe816b05e424d84f3045e07dc15d86a70dc21b942a184e10a06065420d84c5099210e49bc9399195a07d43a08735006a25c405a808b138907de11781f71f5e1cec293803501ce126c25a8a2503f61a0c29141fb89e6468400185490d0a19148f741f7944a10e47d7849b09e61cec8f7803512e20c0c3a287fd0e7e1de439d8ed709363c0c06582b3026e2e2c1678240832b0aec35387370dc9005e0ca801703ee07ec5128495007907ee0fb817909361b3451481950dee00ac155873a83ef006c24d41ef89e60aec353847d237216dc2648624832b4f8439d8ed7093606545c586e91f522b5a0cac49b092e006c5bf4179832a27fa098cbd9026100d601a813b0935040e0518d34806b005c01a8b610b96040c04180f11daa3b4c8aa8b5d0d1610c40bc81ef1fa637ec2078df483df07ec0cec40f1c7d05e689783931ba1040e00b85cb0206006c5ae4103802e00d476a8b60806b005c2e584f51e1a1c7400b85cb0bca05e401a810314ed00d600b85cb0dd22d7401a8fef16bd040e37480171e1a44842b986f102320c6c04c81870c02192c0e885a303de1534366828121fe040c9dd8a2482f3005c78685cb224215cc2f284f50de213bc08c8ac706623ea43a6876f0e52107453b831b01324e94308841b08621054819818b07ca10240e28451223504c609389fe806b005c78687ee802f04c401a801702f22b640ce81ff1715067600b8179006a2b64098819d03cb32b4543419d864a07dc3b681e482f31fc40bc8131806a4b440ce81310f1a2b4a098c13106ba2892098c7f1033a00d410c813115a508660ce86c525a104c609892d0833b005c514403585b2005c9688035150e1ba4541819d150a164417b8ee0833b1bdc1944035a5a210fc3748341051600d44b8817917064b440ce8a25056a08620bcd2d1041206740bc8a24806b4b4421f834105161ba41a18239039e0b2c19382fd062a4f343a48ed70f0a20041a58035170508e68d58a250bf63e6419382fd004a479c1a5823905420a8a2fdd2d10dd20b2e7cc8801059627d221fc017087e1f6c588443f802e061c012831520d625c408c87d913fe32b421f8b8a854707d415189fe86532a0c3598a8485974b443fb85fb144a1b344ff401785b2005c4e241018912073a00bc0170cbe289a00bc87b13da0bfc0808343002e25c408c80251dde497c4744017859627fc00b878725a20d0c16589ff0f0a3b3c89e81cf0d9213cc39e8ed521e245745b942cb8da20c5411182cb144a1f8c3c3915f0542072a165c6d1062a0bfc012832906860ae41658787069607d4151925e8da321ec4f646cf8bb216b232fc80b1daa288a080c10113fd189637087150dc917ce9828b0c8a4b0cd476b8ecf24121c3c9ed80ed0d1620d40e744b58276149221fc2ff0ff50d3e33a82dc8483090400141cb85fe21ca022c383008a43c20adc4b51cb103f6279880e817f2f9c14d829700d202fc07e414d9b1a11a46c34147a30e1c1485a814682630a7427a91a50d9a27fc1a184e5029a18440ad81cb02622b5a0adc69f02b6) (ReplayFast.packedGroup 6 0x1dc00c86cd0276025c07184dd236e1cec76b93e1003604c2071d3e10032006c01582110682266204bc01905760cdc03b83050dd64f8400d802b086208440fa818306623fcc26c87490e9a4ce42f2938f0ede062431982d30b421fa403d80711a7901de9f08019003600ac109821100ee1b3409d80a7012e13743c7409781c6298203bc0190426084404b807714ad025e9f08019003600ac109809680ef1f3403b4097866203c43d380778276029a00cc097027e084c1a8833103ea176c2778019062204bc04483590dd6084427d80a31f521d240cc82331b7d0066109813f06220d4411784ef02c6176c1828097042201dc9cf801902aa01c41ac81030b4a13ec2698183091234bc0418231017a0f4c26a410380e2040a0aac351045e084403b8019273e084c217835306b205521a9c13f06a208bc2d282a509a6092424487bd01050556402815480ef04fc1a8822f0422035c03b842f01a616941ac835306ae020c24a848e86af0de41ed80a3071a023c0aa4353827e416403b835906a208bc06985a525e901de038807b042604fc1888351012e08440fa835306b2040c15284fb0492101403b84d486a701c403d8351045e08442d2835902050d4606a85068683125c3a4873d0276084c10889e512d2484c4de40798426084403c43298dce1b9417e863a864b222499984470b620bf421b4307885a3ec217ec64310750bde2358d9e85cb285410089d685c30e6c1b942d78736141200bc3b9002d0b561db8016859f107c00b42cb894e005a155c3b5002d0a8e1d9801685270efc00b428d8926005a145c3ad002d09f61d5801684ef0ea400b4257874e005a128c3a5002d09061cf8016847b0e7400b42398786005a11ac3c1002d089e1de801683ef083c0fb414b856e052a10fc20f06a50866313838e842f0cb412b41ff885e10820fdc54507a907de19e827683df0e4430441e5855e0aa44f441d1a0fa4f7409041b386ce1a220d7c813039d064e6ed8dc4817b1a7c3d281930fba1b3440b91ab03661e340d7906120ae02f434382bf0dc106ce3d2813c835f1f748d482e52356205c27b869f0c36137c306843920ae0e1a0d5c3b1002d064e0c980d48237046c22f41a5a01a10e433d4195a70e49ba0c9c69f0326095428d88170ad6089c8d5906c832713dc27085030a36005c34f87a52356089c8d482e105ae086c0b482e5102e1bc40c986dd027a01ec13693a5218e0fc41f583a1099e11cc97e41938a3615ac2d386730a8d064624e8016831f073c8cd802a82f71a6424c4167830e0c3c19c82f481f702e407d86a71fd1003600688a702ce10b4040416781720e6403486e5057603ea006c79b09e603fc15d813b06ce146c216879b1fa6056c0b386e1001a19d4344934682cf1e6c26184bf205e10b419b851b0b3e16841cc828d0526053c1ed8167014a228c10b936105b616ec1ff858282cf063c1ab9028801b166400680ff0576167c2d086e102ce212c052817a82cf0d9c7d980ff066e059c3178687235a4da494d806704bd05ee15d83370b32212c451817b26d214220bfc5e7146901c6038801680eb15f40358074813b0d4404e8d2682f305e405780a91a5105e60898d43015a347a0aacde3262e362a0a9c2510bd209f2093c4610241046e08a811a824b049408481111a990496707810d1a85048638083e3002d04762448a0e8237043c6a641058002446c1f685b481e708d415c815b0d020c4c0a940b78bf20a942c240a19b5a02b4741409d815e02a46d5408187c2104400b406380d242c2021c3dd0a5a005a01ac3a1002d00ce04282d4802f005c01a813c804f176421893ee802f126c0138033002e00d44b88043096a10346568a7f1fca298a021c027272e289424d809d0066005c01a8971195a010c5148063019617ca031c03512e2103424a8a808087126c65684e3002e00d44b884f3087222a43f3845b018e10344e240278066005c24d803512e2009c5128043060643a47f280cb05662ddc0908089081a2a14187806315ae0ce410681870ac62f2c0de8155035e087c11e877525f627fc0ca846309e63d5c25c4063802e00d44b8804321d245347f28b770956009c512849b1f5212543a68b7f0e5213cc45490f108364d545c14043806600d44b88017161e4b940638659004e289424d804316221e64031843902fe4fa2031c4951619010e01a897122aa1a3409a8b0c804f009c01989ec804f005c01a8971060643a40658121004e022c5424027802e00d44b890e90936453425586c103260c3c01389ff0d9a04949b08b8b170608342f38ad7084a06e2013c03512e20c0c00b80cb02423f94874849b054a081419680ef1f5a1a2c08b87490e961e6401387770ef62e2c28686a101e614f47e287ad095100ce0198017093600d44b88043013a018c5bc908503c9018e24d84e31ed6289424f849b09c63dac51280030cce46849f08cad091a2f6498289ff0cde2dba021c033006a25c400b804322ba2872021cb7700862e2c2448b7f0f4a127c5124043802e00d44b8930f059a4214542849b09122dfc24f8a250376006c56b8771170500ce186803304460adc33f80430cea1b8437392c304ba1a9434d920b020a439c1bf4043814200cc3df867f056e005c01a8971144a010c31780c7081a2a141068213014616ac9dd4043944a00cc33f803500c6)))) (q (q (q (ReplayFast.packedGroup 6 0x4c749d2846f222a18d42f2872b085e07c420d84fd09d604640dc83e5106e0bf6146802a846708cc17cc0a3028a07046ef42eb8c3e4e8c2f741efa52a07ba173c3350ad107c60f88191051a18f20f8c4f7017a05147cd81f100ee145428542e587da0124228937e855f15ac2d585a71e36075c15742dd9b06005c750420185f20a2c00b8e9683f3080457881f9154104c62b3813085a70b4c6b2828b1d250b4e00b82411ad90ace2389152855f00741b0905685530dbc0d2426b86e20b1a134d04322a61c7a132c4f320be233c2d7410382060d3210fc21f1d360a4c6b5421f8356005c6bb41578d4e055a10bc2b90cea4dea109c42f00e1080e2eb861c838301dc09c41b7856602da094c25f051604a20ccd1e3013209a421d81b6831b0b3c20b41838c2e1a5a0b0c187067a3bbc0b0416f87da114209ac08b063904a66b882391d51046e89181f28203103c6f340f99c6211a473540f7a6260922060c16f063102560778fad065a1712047c4f323a5008e04e809503320cfc0c680231386286c18480c1142e4c140e784f301f2283c29281350fe625bc21891550d1620d433680f7011e48e41c089eb0b7a4e2a07cc33f031a027450d80950182285c19a89c30612450c66987f281830cfc04e819901820cfc0c6809d1436270c04a819922661d2439e921312de006c06980de8183283c00d8100813b02540118d59067e063410189d3027a02744e781cb055e26fc07c8c07039e12244e3409d864e0ad43da8e130f0a14944e3409583320254101880b13a102560cc87f91431008e01180c1085a0512011c1451056046c011809d20a2025482c8073027a3dfc257826d057e04a204ec0231516046c3f081cf018207d402c805f013a0b140b486d9094204f419080ad029a0ffc04c858d033105e62b6846b08ce38f204ec02300ba017c02c8a8b02361f840e7882b018207d404e81290382084c0f690b702d303c46e7409d8236073c41582e30139046e2798f7f0a05008e06087c10045028633b86d920ee0202011c1f50182085c01182c50142168444485e1010102860e7882b05a5008e10b80230fbe046a04ec6b9030637aa04ac2e3058a073c35c81830141018609581a68047008c0fa841b013a194410b80ad015e0304171812903820b9c691826b1a4217740bc4023843e106c01182e302d204a2011c41b012a085c03f80611f26008a030c0af0836085c060806100ca352c0408d5d027a11a404c81cf031a04a4279838b0869087e921833e812b025409e41c18b42222499986e50baa231c17e4129818207d46ac832f033103060a280c100f607d409481990426061c10f8129033213840e081690332084c0c381f5113604f20e0c12904ca16ac19582c506aa06646f2853902d201ec0e082ea84cb04a40cc8213030e138403d81f5055204f4132889b05b90aa609481690331087e09e8265013202720b4c099027904a600d80df851a073a060c21f0182064450740c185c6079433a8651054201ec0608129097a43c41a740c183ca0b8c33a80c10ca20a8403d80df034e05a41309123042e0fe417240df81be04f210fc1fd0406082432882a917c627044ea8a0508620b8c0f28315030e01ec0fa8217043e46ec0f38d5a83cb07944fe82a513d50cbe40586e9111216849998703088e17c40e38fd10a2209bc9d3432b9492082450b426b84d627f41048a04864337bc2348dca85f335ac1208d7085e735ec16a8d6a85d70bac17982f885d709f412082ea85f3358c16a8d6e85e702a400b828b1b610bae6b380a91b650706172843103ea06641fb81c085cb07d487287f507ee10c487a821285a74f6410482f925c2281212fcd7b04fa35c2100c2070402297a119c4a509f908c6215857f0ca6112a10bc1f50ec906360cc86e91ab1026e0c68187013500ce26f843922c200cc26742138cca0b92108cd7108ce3612081c53b02061a345a941998332081c10489c28333135c50a4189942a179c50d418385d6281c3498a5082c704346ce415589e616d20a5c15b0b5d04c602982710fd5040e348853a817f14a42348320816b3c1c96940978866490418383790c5a0bcc03cc657024101de00c801b27c200ac00c81f501e247843a6873500ee03fc1ac8097011201e405a80b0812f084400c93e1005603c403b80ff06b2025c0814077a7c200ac8f087490e7a025c03b8213042202fc0aa8011029604c20aac0bf27c200ac0788097003208441ac8103886243c405184bf1b96361c6e380ab051a044c6968307253e36ea05fc33727c200ac8f087490e7a025c03b801908621384109821106ce040c1ac87e9205e2f3c0aa84070c5a02041cc80be82ab132c932832f026325ac4df921313f1040e1b3801104bd038e87290ab242a3cca03bc0e300ee006410982110206278c4e787ed027625e2081d3e102061254015410380360062071c09700ee084c00c843109c24f84071858b0055038e8f087490e7a038c24a89b6812f04ec00c4077803204ec10893e1003201dc04b801b0056040c1a08ac30d9a2bea081c21327c201dc7d487490e7a25ec071c0cb081a274204bc019003601dc9f08213042200ac04b813b12f5025e4f2832b01960c0c110878f13a212b430a407780ee038c0c180190036025c9f0802b0fda085c09d896c81c7025c00c821113aa1f3409d8968812f) (ReplayFast.packedGroup 6 0x45431f40c983ca332a00dc01b000902c604f808500120c6c0c381190d461a648c785a305ea02dc185409f801203fc00c81cf010a003c18d8119034e024c04f92e113fa147c4f4409f93f6147c9ec4093800a0d848c78600810b002400c82be8087010c97c8d50808704440868e1080770fd4732400f800a002400c831b09ca4b240078aef00b2079415f81cf01e2371a01ac05f2161003e00280092592139427993a5007606fc23d83bb0a0500260a180092749002e1ef8034801304640c3833d06360b4400780430016001c06e8093008e00ec02481c5274e002404f80b10886032436e86a50109032600284e50db20a7c17680b3000a19e428140b18d4e11fc36e856f0b45027e0028367050e09e417a84c7011e1b7404ac54104f50026003800901f61b82004c00700120cf4058829a80870cf418d81190086025400780430232061c19e831b05a2035c05b80c9038a027c2d140c98032411a05bc57704b21b9a04fc005067a1a9414d86e10dca114c2b5856f011e046a042cf5b072e00d2021c005001e04640c3833d06360b4400c8099008607142d186a5013e02141bc83f3004a055406f409f82c23f9c17682c8810b00140c3833d0132027c2658084813f001408c831b05a202640e285a30d4a139417a8279106a073c04f86db08a601e4059c00509ca04641f78530813f00143ab842d0519010e00280990636139408c8001223a1fd40d48f2902c1003e0028119030e0cf418d82d1001e00240038093008e00ec02481c50bbe027c0f990c10892010c21682008163061c2d1809f0ae607ca007c019058e0cf418d8119001e02560b08fe705da0a52007c019058e046418d84850132003c01981e1012a073c06b80b10536229c41e803d051902c60028099090a04640c3833d06360b4400c8573078a168c35a9203033215dc3fa807b04d200d204ac005090a139408c84f3037e476434a87530cb617f2019c18722ce3c3a007c005058e0cf40c381f30fae00cc05c8fe7001e448c1f48155010b0c1c0124033867a0a6c14a82ed04520584019859d007a16ac094403d868e0012019c00509e600ca00cc13b0009005633a92c6800b051409f80b3022e123c00a800509a900562f18145025e035409c801922661d247698ee50bca00542e3865303023efa00ac13f0bc60214982802b22661d247728777066a0514054811701aa0c2400a803d037241140d182cf0df6193c96e85cc807b0354283819f271900562f18309022e03542d28085025e141c329812502ca090c72b80c726920b3a002c13f000a051409c81630bee0e8c355879709221bc400c8311263a0a0405984e70abd001609f816b0caa04dc3a5877b0e9a1ca43a48777016204e42f186eb022e05140b18339039204bc06a8019068602a405b8203024e00f418280150bf2144c110939d01de081440d80950192033c0688273030a17942e9800503a6063200ac1390bc6051408b816b01aa080c32a81370e923b9405880150032194c7698fbf0bca06062de8638816305ac32a85e30dee1bac08b812f01aa051415385ef0462108c2bf8fad027e0c043a4874d01521ddc40d8735047e46140cd80b082d704fc0a281390032045c06a831105864c7208bc1170272051400c87e50491045e06a8507065a04dc3a5877b0272099c2f186eb0e92051409f80a90032058c19c831106b60a84077811703e20884068881b04e606040b580b503d21f7c2698d4d09160b3a0b1c12f046502160428144825f04e40a2801901aa04fc05985d908de0264458412788ca19ac07f823b0d72393a092c4d322f213c2074c1210a82049a054c13b038203a405481ef005604ec03783110912134c2758125025e02cc1124125827601c40928219042d049688180a9836e04ec0388125027204ac217816300de321c0548da0836f03a40f780f1005502de0db80b7055a1872112c0d70256448c2c140e982760354038822500de0c449da8f93016613bc12e80e9024a440c097425d88720de428c83db00ca3d72112c13b00e204e403b842f042d049603881c1024a0866217813882c702ac0578162824b01bc09280af25f9085e03785830256084e1b580af022236f2059c0b3027107c600a813883df04ec042d3e1027101fe042807f1e6d06e699e9132835701c4822417f82fe28ba0a9c1530f1106861798239002e3a720cbc29304a206ac6b140e18dbe0aec19b830d0cea088c33f85d1042e038415886e704ba1a9445b920b21e607bc0a7884b099a086491341679c7e11ac75640f7918e0ca2059c13b002b06e403b842f002a1f941a880b30e9244cc165842a816701dc00a87e527c210bc05982cb0c8d02ce77280b305d2059c07b40b38166059e0dc833509a902ce03b829104263b9400a87e5083602ca07bc42f00e201dc00a82db26c2106c07b80b3860a411409b874d0e6a02cc27d848f03424e2a07bc2f105de06e40b384fd2746135200ac0d503724f8425180770bc6195409b8749002a0a440c081870a0e206c17540158372195409b8749085e01c406a841b002a171c2ab8423044a0a949ce813f0112031c188926a802b178c18481b90caa03549f084a301ee005439040f7885e01c420d80f7032e089412440f7885e01c420d80f6837306e437485e30dee10bc34e82fc837310c40a282330bb20be40fa813f0622)) (q (ReplayFast.packedGroup 6 0x4a6c3118d9102fa02ac69d8d311a7201f62ac807d05ad05f62178dfa816b16743eb80808143168421781690942202c0158fa70d7a03dc1ff817d03c6079c05a80a082fb160c0be83c9029a02b4190417d8b060f240c94169885e05f402e8087097e065c338854f0b421b94405802b085e039433181a907fe06e435e81690bc205e423680ad03e2119c17b41f19b4611a46da41698b060f240b441b980ee0afa0d4c5a103720afa072c0e50305065e2d086e50ce210bc2fa81a90c660afc1ff824f04aa42fa0bec5a1085e04841ec805f20a2031425f80b681f7006c07f400f8b4210bc0f880fb001e02040be85a1085e1df435e417d885e01dc09e821500ba1344043400f885e050c40583c9001e00ac07f80a302d103ee0be85a1085e04841ec805f032e15d40d4905120b20afc07d813c832f168421783d90242017c2c38f3b00ee065a0f8c5a1085e07c40e286a30b0e07ce03b8f7e83e3405435e842f0b4206a4944821482fb168421786e500ba07140438413202a03dc0d4813d09a208520bacdc9081e37320b9c17302ea3a5a0b9c24102e50306316859b0b2a030425f85950c6205f406041ef9d4611a472041ed81e203bc5a141e59c8a0a8c72441d98ad640b20cdc19b1c7d075e2448b9e83a702c415441bd82a6380a0ddc0a3023706f41878339005208340c38cd10ad606ec98381c31ea2046c5eb41bb830e083419c81bb0c42430416f41bd81464ed43308001861e08340c381bd0002158c2de83391dee18820e2c0b1010d070610e8551043506e603b812e836f020c4d941a980ee18ea098c0a51f6a14aa029c0531afe0a2c755410780d60b92060c6270306030410a405380a6005c6bf4053826206dc0d48e9f03723d3c72f805d1a160a4c75783ed036a3b04029912f031e11ac72340538ace342c05884cf08e6391c13880530ec61ecc08385211c3e404475c41b99d3e04c40db8d0b27ba3d84003937f02aa0fb4009417b816205ec1f391b903ae013a0dbcd0119aa151413d41a9826235a46bc805d0a8a2fcc68593dd1ec202c4003838302aa0fb404341319a1601c46b48bf3044e35d40988d7d2022351402e83ed036a3b040d480b1099e11cc0848d4e8263089c6ba8bf31a1604c476081b580ba0fb41594131844e35d45f98d0b00ba0fb47a78d550352119405884cf08e604c46a741a9831e44bc2358d4e82631b0c09841a781de267a0d1c2c70b520b120cfc19f05260a2c753419f9ae209446bb41318c8204c20cdce3b047a39120ccc1cf032f02c40c6cf7f010d062e03d8185832e0b4a0c1c04f02a2102a0c0c5ab0d5e01fc307417d896e021a0bbce19021238e20bac2d51d5105ce13e8e9c82e33b545a8407f8a86075c370400580fe0012070c0e1000905ae157800482cb3afc002414b82960012071c0e30009025e04b8004804f009c0024163864a00120b0c307000905560aa8004811f023c00240f381e6001203ac07500090036006800482bb3ccc002415b8f3600120a2c6cf0009050e0ad8004808b011400240fd81fa00120a0c81f000904fe0a080048277062c00241398fde0012097c5ad0009049e4458004824b0a74002404b8096001208dc51b0009007600e8004822f164400241158c22001207dc26d0009037e374800481bb1e3400240d78d9a001206ac79900090346306800481934fbc002400380060012062d0f1000902e680e8004816f3cdc00240b189e6001204fc4df0009025627a8004812710c4002408d885a0012043c503000901ae27f800480cf1394002406189c6001202ec4e10009011e0ae81830f163ac2019d0771e7207b2009c8a90009003e32e8004801300142728119030e0c6c00c8009008e004c577800f27d60234019833d05a205cc114856105ea131c80f80c51e9a332c95e815e80670afc07f8060801f006400782c7008e004c7f481cf02be4df2007c0090032003c15f831b030e04640da8173208e000408c8187067a0c6c16885a30389003e002804700263fa4272831b15de002400c8187023201740f2833d05a205cc007828f0c0a023401981db00ce02dc0e24067800a0ddc818804f010e03749d386e0801f0bb400083910532075c007831b0a9602140e2405d808e004c7f4831b0032073c004818702323ce405f857b02fa0a3c65d846918d1004e04a8019001205c40f282bf02ea0174033806b0026011c0e7831b0232024c04280bf00661afc8c786f31ebd0256004805d00ce00640b882bf034d011e002800900320c6c272804727d612bc7b7809502e2019c15f8084812b0014046873908820992023c0050012011c003806b00ce06fc2d74047813e0024046803303b605dc002811906360064004809f09ca2bbc046803303b213cc05880b9030e037402381c501923d7c42884c70de6099423e8479274e0a0c04a86e28193061c0e285b9045605cc2d140b9858e02e414480ce80670c6c0c3803301ba093205cc2c7030e0bd40af8cca81633d3481b80ce813f00240098a8b088202e404f817d01620a1406740b1800a13cc23e409f800a13cc2bd857d0905021682381a6801f3ce40054009800a002400c8085058216cc00786d5019e35848ac80ff1cfe13cc3cd828a810b003c04286d5010a002400c80c9000a002406890051fce027c2798f490cda006482380b081a3021400780cf89d2) (ReplayFast.packedGroup 6 0x12a055c09300e336446fd80ab1a790196049818c80af3b2c08e40418126063402b80932536399403280b11fa6073c0138485097e038c3ad84c121fe075488481db03be3c1c395811901021514020812d05ea1c240388150813709bc8384071801e0de40d19007029a02fa02bc02703b6077c78393b5012618b406280b11fa602d40408393001e068c0674027804e026c1ba8027013601c4007813d0e56034c02b887f13cd034e1ba82b51846293c00f89e280af009c09e872b00e2003c04d809300ae0d8c982819880af0c9c0e58349059a27942f681fd00ad032e10a8dde80e3028c038409b804e3dfc0498114804f03740134071812601ec16780711a6d009e01380770146024c04d807b0ec9009e9f0802b01ee032c0158019051a0de401340cb8056006403b849509122e9456f89ab17460ccc6d7869301e240ac0658b3f0cfe2c62043c0ff009303c400240178092005c04380bb82e61cc401d4087802e01240944017802e44bc01d401780f60124058805d010e009401d81a108e60fb400b84ce80931b6c36c807b017601240e9800327ba01c410840498db202ec0b5801d00f61b6c0b5803b222208049bf804900e2360c6c08d49089a05fa05dc07b0126004a059c0d30075018618f91b1230e01841ff901124d501860588061010e461c18f86ef007602cc1fd847324d6422c10040afa5ee06b4930402f815e39ec0178e80815f04046f040ad88ee412a037c05d010e02540ec40558076016435687d7006f01640a5800500aa00dc0e7810f0f8d015602c814b1bfe01bc0028df51bbe375c02a855d0c3243b42b2879f0f3a381c3b387c9209a449480087c31bda08dc13391631c0901be02c90d10075016602c805f20b2013a02cc05300760f3402f8005021241648288e1d1b3602b427683590175014e04d803a809f00140878176807701ec003403788d237d2003c0070027067c10f8013006e3ac41498d7a806f08e41138d76802f2fec11c8d02800f001c0d08093004a0014021901100920a340c882cb021a000c6bd825f17f6360c0588105036a0fdc2978d531b0a1b7423e900d00a6051c0a4855b0c822e745d181bf0b7e08bc0754007800e0e141008043202201249bf8165051a000a003c00500b2005c0038f62802f024c027803b0b56005c36080e50162010c0678191222a1b6436d8d531b0a11f416e80370c8206fc1178158809f024c2d58005009e01660868d70809f4dfc1f6802527ba02c40d2815500a2042c5fd403b800a04346b5400598ea31cc0028e450126023401d8e49009e38fc2b78f630b560e549ee80071aa202c40bd85b5002e4dfc71d404f800a3914046804f05163542027c00500b2391201dc0051c8a023416a827d047238ec71f87a91aa100160028e3b0076013c0378e3f04ee1f4c6a8406f809e00ec0028e3b0836004e7b093dd000e004c9bf404f8076001471d8e49046a095c6a8909f1c7d00ee04d803b0836013c726806f029e0202037cdd121fe4c9c71880ad1b49013e0028e3b009e3544016819c809f392420d806f015604440408da50256384201dc0051c760f1c71f803b081e393201dc0051c760de40fd8d51015e38c487f8dd0800b001401d836d08360aac0cd83951aa10016002809b00760db420d80390b123742002c36d000a374201dc41b03ca0db4027841b03ca0db401d8dd0829f17846e8412b82da04ac2c081211aa2391411a809b06f20ffc06d80e71e7a392c85882551c9e184c31986c7029e2eba0b6cd51011a08e20b4c4711e79058e0348fe88007073c001802a82bf132432640478132011a0abc60b04010546049819e8137023404d414f892a12245ce414d84c2057a064c0590fa603240ae404f809e0572064c16d0191026e02e81c480b3023403d4005800a3b8a027c4bf02b5011e02e804f0b46121a01fc1c522a500e61ed8184806300c49b38d770eca02a401c803f008d00e601c803f9cca06ec008403987fe13e2018c031003200e438b833901361cb2018c4b1006200fc3eb40319cda36dc2588059040e3a6c87080311cae30bc29f87590f2a0b82092c30d057a0cdc11186a7088a055c0ca8ca282273b545e4408b9552022c4dc40b7a60a073a013c09300ba031401381c5097e02dc0089051238d03ee007809303a2062a07bc00f051903ce0fe8af481cb4f7410040d3a2220802050c0e70da9012e0af868306463a42017c40f1bc5003e21785a1001e02f4092804b005e07cc7d3402f87fa4912007c00f005e01dc15d8fa7266615240b1402f805e034c09e40739b86044c6f3404d866a092c24b402f801e1684405842f027a019c0e28087097e07fc268862b005e013433886870a2e08ac039833d00fa02047b7924880fb01d479d8069053d01ce10a8586809b1a6c352814f01ca0854463402f80ce021c26882b901e6085407b400f803603ec00781c90b42202c217802b02d2104c250837906fa028403b820f21ca02d40be83c900e63dbc6e9804d02ea08bc017813d062e411c1ff85350c66192c0a8402f818a1684360842f0c0e4a6c311814d005e01f40f7853321c60b5a0bac80b0372155203ec17508d237cc6f8807d1ba905f621785a1001e03ec0b484a106fa104c05080b5041e43940628077027a07243608607010219dc79c8f3b038e3ffc35f804d0372192c18b8263208e))) (q (q (ReplayFast.packedGroup 6 0x4d1c0664027800e02c400080110bce28e2010c0950162000400190630af2004c259818f0a92190c342909b097a01ac040875100f20de403d4013801e02c400080030056002c04a86370042199c0359063213640d42bc8481007e0202007c013001d005621285e71c35003e0588001010600ac0078637035e039c06680ff000e069c4d6842500d6383a009c0010162020c015800f0c6e06bc0668011066a04dc3a4873d081a02c40158cad1391003e00380b10002020c0158011012a009c08181b1066a00b465681cc8003001c035802f00020a34007800500261062007c0b1001603fc00682bb04e90006017800b00320a3421280f10002003c24489a8801f002c25e9347001a0012000c011005e0a3421291330e921cf425e8001002a003c18189f4800300440058019005e109489987490e7a0cd405880f1012a00d40eb82e721d240ac7a3921313ea031c04480f5057a000405180a515ba17b40394035816232b431b80f504161032017c02f092a2922017c011016210942f39133009a1d343458729082e0e140bc8fd30b910046008800b01620254017802b27c22eca017c095000e00440058019136a47843a4873d051a12f401a808902463d1c5d08bc7005e4d1a01ac095097e05842448ba0805f32b43df90928023002c04a8011003225f2008c035084a02c404a8011005e2a640d7873309b62e4a017c011084a025407889d3040e04d2008c035084a181c0058095061e00dc008820d014602944f385eb005d0046058800b01e24d840084037816210a201ac035016210a404a849514a100d6058800b012a00d40db91e10e9a1cd401b820724ee02a44be40378016006405340358162025401a82071552125454c4035823e109401b80b1012a2edc0458034806f02c404a8495147d00d6078831c805f01ac6fb402180160cdc05884c300420ac4111830d056e0d9c12d402d840e0bea007c08d1175002e003802f001600b400780b1039e4b840b8400b805a02c40e7800b0b2500be01680b1016d002e016800b001e02c40e780950d161a340178075053603b441e8229052e0cf40a98ffa805f00bc6fa80b108ce073a017c0b11fa6006a016c007005a0254007802f056a2942017c095143500b604a800f0162073c24a8b6b068a2f12005c13d001601ac011c0b1006e00ea005c02d0016003c05881cf098613040358007058e0b1401a8317044600bc1ff802300e24d9c05181df211900be074802f07b24154022402d805a001c0358035816203fc13c827f1fa6003c26184c1203642343b2402d811a12cc25f84070802002c05881cf208e010c011c01303f60152005c06b001612fc25e85190279004e02c8628801701ec03580130242002c1bc803a802701ac0078007096612f4009856f0f223e0c22c401380720de42d5400b816203fc13f8279050e002c00980b10ade01f2009c03d00d6004a005c0b100160de48978022801702c425984bd08b6058c005402380d60202007c00f016200b401a80230ade0e5436d83c71e7601a40204023801e00b426184c1097e12cc011816907321b5c02f80ce8047003c0118059007f02c480d40238dca02c40e7813d01ee01ac0078075007e03fc7e9806900c63fa413f81c1274a084c0118d32807f02c400d40358162005c1af402d801e02c401693dd006900b6007802d016201ac01f856f078e3cec034804b0df1010603584bf09660214201403f801e02c40e786e70dba02b4024402d80d602c483e8395005a0362007c06b001e02c40e78041001e02c40e7803f008b00142348166807f003c002810f00a1003e09e80b1203600fc022800f01623f4c07f836700ae0234040837b0b32016c36d8065274a011c3318fe680cb003c0588fd3043a008c2c190470b1d016e25e8313008e08743b24057807e011403583da808b02c41b39069008a01ac01c4045a6fe180c01a403f80d600fc058901b0079010604080550c5100fe0588037a0d2004a01ac0170dcd009e008808701de45545a4401181fe0012003c093004e037c003807706720174008830f028a170c0c3884b0b82356c036811b012207a435881c307a207140fb8253048a02bc35c815e8023001c03b80110032024c12380348023001c03b8019012600dc0088e650ec900de003807701264d9a01acf07096100ce94f80ce800f001c09e402f80ce017c577401b8092073a003c01b000e00cc01a812f004e024c31d85f5005e49141ff8037010241dc05540379e0e377a01ac027090a008a019c1cf004e12140038093031a00bc3818033004603e47e98dde806700cc1e3806f0eb500be013807b10460542003c0670126019425e84bf0162001c007801701f601ec01780c10dca00fc040402f801e005c049850f0a2e14747e8862d080e0114823809a800f024c032803700ea00bc05884bf0082019c0038623006a018c203804ba08e010a003c093039e07d401386330a6e016c02c80070096025c02b405b812601a41b3902f225e471c1ff80708097009c1508dfd05c500de01780650162073c049804101022a2c02d8081006e18a2017c0650162073c0138485012612fc07184c1097a01040fa872b00ce046431380c90c5a004c203875b0a3207fc2cb9047025a40fc0c1802f067a08ac7af804b016a0d92017c093058a0b8c01740b58542015a025c26b04c2) (ReplayFast.packedGroup 5 0x48b416c8ed7154a2a8c3c28015266d002e1a1800b0279001600380bd01ae03fc0f6800480173e64003832703ba27d431b800b140a154c008400b800e0c9c0ee89f50c6e035c0098007001600d45e3801f15e9002e0108ed28013003c00580090019003e09e80090032003a009c119006500260038013003200740048ed500562b3c05180a519ed00262128ed50026007400480190036006406b8a1a8047000408c80670dde049c8d991b1027e461c001806107de115200dc0010052008c5b6813f0035008e0148a7d040e008c392402b81ae00a200dc06100350026004811903d6061c7d5921d00024e9404c831b0006056c8ac8bbb02ad00a605e801b81fe006a00ec0130032285a009c13d0016004c00e8ed5137200ac65680288057001c00580a3014a06f2014c00b17920c3c1068d250e924784099802d00550076009800b1daa1094554808b040e0c7407680f100a62eda009c00100163e6c0098029084a00746fd93b503c23fb4018882726cd00a600380130016028c0fc843c803b001c04685ab003a00ba009c007000203547cd857306761bc4005830f0276017400980a326ea17fc83090331876133c94b80c300520d6c0fa89e3066210940d5808d1bf500a618780d506761bc41ac82810efe08b2009c00101aa3e6c2b9884b002620cc7c480028027001c425813b061e03543788f9300521804140864b266a014c0094035800e0824079403383d6002200ec003073201a4847801c805f02ec09440038002000a016c0ed00a5009e15a85ce8047001c0c44021800e0eba00ac3430139004e00580b88023001c525400f800e2852006c0071491002e000800b02b6005a005c0010032003c006800b01fe40140ad8bbb0002056c0a0809f004a12ec36a816f0d761a22006c00d001e004496486d48023013c006c011001a006401940118032004406d800f1e9200ea008c00f00762eec36a400f801e1a9c372807f0032001c008812500f6169c2b780d10141004600786a70dca004400680130286023c1ca86d48027003c35386e5002200341eb86d48023001c23f80fd07960602007c00f0017013c00c80cf00164a7a007d01b0daa0d9c00c81b301c23eca005c001028201ec54583d708ea3bfa001c15b00750006058800b012a12cc0088001031e020c003800f0026000c0d782bb019a039c0358021002a3d440ec8810804302c400080071471000e0358013016200040418003005612fc0108023195a039c22b880502b900860358021001e001c05884b30002063c001800b012a3c741c490c11842020480d8f0705360d640984023804e01ac00980b10002020c25e80231c46)) (q (ReplayFast.packedGroup 2 0x2e004800500020d0c00581cf04122e647658faf004d002e00483270002001410493cd1dae1e141a582ff149d000e16c8aa8800300340048003068600040038017004a0464005807b0166041c36a400d8fe20022005c017005e41cc372400180020632003c00102b50016004800d00161fc40118005000e) (ReplayFast.packedGroup 1 0x1c1658009068604f4005831f001200141048343000232b409c81171866032a000c00b000a32b476a800100060022005c001001200140058b990225))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27597 : (runProg 6 (evenMask 217) (s27597,get4 s27597 0) p27597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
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
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h20 h39 h44 h64 h72 h76 h79 h80 h84 h102 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s27597 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u8 Z1211 8),(R (R Z5357 u20 20) u84 84),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u102 Z1971 102),Z6034,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2837 u103 103),(R (R (R Z7166 u7 7) u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z226 65),Z4358,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1393,Z5467,Z1393,Z1393⟩,⟨(R Z2240 u108 108),Z6404,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2994,Z7708,Z2994,Z2994⟩⟩,⟨⟨(R Z562 u76 76),Z4551,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1505 29),Z5593,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2476 80),Z6656,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3183⟩,⟨⟨Z1042,Z5089,Z1042,Z1042⟩,⟨(R u102 Z1756 102),Z5780,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2628,(R (R Z6880 u64 64) u128 128),Z2628,Z2628⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4163,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1255 29),(R (R Z5377 u20 20) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2038 39),(R Z6114 u7 7),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2869,(R (R Z7282 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4416,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1413,Z5503,Z1413,Z1413⟩,⟨(R u44 Z2259 44),Z6460,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3032,(R (R Z7767 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4656,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1553,Z5641,Z1553,Z1553⟩,⟨(R u113 Z2517 113),Z6715,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3325⟩,⟨⟨Z1111,Z5135,Z1111,Z1111⟩,⟨Z1821,Z5849,Z1821,Z1821⟩,⟨Z2671,Z6924,Z2671,Z2671⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4258 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1330,(R (R Z5408 u20 20) u84 84),Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z6172,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),Z7371,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4459,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1462 u76 76),Z5529,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2320 109),Z6516,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3052,(R (R Z7848 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4691,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1594 93),Z5693,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),Z6752,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3455⟩,⟨⟨Z1144,(R (R Z5315 u20 20) u84 84),Z1144,Z1144⟩,⟨Z1837,Z5868,Z1837,Z1837⟩,⟨Z2749,(R Z7045 u7 7),Z2749,Z2749⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4300 u20 20) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1357,Z5430,Z1357,Z1357⟩,⟨Z2187,(R (R Z6231 u64 64) u128 128),Z2187,Z2187⟩,⟨Z2975,Z7635,Z2975,Z2975⟩⟩,⟨⟨Z505,Z4502,Z505,Z505⟩,⟨(R u93 Z1489 93),Z5570,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6568 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨Z929,Z4727,Z929,Z929⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5716,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z6838 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3501⟩,⟨⟨Z1184,(R (R Z5336 u20 20) u84 84),Z1184,Z1184⟩,⟨(R Z1869 u108 108),Z5988,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u102 Z2780 102),(R Z7119 u7 7),(R u102 Z2780 102),(R u102 Z2780 102)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u8 Z1221 8),(R (R Z5361 u20 20) u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u102 Z1975 102),Z6048,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2841,Z7175,Z2841,Z2841⟩⟩,⟨⟨Z247,Z4370,Z247,Z247⟩,⟨Z1400,Z5488,Z1400,Z1400⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6418,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2998,Z7721,Z2998,Z2998⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4568,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1509 29),Z5607,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),Z6680,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u93 Z1076 93),Z5095,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1789,Z5787,Z1789,Z1789⟩,⟨Z2649,(R Z6889 u7 7),Z2649,Z2649⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4174,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1292 93),(R (R Z5381 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2049 8),(R Z6130 u7 7),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2876,(R (R Z7331 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u8 Z365 8),Z4426,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u12 Z1419 12),Z5507,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u44 Z2263 44),Z6472,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3037,(R (R Z7786 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨(R Z696 u13 13),Z4663,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1557 29),Z5646,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2521 113),Z6723,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3335⟩,⟨⟨Z1122,Z5174,Z1122,Z1122⟩,⟨Z1825,Z5853,Z1825,Z1825⟩,⟨(R Z2678 u84 84),(R (R Z6981 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4270 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1341,(R (R Z5412 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u44 Z2150 44),Z6188,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2933 113),(R (R Z7387 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z462 12),Z4467,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1468 29),Z5536,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R (R Z6530 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3061⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4708,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5697,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3462⟩,⟨⟨Z1148,(R (R Z5321 u20 20) u84 84),Z1148,Z1148⟩,⟨Z1848,Z5872,Z1848,Z1848⟩,⟨Z2764,(R Z7059 u7 7),Z2764,Z2764⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4307 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1362,Z5440,Z1362,Z1362⟩,⟨(R u44 Z2198 44),Z6252,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2982,(R (R Z7651 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R Z509 u76 76),Z4510,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1493 93),Z5574,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),Z6584,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3105⟩,⟨⟨(R Z933 u84 84),(R (R Z5074 u20 20) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5749,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),Z6843,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3527⟩,⟨⟨Z1195,(R (R Z5340 u20 20) u84 84),Z1195,Z1195⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5996,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2796,(R Z7125 u7 7),Z2796,Z2796⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4142,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1236,(R (R Z5367 u20 20) u84 84),Z1236,Z1236⟩,⟨(R (R u39 Z1998 39) u47 47),Z6084,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2847,(R (R Z7187 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u102 Z283 102),Z4394,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1405,Z5493,Z1405,Z1405⟩,⟨(R u44 Z2250 44),Z6440,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3009,(R (R Z7731 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4576,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1529 93),Z5616,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2509 113),Z6696,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z1091,Z5099,Z1091,Z1091⟩,⟨(R Z1812 u103 103),Z5840,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2653 u20 20),(R (R (R Z6900 u7 7) u64 64) u128 128),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4179,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1309,(R (R Z5400 u20 20) u84 84),Z1309,Z1309⟩,⟨(R u102 Z2070 102),(R Z6148 u7 7),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2885,(R (R Z7342 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R (R u8 (R Z374 u7 7) 8) u16 16),Z4444,(R (R u8 (R Z374 u7 7) 8) u16 16),(R (R u8 (R Z374 u7 7) 8) u16 16)⟩,⟨Z1426,Z5514,Z1426,Z1426⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6484,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3044,(R (R Z7807 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),Z4670,(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5650,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2525 49),(R Z6735 u7 7),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3392⟩,⟨⟨Z1132,Z5181,Z1132,Z1132⟩,⟨(R u44 Z1829 44),Z5858,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2708 113),Z6992,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4286 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1347,(R (R Z5416 u20 20) u84 84),Z1347,Z1347⟩,⟨Z2171,Z6198,Z2171,Z2171⟩,⟨Z2958,(R (R Z7521 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u12 Z475 12),Z4475,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1476 29),Z5545,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2329,Z6538,Z2329,Z2329⟩,(R u44 Z3068 44)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4714,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1638 80),Z5702,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2557 113),(R (R Z6778 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3467⟩,⟨⟨(R Z1173 u7 7),(R (R Z5325 u20 20) u84 84),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1856,(R Z5960 u7 7),Z1856,Z1856⟩,⟨Z2771,(R (R (R Z7067 u7 7) u64 64) u128 128),Z2771,Z2771⟩,Z3814⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4314,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1380,Z5450,Z1380,Z1380⟩,⟨Z2229,Z6286,Z2229,Z2229⟩,⟨Z2986,(R (R Z7677 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4531,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1497 93),Z5581,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2365 109),(R (R Z6600 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z979,(R (R Z5078 u20 20) u84 84),Z979,Z979⟩,⟨(R Z1734 u38 38),Z5769,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2605 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3542⟩,⟨⟨Z1199,(R (R Z5346 u20 20) u84 84),Z1199,Z1199⟩,⟨(R u102 Z1954 102),Z6008,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2817,(R Z7139 u7 7),Z2817,Z2817⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4150,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1251 u72 72),(R (R Z5371 u20 20) u84 84),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R u39 (R Z2003 u7 7) 39) u47 47),(R (R Z6100 u64 64) u128 128),(R (R u39 (R Z2003 u7 7) 39) u47 47),(R (R u39 (R Z2003 u7 7) 39) u47 47)⟩,⟨Z2859,(R (R Z7247 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u102 Z293 102),Z4402,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1409,Z5498,Z1409,Z1409⟩,⟨(R u44 Z2254 44),Z6452,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3028,Z7742,Z3028,Z3028⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4584,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1533 93),Z5635,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2513 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3259 u128 128)⟩,⟨⟨Z1099,Z5114,Z1099,Z1099⟩,⟨(R Z1817 u103 103),Z5845,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2662,Z6909,Z2662,Z2662⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4187,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1323,(R (R Z5404 u20 20) u84 84),Z1323,Z1323⟩,⟨(R u109 Z2110 109),(R Z6164 u7 7),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2890 u128 128),(R (R Z7352 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4452,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1443,Z5519,Z1443,Z1443⟩,⟨(R u109 Z2316 109),Z6496,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3048,Z7834,Z3048,Z3048⟩⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),Z4683,(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨(R u93 Z1581 93),Z5666,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),(R Z6742 u7 7),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3434⟩,⟨⟨Z1139,Z5191,Z1139,Z1139⟩,⟨(R u44 Z1833 44),Z5862,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2720 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4294 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1353,Z5420,Z1353,Z1353⟩,⟨(R Z2183 u108 108),Z6216,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2969,(R (R Z7560 u64 64) u128 128),Z2969,Z2969⟩⟩,⟨⟨Z495,Z4491,Z495,Z495⟩,⟨(R u93 Z1485 93),Z5550,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),Z6560,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3087⟩,⟨⟨(R Z907 u20 20),Z4722,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u80 Z1649 80),Z5707,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2576 49),Z6821,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3495⟩,⟨⟨Z1179,(R (R Z5330 u20 20) u84 84),Z1179,Z1179⟩,⟨(R Z1865 u108 108),Z5978,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u102 Z2776 102),(R Z7107 u7 7),(R u102 Z2776 102),(R u102 Z2776 102)⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4332,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1389,Z5458,Z1389,Z1389⟩,⟨(R Z2236 u108 108),Z6356,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2990,(R (R Z7696 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z558,Z4543,Z558,Z558⟩,⟨(R u29 Z1501 29),Z5585,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6616,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z984 u84 84),(R (R Z5085 u20 20) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u102 Z1749 102),Z5773,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2615 113),Z6869,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3566⟩,⟨⟨(R u8 Z1204 8),(R (R Z5350 u20 20) u84 84),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u102 Z1963 102),Z6024,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2828,(R Z7150 u7 7),Z2828,Z2828⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3882,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u8 Z1215 8),(R (R Z5358 u20 20) u84 84),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u102 Z1972 102),Z6036,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2838 u103 103),(R (R (R Z7169 u7 7) u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z232 65),Z4362,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1394,Z5469,Z1394,Z1394⟩,⟨Z2241,Z6408,Z2241,Z2241⟩,⟨Z2995,Z7710,Z2995,Z2995⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4563,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1506 29),Z5595,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6670 u64 64) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u29 Z1044 29),Z5090,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1762,Z5784,Z1762,Z1762⟩,⟨Z2640,(R (R Z6882 u64 64) u128 128),Z2640,Z2640⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4164,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1281 93),(R (R Z5378 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 (R u8 Z2039 8) 39),(R Z6118 u7 7),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨Z2870,(R (R Z7289 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4418,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1414,Z5504,Z1414,Z1414⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6462,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3033,Z7770,Z3033,Z3033⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4658,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),Z5642,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2518 113),Z6718,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3328⟩,⟨⟨Z1114,Z5137,Z1114,Z1114⟩,⟨Z1822,Z5850,Z1822,Z1822⟩,⟨Z2675,Z6930,Z2675,Z2675⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4260 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1333,(R (R Z5409 u20 20) u84 84),Z1333,Z1333⟩,⟨Z2133,Z6182,Z2133,Z2133⟩,⟨(R u113 Z2921 113),Z7375,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4462,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5530,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2321 109),Z6520,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3054⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z4698,(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨Z1606,Z5694,Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z6756,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3456⟩,⟨⟨Z1145,(R (R Z5316 u20 20) u84 84),Z1145,Z1145⟩,⟨(R u44 Z1838 44),Z5869,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2757 u38 38),(R Z7049 u7 7),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4302 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1358,Z5433,Z1358,Z1358⟩,⟨(R Z2188 u108 108),(R (R Z6232 u64 64) u128 128),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2976,Z7637,Z2976,Z2976⟩⟩,⟨⟨(R Z506 u76 76),Z4503,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1490 93),Z5571,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z6572,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z930 u84 84),Z4730,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5739,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),Z6839,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3503⟩,⟨⟨Z1190,(R (R Z5337 u20 20) u84 84),Z1190,Z1190⟩,⟨(R Z1870 u108 108),Z5990,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2782,(R Z7120 u7 7),Z2782,Z2782⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4126 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1223 u20 20),(R (R Z5362 u20 20) u84 84),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u102 Z1976 102),Z6056,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2843,Z7176,Z2843,Z2843⟩⟩,⟨⟨(R u8 Z261 8),Z4374,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1401,Z5489,Z1401,Z1401⟩,⟨(R u44 Z2247 44),Z6420,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2999,(R (R Z7726 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z573 12),Z4572,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1510 29),Z5610,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2506 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3209⟩,⟨⟨(R u93 Z1077 93),Z5096,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1799,Z5788,Z1799,Z1799⟩,⟨(R Z2650 u20 20),(R Z6890 u7 7),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4175,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1293 93),(R (R Z5397 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2050 8),(R Z6134 u7 7),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2878,Z7332,Z2878,Z2878⟩⟩,⟨⟨(R u8 Z366 8),Z4427,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1420,Z5508,Z1420,Z1420⟩,⟨(R u45 Z2299 45),Z6476,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3038,(R (R Z7790 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u80 Z708 80),Z4664,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1564 29),Z5647,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,(R (R Z6730 u64 64) u128 128),Z2522,Z2522⟩,Z3337⟩,⟨⟨Z1125,Z5175,Z1125,Z1125⟩,⟨(R u44 Z1826 44),Z5854,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2679 u84 84),Z6984,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4272 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1343,(R (R Z5413 u20 20) u84 84),Z1343,Z1343⟩,⟨(R u44 Z2151 44),Z6190,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2934 113),(R (R Z7391 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z471 12),Z4470,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1469 29),Z5538,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),(R (R Z6532 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u44 Z3062 44)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4710,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5698,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z6768,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3463⟩,⟨⟨Z1155,(R (R Z5322 u20 20) u84 84),Z1155,Z1155⟩,⟨Z1850,Z5954,Z1850,Z1850⟩,⟨(R u102 Z2768 102),(R Z7060 u7 7),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4308 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1368,Z5442,Z1368,Z1368⟩,⟨(R u44 Z2199 44),Z6256,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2983,(R (R Z7659 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R Z511 u76 76),Z4515,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1494 93),Z5575,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),Z6588,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z936,(R (R Z5075 u20 20) u84 84),Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5751,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3528⟩,⟨⟨Z1196,(R (R Z5341 u20 20) u84 84),Z1196,Z1196⟩,⟨(R u109 Z1917 109),Z5998,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u39 Z2797 39),(R Z7126 u7 7),(R u39 Z2797 39),(R u39 Z2797 39)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4143,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1242,(R (R Z5368 u20 20) u84 84),Z1242,Z1242⟩,⟨(R (R u39 (R Z1999 u7 7) 39) u47 47),Z6088,(R (R u39 (R Z1999 u7 7) 39) u47 47),(R (R u39 (R Z1999 u7 7) 39) u47 47)⟩,⟨Z2852,Z7227,Z2852,Z2852⟩⟩,⟨⟨Z290,Z4398,Z290,Z290⟩,⟨Z1406,Z5495,Z1406,Z1406⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6444,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3018,Z7733,Z3018,Z3018⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4579,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u93 Z1530 93),Z5632,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2510 113),(R (R Z6698 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3237 u47 47)⟩,⟨⟨Z1095,Z5101,Z1095,Z1095⟩,⟨(R Z1813 u103 103),Z5842,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2654 u20 20),Z6903,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4180,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1315,(R (R Z5401 u20 20) u84 84),Z1315,Z1315⟩,⟨Z2073,(R Z6154 u7 7),Z2073,Z2073⟩,⟨(R Z2887 u128 128),Z7344,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R u8 (R Z375 u7 7) 8) u16 16),Z4446,(R (R u8 (R Z375 u7 7) 8) u16 16),(R (R u8 (R Z375 u7 7) 8) u16 16)⟩,⟨(R u12 Z1429 12),Z5515,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2313 109),Z6488,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3045,(R (R Z7811 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),Z4671,(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1568 29),Z5651,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),(R Z6736 u7 7),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3393⟩,⟨⟨Z1133,Z5182,Z1133,Z1133⟩,⟨Z1830,Z5859,Z1830,Z1830⟩,⟨(R u113 Z2713 113),Z6995,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4287 u20 20) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1348,(R (R Z5417 u20 20) u84 84),Z1348,Z1348⟩,⟨Z2172,Z6200,Z2172,Z2172⟩,⟨Z2959,(R (R Z7530 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z478,Z4486,Z478,Z478⟩,⟨(R u29 Z1477 29),Z5547,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),Z6546,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4716,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1640 80),Z5704,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2558 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3488⟩,⟨⟨Z1175,(R (R Z5326 u20 20) u84 84),Z1175,Z1175⟩,⟨Z1857,Z5962,Z1857,Z1857⟩,⟨(R u102 Z2772 102),(R (R (R Z7094 u7 7) u64 64) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3816⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4318,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1381,Z5451,Z1381,Z1381⟩,⟨Z2230,(R (R Z6290 u64 64) u128 128),Z2230,Z2230⟩,⟨Z2987,(R (R Z7681 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u12 Z522 12),Z4534,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1498 93),Z5582,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),Z6606,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z980,(R (R Z5081 u20 20) u84 84),Z980,Z980⟩,⟨(R Z1735 u38 38),Z5770,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2612 113),Z6857,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3547⟩,⟨⟨Z1200,(R (R Z5347 u20 20) u84 84),Z1200,Z1200⟩,⟨(R u102 Z1956 102),Z6012,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2818,(R Z7141 u7 7),Z2818,Z2818⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4151,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5372 u20 20) u84 84),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2030,(R Z6102 u7 7),Z2030,Z2030⟩,⟨(R Z2864 u64 64),Z7268,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z294 u72 72),Z4406,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1410,Z5499,Z1410,Z1410⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6454,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3029,(R (R Z7747 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4587,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),Z5636,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2514 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1101,Z5117,Z1101,Z1101⟩,⟨Z1818,Z5846,Z1818,Z1818⟩,⟨Z2665,(R (R Z6916 u64 64) u128 128),Z2665,Z2665⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4188,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1327,(R (R Z5405 u20 20) u84 84),Z1327,Z1327⟩,⟨(R u109 Z2115 109),(R (R (R Z6166 u7 7) u64 64) u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2891 u128 128),(R (R Z7361 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4454,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1446,Z5520,Z1446,Z1446⟩,⟨(R u109 Z2317 109),Z6500,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3049,(R (R Z7836 u64 64) u128 128),Z3049,Z3049⟩⟩,⟨⟨(R u80 Z819 80),Z4684,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1583 93),Z5671,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2530 49),(R Z6744 u7 7),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3451⟩,⟨⟨Z1140,Z5192,Z1140,Z1140⟩,⟨Z1834,Z5863,Z1834,Z1834⟩,⟨Z2731,(R Z7037 u7 7),Z2731,Z2731⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4295 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1354,Z5425,Z1354,Z1354⟩,⟨(R Z2184 u108 108),Z6220,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2970,(R (R Z7587 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨Z502,Z4492,Z502,Z502⟩,⟨(R u93 Z1486 93),Z5567,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),Z6564,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3093⟩,⟨⟨Z908,Z4723,Z908,Z908⟩,⟨(R Z1654 u128 128),Z5712,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2577 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3496⟩,⟨⟨Z1180,(R (R Z5333 u20 20) u84 84),Z1180,Z1180⟩,⟨(R Z1866 u108 108),Z5980,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u102 Z2777 102),(R Z7109 u7 7),(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3827⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4342,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1390,Z5460,Z1390,Z1390⟩,⟨(R Z2237 u108 108),Z6362,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2991,Z7697,Z2991,Z2991⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4546,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1502 29),Z5586,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6620,Z2435,Z2435⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z985 u84 84),(R (R Z5086 u20 20) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u102 Z1750 102),Z5775,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2616 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3575⟩,⟨⟨Z1205,(R (R Z5351 u20 20) u84 84),Z1205,Z1205⟩,⟨(R u102 Z1966 102),(R (R Z6026 u64 64) u128 128),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2831,(R (R (R Z7151 u7 7) u64 64) u128 128),Z2831,Z2831⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1216,(R (R Z5359 u20 20) u84 84),Z1216,Z1216⟩,⟨(R u102 Z1973 102),Z6038,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2839 u103 103),(R (R (R Z7171 u7 7) u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z233 65),Z4366,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1395,Z5471,Z1395,Z1395⟩,⟨(R u44 Z2243 44),Z6412,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2996,(R (R Z7711 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R Z564 u79 79),Z4564,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1507 29),Z5605,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u29 Z1050 29),Z5091,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1765,Z5785,Z1765,Z1765⟩,⟨Z2642,(R (R Z6883 u64 64) u128 128),Z2642,Z2642⟩,Z3614⟩⟩,⟨⟨⟨Z35,Z4166,Z35,Z35⟩,⟨(R u93 Z1286 93),(R (R Z5379 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 (R u8 Z2040 8) 39),(R Z6120 u7 7),(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨Z2872,(R (R Z7291 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4420,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u12 Z1416 12),Z5505,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6464,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3034,Z7774,Z3034,Z3034⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4659,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),Z5644,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),Z6719,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3331⟩,⟨⟨Z1116,Z5150,Z1116,Z1116⟩,⟨(R u44 Z1823 44),Z5851,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2676 u84 84),(R (R Z6931 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4262 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1335,(R (R Z5410 u20 20) u84 84),Z1335,Z1335⟩,⟨Z2136,Z6184,Z2136,Z2136⟩,⟨(R u113 Z2927 113),(R (R Z7376 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z455,Z4463,Z455,Z455⟩,⟨(R (R Z1464 u76 76) u84 84),Z5531,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2322 109),Z6524,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u44 Z3055 44)⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4700,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R Z1627 u16 16),Z5695,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2551 113),Z6759,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3458⟩,⟨⟨Z1146,(R (R Z5317 u20 20) u84 84),Z1146,Z1146⟩,⟨Z1845,Z5870,Z1845,Z1845⟩,⟨Z2762,(R Z7056 u7 7),Z2762,Z2762⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4304 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1359,Z5437,Z1359,Z1359⟩,⟨Z2189,Z6246,Z2189,Z2189⟩,⟨Z2978,Z7641,Z2978,Z2978⟩⟩,⟨⟨(R Z507 u76 76),Z4506,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1491 93),Z5572,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),Z6578,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R Z931 u84 84),Z4731,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5741,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),Z6840,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3505⟩,⟨⟨Z1193,(R (R Z5338 u20 20) u84 84),Z1193,Z1193⟩,⟨Z1871,Z5992,Z1871,Z1871⟩,⟨Z2787,(R Z7122 u7 7),Z2787,Z2787⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4134,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1229,(R (R Z5363 u20 20) u84 84),Z1229,Z1229⟩,⟨(R u39 Z1978 39),Z6058,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2844,Z7177,Z2844,Z2844⟩⟩,⟨⟨Z281,Z4376,Z281,Z281⟩,⟨Z1402,Z5490,Z1402,Z1402⟩,⟨(R u44 Z2248 44),Z6432,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3005,(R (R Z7729 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4574,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1527 93),Z5611,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3211⟩,⟨⟨(R u93 Z1082 93),Z5097,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1800,Z5838,Z1800,Z1800⟩,⟨(R Z2651 u20 20),(R Z6892 u7 7),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4176,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1304,(R (R Z5398 u20 20) u84 84),Z1304,Z1304⟩,⟨(R u102 Z2067 102),(R Z6136 u7 7),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2879,Z7335,Z2879,Z2879⟩⟩,⟨⟨(R u8 Z369 8),Z4431,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u12 Z1423 12),Z5509,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2300 45),Z6478,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3042,(R (R Z7796 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u80 Z711 80),Z4667,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5648,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2523 49),(R Z6732 u7 7),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3339⟩,⟨⟨Z1127,Z5179,Z1127,Z1127⟩,⟨(R u44 Z1827 44),Z5856,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2680 u84 84),Z6990,(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3726⟩⟩,⟨⟨⟨Z88,(R (R Z4274 u20 20) u84 84),Z88,Z88⟩,⟨Z1344,(R (R Z5414 u20 20) u84 84),Z1344,Z1344⟩,⟨(R u44 Z2152 44),Z6192,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2942,(R (R Z7394 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z472 12),Z4471,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1470 29),Z5539,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),Z6534,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u44 Z3066 44)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4711,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5699,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),Z6771,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3464⟩,⟨⟨(R Z1169 u7 7),(R (R Z5323 u20 20) u84 84),(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨Z1851,Z5956,Z1851,Z1851⟩,⟨Z2769,(R Z7064 u7 7),Z2769,Z2769⟩,Z3811⟩⟩,⟨⟨⟨Z139,(R (R Z4310 u20 20) u84 84),Z139,Z139⟩,⟨Z1369,Z5448,Z1369,Z1369⟩,⟨Z2209,Z6264,Z2209,Z2209⟩,⟨Z2984,(R (R Z7666 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z512,Z4526,Z512,Z512⟩,⟨(R u93 Z1495 93),Z5576,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6592,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z959 u20 20),(R (R Z5076 u20 20) u84 84),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1712,Z5752,Z1712,Z1712⟩,⟨(R u113 Z2603 113),Z6848,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3536⟩,⟨⟨Z1197,(R (R Z5342 u20 20) u84 84),Z1197,Z1197⟩,⟨(R u102 Z1951 102),Z6000,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u39 Z2807 39),(R (R (R Z7127 u7 7) u64 64) u128 128),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4146,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5369 u20 20) u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R u39 (R Z2001 u7 7) 39) u47 47),Z6092,(R (R u39 (R Z2001 u7 7) 39) u47 47),(R (R u39 (R Z2001 u7 7) 39) u47 47)⟩,⟨Z2853,(R (R Z7237 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u102 Z291 102),Z4399,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1407,Z5496,Z1407,Z1407⟩,⟨(R u44 (R u12 Z2252 12) 44),(R (R Z6446 u64 64) u128 128),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3023,Z7735,Z3023,Z3023⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4580,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u93 Z1531 93),Z5633,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3254⟩,⟨⟨Z1096,Z5102,Z1096,Z1096⟩,⟨(R Z1814 u103 103),Z5843,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2659,Z6905,Z2659,Z2659⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4182,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1321,(R (R Z5402 u20 20) u84 84),Z1321,Z1321⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6156 u7 7),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R Z2888 u128 128),Z7345,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R u8 (R Z377 u7 7) 8) u16 16),Z4447,(R (R u8 (R Z377 u7 7) 8) u16 16),(R (R u8 (R Z377 u7 7) 8) u16 16)⟩,⟨(R u12 Z1432 12),Z5517,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2314 109),(R (R Z6490 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3046,(R (R Z7814 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4678,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5652,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2527 49),(R Z6737 u7 7),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3395⟩,⟨⟨Z1134,Z5189,Z1134,Z1134⟩,⟨Z1831,Z5860,Z1831,Z1831⟩,⟨(R u113 Z2714 113),Z7007,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4288 u20 20) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1349,Z5418,Z1349,Z1349⟩,⟨Z2180,Z6204,Z2180,Z2180⟩,⟨Z2962,(R (R Z7538 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨Z491,Z4487,Z491,Z491⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5548,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2332 45),Z6552,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3080⟩,⟨⟨Z883,Z4718,Z883,Z883⟩,⟨(R u80 Z1644 80),Z5705,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2574,Z6813,Z2574,Z2574⟩,Z3489⟩,⟨⟨Z1177,(R (R Z5328 u20 20) u84 84),Z1177,Z1177⟩,⟨Z1860,Z5964,Z1860,Z1860⟩,⟨Z2773,(R Z7098 u7 7),Z2773,Z2773⟩,Z3817⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4319,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1383,Z5453,Z1383,Z1383⟩,⟨Z2232,(R (R Z6292 u64 64) u128 128),Z2232,Z2232⟩,⟨Z2988,(R (R Z7686 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u15 Z531 15),Z4538,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1499 93),Z5583,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),Z6608,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z981,(R (R Z5082 u20 20) u84 84),Z981,Z981⟩,⟨Z1736,Z5771,Z1736,Z1736⟩,⟨(R u113 Z2613 113),Z6858,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3563⟩,⟨⟨Z1201,(R (R Z5348 u20 20) u84 84),Z1201,Z1201⟩,⟨(R u102 Z1957 102),Z6016,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2820,(R (R (R Z7144 u7 7) u64 64) u128 128),Z2820,Z2820⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4152,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5375 u20 20) u84 84),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u39 Z2036 39),(R Z6106 u7 7),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R Z2865 u64 64),(R (R Z7271 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4410,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1411,Z5500,Z1411,Z1411⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6456,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3030,(R (R Z7758 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4588,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),Z5637,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),(R Z6713 u7 7),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1107,Z5121,Z1107,Z1107⟩,⟨Z1819,Z5847,Z1819,Z1819⟩,⟨Z2666,Z6920,Z2666,Z2666⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4254 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1328,(R (R Z5406 u20 20) u84 84),Z1328,Z1328⟩,⟨(R u109 Z2116 109),(R (R (R Z6168 u7 7) u64 64) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2892 u128 128),Z7362,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4455,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1452,Z5526,Z1452,Z1452⟩,⟨(R u109 Z2318 109),Z6504,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3050,Z7840,Z3050,Z3050⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4687,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1590 93),Z5688,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z6747 u7 7) u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3452⟩,⟨⟨Z1142,(R (R Z5313 u20 20) u84 84),Z1142,Z1142⟩,⟨(R u44 Z1835 44),Z5866,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2734,(R Z7041 u7 7),Z2734,Z2734⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4296 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1355,Z5427,Z1355,Z1355⟩,⟨(R Z2185 u108 108),Z6224,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2972,(R (R Z7611 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨Z503,Z4498,Z503,Z503⟩,⟨(R u93 Z1487 93),Z5568,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),(R (R Z6566 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z927,Z4724,Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5713,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),Z6830,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3498⟩,⟨⟨Z1181,(R (R Z5334 u20 20) u84 84),Z1181,Z1181⟩,⟨Z1867,Z5982,Z1867,Z1867⟩,⟨Z2778,(R Z7110 u7 7),Z2778,Z2778⟩,Z3829⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4347,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1391,Z5463,Z1391,Z1391⟩,⟨(R Z2238 u108 108),Z6384,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2992,Z7703,Z2992,Z2992⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4547,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1503 29),Z5587,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6624,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z986 u84 84),(R (R Z5087 u20 20) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u102 Z1751 102),Z5776,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2617 113),Z6875,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3589⟩,⟨⟨(R u8 Z1209 8),(R (R Z5352 u20 20) u84 84),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u102 Z1967 102),(R (R Z6028 u64 64) u128 128),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2834 u103 103),(R Z7160 u7 7),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u8 Z1217 8),(R (R Z5360 u20 20) u84 84),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u102 Z1974 102),Z6046,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2840,(R (R (R Z7172 u7 7) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z244,Z4367,Z244,Z244⟩,⟨Z1396,Z5472,Z1396,Z1396⟩,⟨(R u44 Z2244 44),Z6414,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2997,Z7720,Z2997,Z2997⟩⟩,⟨⟨(R u12 Z567 12),Z4567,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1508 29),Z5606,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2492 49),Z6676,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u93 Z1070 93),Z5092,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1770 39),Z5786,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2645,(R Z6885 u7 7),Z2645,Z2645⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4167,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1287 93),(R (R Z5380 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2048 8),(R Z6122 u7 7),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2873,Z7330,Z2873,Z2873⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4422,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1417,Z5506,Z1417,Z1417⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6470,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3035,(R (R Z7775 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4660,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5645,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2520 113),Z6720,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3333⟩,⟨⟨Z1119,Z5172,Z1119,Z1119⟩,⟨Z1824,Z5852,Z1824,Z1824⟩,⟨(R Z2677 u84 84),Z6971,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4266 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1337,(R (R Z5411 u20 20) u84 84),Z1337,Z1337⟩,⟨(R u44 Z2149 44),Z6186,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2928 113),Z7383,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,Z4466,Z459,Z459⟩,⟨(R (R Z1465 u76 76) u84 84),Z5532,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2323 109),Z6528,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u44 Z3060 44)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4702,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R Z1628 u64 64),Z5696,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2552 113),Z6761,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3460⟩,⟨⟨Z1147,(R (R Z5320 u20 20) u84 84),Z1147,Z1147⟩,⟨Z1847,Z5871,Z1847,Z1847⟩,⟨(R u102 Z2763 102),(R Z7057 u7 7),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4306 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1360,Z5438,Z1360,Z1360⟩,⟨(R u44 Z2197 44),Z6250,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2979,(R (R Z7642 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R Z508 u76 76),Z4507,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1492 93),Z5573,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6580,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R Z932 u84 84),Z4732,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5742,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),Z6842,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3506⟩,⟨⟨Z1194,(R (R Z5339 u20 20) u84 84),Z1194,Z1194⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5994,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u39 Z2795 39),(R Z7124 u7 7),(R u39 Z2795 39),(R u39 Z2795 39)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4138,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1231,(R (R Z5366 u20 20) u84 84),Z1231,Z1231⟩,⟨(R u39 Z1983 39),Z6080,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2846,Z7180,Z2846,Z2846⟩⟩,⟨⟨(R u102 Z282 102),Z4378,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1404,Z5492,Z1404,Z1404⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6436,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3006,Z7730,Z3006,Z3006⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4575,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1528 93),Z5615,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),Z6692,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u93 Z1083 93),Z5098,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1801,Z5839,Z1801,Z1801⟩,⟨(R Z2652 u20 20),(R Z6893 u7 7),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4178,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1307,(R (R Z5399 u20 20) u84 84),Z1307,Z1307⟩,⟨(R u102 Z2068 102),(R Z6138 u7 7),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2882,Z7341,Z2882,Z2882⟩⟩,⟨⟨(R u8 Z372 8),Z4442,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u12 Z1425 12),Z5510,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2306 45),Z6480,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3043,Z7803,Z3043,Z3043⟩⟩,⟨⟨Z722,Z4668,Z722,Z722⟩,⟨(R u29 Z1566 29),Z5649,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),(R Z6734 u7 7),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3341⟩,⟨⟨Z1128,Z5180,Z1128,Z1128⟩,⟨Z1828,Z5857,Z1828,Z1828⟩,⟨(R u49 Z2682 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4276 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1346,(R (R Z5415 u20 20) u84 84),Z1346,Z1346⟩,⟨Z2156,Z6196,Z2156,Z2156⟩,⟨Z2946,(R (R Z7397 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z473 12),Z4474,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1473 29),Z5541,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),Z6536,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3067⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4712,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5701,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),Z6774,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3465⟩,⟨⟨(R Z1172 u7 7),(R (R Z5324 u20 20) u84 84),(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1854,(R Z5958 u7 7),Z1854,Z1854⟩,⟨(R u102 Z2770 102),(R Z7066 u7 7),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3813⟩⟩,⟨⟨⟨Z141,(R (R Z4311 u20 20) u84 84),Z141,Z141⟩,⟨Z1370,Z5449,Z1370,Z1370⟩,⟨(R Z2215 u47 47),Z6284,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2985,Z7676,Z2985,Z2985⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4527,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1496 93),Z5578,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z6598 u64 64) u128 128),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z960 u20 20),(R (R Z5077 u20 20) u84 84),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1733 u38 38),Z5768,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2604 113),Z6850,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3540⟩,⟨⟨Z1198,(R (R Z5345 u20 20) u84 84),Z1198,Z1198⟩,⟨(R u102 Z1953 102),Z6006,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2815,(R Z7137 u7 7),Z2815,Z2815⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4147,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5370 u20 20) u84 84),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R u39 (R Z2002 u7 7) 39) u47 47),(R (R Z6098 u64 64) u128 128),(R (R u39 (R Z2002 u7 7) 39) u47 47),(R (R u39 (R Z2002 u7 7) 39) u47 47)⟩,⟨Z2856,Z7245,Z2856,Z2856⟩⟩,⟨⟨(R u102 Z292 102),Z4400,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1408,Z5497,Z1408,Z1408⟩,⟨(R u44 Z2253 44),(R (R Z6448 u64 64) u128 128),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3026,(R (R Z7740 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4583,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1532 93),Z5634,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),Z6704,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3258 u128 128)⟩,⟨⟨Z1098,Z5109,Z1098,Z1098⟩,⟨Z1815,Z5844,Z1815,Z1815⟩,⟨Z2660,Z6906,Z2660,Z2660⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4183,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1322,(R (R Z5403 u20 20) u84 84),Z1322,Z1322⟩,⟨(R u45 Z2084 45),(R Z6160 u7 7),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2889,Z7351,Z2889,Z2889⟩⟩,⟨⟨(R (R u8 (R Z378 u7 7) 8) u16 16),Z4450,(R (R u8 (R Z378 u7 7) 8) u16 16),(R (R u8 (R Z378 u7 7) 8) u16 16)⟩,⟨Z1440,Z5518,Z1440,Z1440⟩,⟨(R u109 Z2315 109),(R (R Z6492 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3047,(R (R Z7817 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),Z4679,(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1580 93),Z5660,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),(R Z6740 u7 7),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3399⟩,⟨⟨Z1137,Z5190,Z1137,Z1137⟩,⟨(R u44 Z1832 44),Z5861,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2719 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4292 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1350,Z5419,Z1350,Z1350⟩,⟨Z2182,Z6210,Z2182,Z2182⟩,⟨Z2965,(R (R Z7545 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z492,Z4490,Z492,Z492⟩,⟨(R u93 Z1484 93),Z5549,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),Z6556,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3082⟩,⟨⟨(R Z906 u20 20),Z4719,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u80 Z1646 80),Z5706,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2575,Z6818,Z2575,Z2575⟩,Z3493⟩,⟨⟨Z1178,(R (R Z5329 u20 20) u84 84),Z1178,Z1178⟩,⟨Z1863,Z5966,Z1863,Z1863⟩,⟨(R u102 Z2774 102),(R (R (R Z7106 u7 7) u64 64) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4326,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1388,Z5454,Z1388,Z1388⟩,⟨Z2235,Z6354,Z2235,Z2235⟩,⟨Z2989,(R (R Z7687 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z554,Z4539,Z554,Z554⟩,⟨Z1500,Z5584,Z1500,Z1500⟩,⟨(R u109 Z2420 109),Z6614,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3158⟩,⟨⟨(R Z983 u84 84),(R (R Z5083 u20 20) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1737 u38 38),Z5772,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2614 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3564⟩,⟨⟨Z1203,(R (R Z5349 u20 20) u84 84),Z1203,Z1203⟩,⟨(R u102 Z1962 102),Z6020,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2822,(R Z7148 u7 7),Z2822,Z2822⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4162,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1254,(R (R Z5376 u20 20) u84 84),Z1254,Z1254⟩,⟨(R u39 (R u8 Z2037 8) 39),(R Z6108 u7 7),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z2867,Z7278,Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4414,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1412,Z5502,Z1412,Z1412⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6458,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3031,(R (R Z7762 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨Z671,Z4651,Z671,Z671⟩,⟨(R u93 Z1536 93),Z5639,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2516 113),Z6714,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3263⟩,⟨⟨Z1108,Z5132,Z1108,Z1108⟩,⟨(R u44 Z1820 44),Z5848,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2668,Z6923,Z2668,Z2668⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4256 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1329,(R (R Z5407 u20 20) u84 84),Z1329,Z1329⟩,⟨(R u109 Z2121 109),Z6170,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,(R (R Z7369 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z446 65),Z4458,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5527,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2319 109),Z6512,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3051,(R (R Z7847 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4690,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1592 93),Z5690,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2532 49),Z6748,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3454⟩,⟨⟨Z1143,(R (R Z5314 u20 20) u84 84),Z1143,Z1143⟩,⟨(R u44 Z1836 44),Z5867,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2736,(R Z7042 u7 7),Z2736,Z2736⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4298 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1356,Z5428,Z1356,Z1356⟩,⟨(R Z2186 u108 108),Z6228,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2973,Z7618,Z2973,Z2973⟩⟩,⟨⟨Z504,Z4499,Z504,Z504⟩,⟨(R u93 Z1488 93),Z5569,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),(R (R Z6567 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3100 u128 128)⟩,⟨⟨Z928,Z4726,Z928,Z928⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5715,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),Z6831,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3500⟩,⟨⟨Z1182,(R (R Z5335 u20 20) u84 84),Z1182,Z1182⟩,⟨(R Z1868 u108 108),Z5984,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u102 Z2779 102),(R (R (R Z7117 u7 7) u64 64) u128 128),(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4354,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1392,Z5466,Z1392,Z1392⟩,⟨(R Z2239 u108 108),(R (R Z6400 u64 64) u128 128),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2993,(R (R Z7704 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4550,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1504 29),Z5592,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2470 80),(R (R Z6628 u64 64) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R Z3182 u64 64)⟩,⟨⟨Z988,Z5088,Z988,Z988⟩,⟨(R u102 Z1755 102),Z5777,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2626,(R (R Z6877 u64 64) u128 128),Z2626,Z2626⟩,Z3591⟩,⟨⟨Z1210,(R (R Z5353 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u102 Z1969 102),(R Z6030 u7 7),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2836 u103 103),(R (R (R Z7162 u7 7) u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27597 ok27597)
