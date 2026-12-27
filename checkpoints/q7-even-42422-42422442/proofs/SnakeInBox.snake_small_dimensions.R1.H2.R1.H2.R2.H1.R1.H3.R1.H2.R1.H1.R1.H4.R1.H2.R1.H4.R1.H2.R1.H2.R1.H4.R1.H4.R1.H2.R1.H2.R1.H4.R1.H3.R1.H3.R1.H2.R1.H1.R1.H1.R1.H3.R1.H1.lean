import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s31679 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (node (lf 15637880997) (lf 9298023790048298139676) (lf 15637880997) (lf 15637880997)) (node (lf 1663051) (lf 1130493675819008012) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 828743699055116308) (lf 1941613) (lf 1941613))) (node (node (lf 109960357789828) (lf 774708756708950046) (lf 109960357789828) (lf 109960357789828)) (node (lf 35737416605713) (lf 7896017206044386557996) (lf 35737416605713) (lf 35737416605713)) (node (lf 65426915254343) (lf 891803996086911014) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 1098968476816900132) (lf 16309182643) (lf 16309182643))) (node (node (lf 5704491029) (lf 1135019264605519939) (lf 5704491029) (lf 5704491029)) (node (lf 35737953558581) (lf 7084369478396991160372) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 1130538762373087342) (lf 1810587) (lf 1810587)) (node (lf 1139548161054703836) (lf 16509747268) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12684861589) (lf 1135007169977434128) (lf 12684861589) (lf 12684861589)) (node (lf 4228309023) (lf 8265096213702441074752) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 9002749775282748817420) (lf 1892515) (lf 1892515)) (lf 3309863))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 123155772080156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871693) (lf 891797947900542990) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 127553281785876) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42334217805837) (lf 918841537910636588) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 7822338316140471222316) (lf 1482805) (lf 1482805)) (node (lf 135804653084887) (lf 138005084799024) (lf 135804653084887) (lf 135804653084887)) (node (lf 134705544077493) (lf 101166210285606) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1237015) (lf 15033720928) (lf 1237015) (lf 1237015)) (node (lf 499755) (lf 7896125296833490157620) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 6789077433839769534472) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 129757942218856) (lf 3162371) (lf 3162371))) (node (node (lf 15100797085) (lf 13690830864) (lf 15100797085) (lf 15100797085)) (node (lf 581699) (lf 117661166649416) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 9395798028) (lf 7852564517) (lf 7852564517)) (lf 3473717))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 846771849111306380) (lf 7084369466302363254814) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130856783528078) (lf 1130538756333289492) (lf 130856783528078) (lf 130856783528078)) (node (lf 1648379043718676526) (lf 9076545764274534137878) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 25840603766799) (lf 1135006073083625524) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322458773) (lf 7822230230848925761582) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401685) (lf 118755510911044) (lf 5973401685) (lf 5973401685)) (node (lf 1112522164304265398) (lf 130849266237488) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963857191810515078) (lf 1008892084880637968) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466539) (lf 9298023804341949300790) (lf 1466539) (lf 1466539)) (node (lf 9298167940976408625308) (lf 9127362568) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3375377)) (node (node (lf 10773348923200854310916) (lf 7084324429206577840156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821732469624815622) (lf 8265105231896812109908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 7969660050658608447502) (lf 7986798663) (lf 7986798663)) (lf 3178821))) (node (node (node (lf 13355786375) (lf 548880) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 8265105202209998159902) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726248130400632900) (lf 747687708499165220) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584161841) (lf 108861718052886) (lf 7584161841) (lf 7584161841))) (node (node (lf 26939175837705) (lf 1135012670153392192) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015777091751) (lf 105564793733166) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622493385) (lf 16846094424) (lf 123709622493385) (lf 123709622493385)) (node (lf 7852597337) (lf 7969885253729721565240) (lf 7852597337) (lf 7852597337))) (node (node (lf 1261056277933637652) (lf 1080958476085461008) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12953559221) (lf 9298167919530025418806) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095064) (lf 6789068428839538032652) (lf 123709958095064) (lf 123709958095064)) (lf 3359007)) (node (node (lf 12282355879) (lf 7379508363183486566428) (lf 12282355879) (lf 12282355879)) (node (lf 57730333745221) (lf 137997836484616) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960349040712) (lf 127552879132686) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3539277)))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1138821) (lf 1138821)) (node (lf 127555698213028) (lf 109961632350236) (lf 127555698213028) (lf 127555698213028)) (node (lf 1925323) (lf 1130504670935449612) (lf 1925323) (lf 1925323)) (node (lf 62129722466349) (lf 828743699860488212) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624254603) (lf 900827138461597726) (lf 13624254603) (lf 13624254603)) (node (lf 11216124835161333678124) (lf 98967589650476) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 47834326425623) (lf 972868789379727398) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566549) (lf 108862657576996) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516339626131) (lf 963886874261880899) (lf 99516339626131) (lf 99516339626131)) (node (lf 466999) (lf 8264961099116549947444) (lf 466999) (lf 466999)) (node (lf 1826971) (lf 7969624018563054534664) (lf 1826971) (lf 1826971)) (node (lf 9335178535360133824700) (lf 129755660517446) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117414155484147122316) (lf 954868679756480528) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575583) (lf 117660629778496) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 9395634188) (lf 1990851) (lf 1990851)) (lf 3457325))) (node (node (node (lf 1409359877) (lf 3178869) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416781) (lf 6420241643651337650206) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097464460) (lf 1071941932995690510) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307497500845) (lf 9002983966861419020308) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293049477) (lf 1135001675037114412) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 112161729380396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 12349300792) (lf 135804250415255) (lf 135804250415255)) (node (lf 1103514964915290292) (lf 127554489745446) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3691241495) (lf 1135039060579942512) (lf 3691241495) (lf 3691241495)) (node (lf 1007679) (lf 112162266251316) (lf 1007679) (lf 1007679)) (node (lf 6241755165) (lf 8707538817509052563464) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 130857722298476) (lf 3350935) (lf 3350935))) (node (node (lf 15033680028) (lf 1080987063388209168) (lf 15033680028) (lf 15033680028)) (node (lf 1663171) (lf 138551887888456) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 9002902897670079692812) (lf 15638241445) (lf 15638241445)) (lf 3424567))) (node (node (node (lf 1543577607) (lf 94568939094032) (lf 1543577607) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 9297978755151535980574) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 82471626866710) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 972859988790083606) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9961448981879765196806) (lf 900827140072210486) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 9002857884217955877012) (lf 98967723868206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401673) (lf 138005084799044) (lf 5973401673) (lf 5973401673)) (node (lf 7986913385) (lf 15838576688) (lf 7986913385) (lf 7986913385))) (node (node (lf 1543675913) (lf 783713199668314128) (lf 1543675913) (lf 1543675913)) (node (lf 2056363) (lf 109963377180726) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 8781541966586139164680) (lf 6376054815) (lf 6376054815)) (lf 3277077)) (node (node (lf 11611185285) (lf 8855211860285916020764) (lf 11611185285) (lf 11611185285)) (node (lf 13490512007) (lf 123159530176596) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 90169483231246) (lf 16577798375) (lf 16577798375)) (lf 3162439))) (node (node (node (lf 11208417415) (lf 810737553593761820) (lf 11208417415) (lf 11208417415)) (node (lf 855780147877691534) (lf 9298167906335885885470) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771155) (lf 891802896575283236) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507124990184) (lf 129752439291926) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1225005488064806920) (lf 12885450816) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 135802102669479) (lf 8265060175009817395246) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866671304) (lf 16846258284) (lf 123159866671304) (lf 123159866671304)) (node (lf 729145) (lf 129754720993336) (lf 729145) (lf 729145))) (node (node (lf 253979) (lf 900815587817930768) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 138550679928886) (lf 12685058221) (lf 12685058221)) (node (lf 876647) (lf 8559955859918876213260) (lf 876647) (lf 876647)) (lf 3490079)) (node (node (lf 15503646887) (lf 8264952078723155656732) (lf 15503646887) (lf 15503646887)) (node (lf 12101460469257547055112) (lf 9127026696) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16175145189) (lf 675621311187435540) (lf 16175145189) (lf 16175145189)) (lf 3473749)))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (node (lf 127555698196616) (lf 8855355975473992138780) (lf 127555698196616) (lf 127555698196616)) (node (lf 42336231399437) (lf 1044920335097200652) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873069) (lf 9002839851673342902292) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7453250302387237781643) (lf 10603749406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 100067101294636) (lf 3691421747) (lf 3691421747)) (node (lf 103366625961301253300994070) (lf 1071947981182058534) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329169461) (lf 130852890460196) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108525670533) (lf 14227767363) (lf 117108525670533) (lf 117108525670533)) (node (lf 532537) (lf 7822284277342989189172) (lf 532537) (lf 532537)) (node (lf 2056395) (lf 5534689829625983565832) (lf 2056395) (lf 2056395)) (node (lf 8389533793) (lf 9002983994349209714758) (lf 8389533793) (lf 8389533793))) (node (node (lf 10551960982613777399830) (lf 12885426192) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 864796144030826654) (lf 138551351017536) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7315726437) (lf 1107962482066325516) (lf 7315726437) (lf 7315726437)) (lf 3506479))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 90673421184014633310388236) (lf 9297933719155262193694) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13624729743) (lf 1130485979774369812) (lf 13624729743) (lf 13624729743)) (node (lf 8855504637150434525356) (lf 9003074038853966594068) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 774704907278172292) (lf 13087637548) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101716973740181) (lf 117659287601196) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 1071957876786708536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798647) (lf 891813885987192880) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447049751) (lf 16912769148) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548467) (lf 8265105214304626065460) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 91268592222216) (lf 16980386013) (lf 16980386013)) (node (lf 3178761) (lf 9076843038133824847960) (lf 3178761) (lf 3178761))) (node (node (lf 303139) (lf 16912449552) (lf 303139) (lf 303139)) (node (lf 97926681115943860034904130) (lf 9298113888429124780108) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1099008067021611172) (lf 130851279847436) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3506491))) (node (node (node (lf 2617368583) (lf 105564055535632) (lf 2617368583) (lf 2617368583)) (node (lf 26941189316623) (lf 109961766567966) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309215443) (lf 891797948437413910) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 101165136543766) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 96217938911367) (lf 12215148598) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508503) (lf 9297978763947629002798) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973385289) (lf 1130522267014070342) (lf 5973385289) (lf 5973385289)) (node (lf 974937) (lf 1044953867785797680) (lf 974937) (lf 974937))) (node (node (lf 5972877321) (lf 1008893184392282128) (lf 5972877321) (lf 5972877321)) (node (lf 4362575917) (lf 8265096208204882935862) (lf 4362575917) (lf 4362575917)) (node (lf 1827031) (lf 130851011411976) (lf 1827031) (lf 1827031)) (lf 3490073)) (node (node (lf 1368103) (lf 7527055294175667142684) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 123159664394326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 78069889368078) (lf 16040911047) (lf 16040911047)) (lf 3342663))) (node (node (node (lf 1122313) (lf 954848888547205148) (lf 1122313) (lf 1122313)) (node (lf 1071961176664227982) (lf 138549069316126) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771093) (lf 1130533259848810532) (lf 134704738771093) (lf 134704738771093)) (node (lf 1990771) (lf 9003056025554968707094) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 954873077803057219) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 8855392014166615818286) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 16510050422) (lf 778315) (lf 778315)) (node (lf 1007723) (lf 9076770962947600744504) (lf 1007723) (lf 1007723))) (node (node (lf 1269899) (lf 864790088797028368) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 9298059838636526469184) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 82472767504396) (lf 1892581) (lf 1892581)) (lf 3227941)) (node (node (lf 8486322024707295297670) (lf 8264961085922410414108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 1130522262853320712) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925227) (lf 7969669061156398088212) (lf 1925227) (lf 1925227)) (lf 3408215)))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 8855392004271011168284) (lf 11611234443) (lf 11611234443)) (node (lf 12249124504285601153092) (lf 738675560569667598) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104396091621) (lf 1107966880113000468) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 24740152582149) (lf 864785697394393132) (lf 24740152582149) (lf 24740152582149)) (node (lf 12282388627) (lf 9298023798844391161900) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 138001997414448) (lf 119311441748167) (lf 119311441748167)) (node (lf 134706483601589) (lf 828753594659766310) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 954848892909928580) (lf 14362001475) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526453) (lf 7822320306140008218676) (lf 12953526453) (lf 12953526453)) (node (lf 6510321749) (lf 7969660047360073564168) (lf 6510321749) (lf 6510321749)) (node (lf 925761) (lf 129756868477016) (lf 925761) (lf 925761))) (node (node (lf 14966579351) (lf 13422362640) (lf 14966579351) (lf 14966579351)) (node (lf 12953575609) (lf 9298113886230101524552) (lf 12953575609) (lf 12953575609)) (node (lf 7852630117) (lf 8707691942095406694412) (lf 7852630117) (lf 7852630117)) (lf 3309873))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 7084360459103108497438) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040648847) (lf 10403086356) (lf 16040648847) (lf 16040648847)) (node (lf 1957999) (lf 747680004737122326) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980775231620) (lf 13087653934) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103916265447573) (lf 9298239971626505338924) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061472918) (lf 108862053597252) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805189939383) (lf 1062950674377408560) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100615985488007) (lf 810733698323546128) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564851) (lf 123157382692916) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 828737102790721544) (lf 14832803997) (lf 14832803997)) (lf 3162383)) (node (node (lf 1400995) (lf 7526983236581629083676) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 9298167931624653324364) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 8707836057283482812428) (lf 7047274535) (lf 7047274535)) (lf 3440961))) (node (node (node (lf 4765048839) (lf 138546786885648) (lf 4765048839) (lf 4765048839)) (node (lf 61026049777679) (lf 9298077834343338311710) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 1071941933532561430) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 9076626829067826954262) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 783713206178758790) (lf 963875879145463872) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855638) (lf 7822284274044454305838) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729161) (lf 1130534361642156102) (lf 729161) (lf 729161)) (node (lf 7986683961) (lf 1099008059235991600) (lf 7986683961) (lf 7986683961))) (node (node (lf 5973155861) (lf 819749693805658128) (lf 5973155861) (lf 5973155861)) (node (lf 8389107765) (lf 8265105215404137693238) (lf 8389107765) (lf 8389107765)) (node (lf 6510321753) (lf 9076770936559321677832) (lf 6510321753) (lf 6510321753)) (lf 3440925)) (node (node (lf 10847144912193109418018) (lf 9297942725255005323292) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 40136939708425) (lf 138553498501216) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 101164599672846) (lf 15503777959) (lf 15503777959)) (lf 3539273))) (node (node (node (lf 4899086345) (lf 1135014318951071772) (lf 4899086345) (lf 4899086345)) (node (lf 62125695688749) (lf 95669054717996) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098997070630109332) (lf 137999849750566) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16443662547) (lf 828752495148138532) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 13423370312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 123156980039726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 1130537662458789992) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 15570108484) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020038606868) (lf 12080021520) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 8265060184905422045248) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 6789140486433576091660) (lf 1876131) (lf 1876131)) (lf 3162407)) (node (node (lf 12416508041) (lf 7527136358968959959068) (lf 12416508041) (lf 12416508041)) (node (lf 118760746303624) (lf 1130538755527983112) (lf 118760746303624) (lf 118760746303624)) (node (lf 15906726059) (lf 9002749779680795328532) (lf 15906726059) (lf 15906726059)) (lf 3359067))))) (node (node (node (node (node (lf 548875) (lf 3375457) (lf 548875) (lf 548875)) (node (lf 15637717129) (lf 105563585773596) (lf 15637717129) (lf 15637717129)) (node (lf 1679563) (lf 747682759690207244) (lf 1679563) (lf 1679563)) (node (lf 59930564993069) (lf 9932505108) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1006739467) (lf 783715955963707422) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446957) (lf 8264952087519248678956) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106488855) (lf 1130512369261789222) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 101166076067876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5704687637) (lf 1135019269370642508) (lf 5704687637) (lf 5704687637)) (node (lf 3825655861) (lf 7379517383576880857140) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 1130538762775740532) (lf 1827027) (lf 1827027)) (node (lf 1139548161054703804) (lf 1108013059601662020) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14832345237) (lf 12214255632) (lf 14832345237) (lf 14832345237)) (node (lf 4228243487) (lf 8855392024062220468288) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 91268860657676) (lf 1990891) (lf 1990891)) (lf 3326247))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 9298239962830412316700) (lf 1417261) (lf 1417261)) (node (lf 129757137707210) (lf 10403037198) (lf 129757137707210) (lf 129757137707210)) (node (lf 132507057627309) (lf 129752305074196) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 95118293049483) (lf 1008900885470511148) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339638464533) (lf 7896125292435443646508) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 138005219033136) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041812513980628) (lf 11140628518) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 2080563219) (lf 15033172035) (lf 2080563219) (lf 2080563219)) (node (lf 1007677) (lf 8265060178308352278580) (lf 1007677) (lf 1007677)) (node (lf 8389369941) (lf 7305586267904576503816) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 130857453863016) (lf 3187075) (lf 3187075))) (node (node (lf 15101075615) (lf 1135023662652096528) (lf 15101075615) (lf 15101075615)) (node (lf 614467) (lf 123158724870216) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1062926485121695756) (lf 6778560549) (lf 6778560549)) (lf 3506485))) (node (node (node (lf 738671712145571973) (lf 3178881) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1062952877763674276) (lf 7527091324072197799966) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130856783495310) (lf 738675561106538518) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194347) (lf 828744798566744086) (lf 16175194347) (lf 16175194347))) (node (node (lf 81604190059559036492267526) (lf 12080930868) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 6936804533563976614036) (lf 8264952088618760306734) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401685) (lf 138003205521476) (lf 5973401685) (lf 5973401685)) (node (lf 135805122822326) (lf 13288128560) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 963870386419851410) (lf 1134992876326060048) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1466523) (lf 105565330604086) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 972852292208853000) (lf 1826911) (lf 1826911)) (lf 3408145)) (node (node (lf 10773348927598900822020) (lf 7527046286976412385308) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027736550504384708614) (lf 117661971955796) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798631) (lf 675618012652552206) (lf 7986798631) (lf 7986798631)) (lf 3195205))) (node (node (node (lf 10134610055) (lf 1597456) (lf 10134610055) (lf 10134610055)) (node (lf 105015105872015) (lf 8855401012569777553438) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762089264516544363790356) (lf 137999715532836) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 9076689879462610255894) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035244958226898321416) (lf 1135012667535679552) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 105015777091735) (lf 8265042160611307880494) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159866687700) (lf 15570526312) (lf 123159866687700) (lf 123159866687700)) (node (lf 7852597305) (lf 9076689898154307928120) (lf 7852597305) (lf 7852597305))) (node (node (lf 1261056277933637640) (lf 1135001672419213328) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12953559213) (lf 123157516910646) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 666609715228344332) (lf 843877) (lf 843877)) (lf 3408159)) (node (node (lf 11745419399) (lf 7527082315773431414812) (lf 11745419399) (lf 11745419399)) (node (lf 48933166948361) (lf 1130504670667014152) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789404873) (lf 129751902421006) (lf 132506789404873) (lf 132506789404873)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 127554490237064) (lf 7822338307344378200092) (lf 127554490237064) (lf 127554490237064)) (node (lf 1663115) (lf 85221546950668) (lf 1663115) (lf 1663115)) (node (lf 68726792233005) (lf 101165002326036) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476787339) (lf 1080953531370700830) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914795126800) (lf 7084369473998944649260) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 65427317907527) (lf 1130522264866586662) (lf 65427317907527) (lf 65427317907527)) (node (lf 8389566517) (lf 118758262374436) (lf 8389566517) (lf 8389566517))) (node (node (lf 117108525670547) (lf 1135023665269669972) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543157) (lf 9297978767246163886132) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 8707493781512778776584) (lf 1728715) (lf 1728715)) (node (lf 1024113) (lf 130855172161606) (lf 1024113) (lf 1024113))) (node (node (lf 1302559) (lf 1008911876090232848) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 123158187999296) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 972854491231944716) (lf 1990819) (lf 1990819)) (lf 3506477))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 7084324430306089467934) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464460) (lf 1130534357884059662) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127393965) (lf 9076770943156391444500) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479093893) (lf 1135014320024813612) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025198314593337364) (lf 8855392013067104190508) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 16845832248) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041811574325428) (lf 129753513033766) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5838725143) (lf 16107462768) (lf 5838725143) (lf 5838725143)) (node (lf 417835) (lf 8265096207105371308084) (lf 417835) (lf 417835)) (node (lf 8389369885) (lf 9076473698983914684424) (lf 8389369885) (lf 8389369885)) (node (lf 3449251) (lf 134156257230956) (lf 3449251) (lf 3449251))) (node (node (lf 123158188507292) (lf 15033171984) (lf 123158188507292) (lf 123158188507292)) (node (lf 1728707) (lf 7896161338824648720460) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 118756651761676) (lf 16443613413) (lf 16443613413)) (lf 3506487))) (node (node (node (lf 2617319431) (lf 107213926793232) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763625100) (lf 100066161770526) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430150867) (lf 137998776008726) (lf 14430150867) (lf 14430150867)) (node (lf 16175194287) (lf 1107967979624464406) (lf 16175194287) (lf 16175194287))) (node (node (lf 96217938911371) (lf 1008906383028650038) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 7896026214343152943150) (lf 1499191) (lf 1499191)) (node (lf 729175) (lf 138005219033156) (lf 729175) (lf 729175)) (node (lf 7986913369) (lf 15972810800) (lf 7986913369) (lf 7986913369))) (node (node (lf 3825393685) (lf 819741997224149008) (lf 3825393685) (lf 3825393685)) (node (lf 9224227824150015983770) (lf 7896125297933001785398) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 118756383326216) (lf 15101321431) (lf 15101321431)) (lf 3375385)) (node (node (lf 15369347237) (lf 94568469331996) (lf 15369347237) (lf 15369347237)) (node (lf 127008023060679) (lf 9298239993616737894484) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 747675606690611214) (lf 15638257863) (lf 15638257863)) (lf 3211591))) (node (node (node (lf 13355901063) (lf 900805692213452828) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260774) (lf 123155906297886) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530389) (lf 1130512369127571492) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175186156) (lf 134150485868566) (lf 16175186156) (lf 16175186156))) (node (node (lf 1225005488064790536) (lf 13087801408) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 135802102669463) (lf 9298077843139431333934) (lf 135802102669463) (lf 135802102669463)) (node (lf 778333) (lf 15973179502) (lf 778333) (lf 778333)) (node (lf 7047159865) (lf 130854232637496) (lf 7047159865) (lf 7047159865))) (node (node (lf 1286299) (lf 1080959575597105168) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 7527172407557188288576) (lf 12685058205) (lf 12685058205)) (node (lf 843843) (lf 8707529812508821061644) (lf 843843) (lf 843843)) (lf 3522847)) (node (node (lf 100617059360903) (lf 9297969746852769595420) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135754527523827993837576) (lf 10402988040) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241481) (lf 6789077440436839301140) (lf 15638241481) (lf 15638241481)) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 9298077833243826683932) (lf 1400875) (lf 1400875)) (node (lf 59929625468997) (lf 1130533258238197772) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127639757) (lf 9932668948) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1155085) (lf 13087522846) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 7527136367765052981292) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 1130537658029604902) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 112434676543674628493180980) (lf 134151425392676) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 117110136348821) (lf 14228676692) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719541) (lf 8265006135112823734324) (lf 106115288719541) (lf 106115288719541)) (node (lf 1663131) (lf 666607514862911496) (lf 1663131) (lf 1663131)) (node (lf 8389533761) (lf 9076770970644182138950) (lf 8389533761) (lf 8389533761))) (node (node (lf 10551960982613777399822) (lf 963880277192015888) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 112163608428616) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 7305739392490930634764) (lf 7852597349) (lf 7852597349)) (lf 3178801))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238059478307651596) (lf 94568603549726) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040681615) (lf 747682760227078164) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007368015970476) (lf 9076897043945958047764) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918820095354028164) (lf 900827139535339566) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702591025331) (lf 8855446056262632734764) (lf 134702591025331) (lf 134702591025331)) (node (lf 8191327264458147414166) (lf 1130534360702631992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 12348489776) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985488019) (lf 16912449603) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548459) (lf 117659824472116) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 828737101985349640) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 9076897081329353392216) (lf 3211529) (lf 3211529))) (node (node (lf 319523) (lf 6346391615862070296604) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 116561923440716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 134149814779916) (lf 1892455) (lf 1892455)) (lf 3350935))) (node (node (node (lf 4764852231) (lf 109964249595920) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060967) (lf 7896125284738862252062) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134419) (lf 10403102742) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 7969822184643240591382) (lf 1974385) (lf 1974385))) (node (node (lf 10671480967) (lf 13087719478) (lf 10671480967) (lf 10671480967)) (node (lf 30239992635415) (lf 100067235512366) (lf 30239992635415) (lf 30239992635415)) (node (lf 729173) (lf 1044943975603830854) (lf 729173) (lf 729173)) (node (lf 974905) (lf 1062968266563715120) (lf 974905) (lf 974905))) (node (node (lf 5973155863) (lf 10603446288) (lf 5973155863) (lf 5973155863)) (node (lf 4362575901) (lf 8855392018564662329398) (lf 4362575901) (lf 4362575901)) (node (lf 14967038111) (lf 134149546344456) (lf 14967038111) (lf 14967038111)) (lf 3522841)) (node (node (lf 30239724199943) (lf 7895990175650529263644) (lf 30239724199943) (lf 30239724199943)) (node (lf 1646665) (lf 131955757547606) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 9529851918) (lf 16040911015) (lf 16040911015)) (lf 3408201))) (node (node (node (lf 1140924423) (lf 963856087936163868) (lf 1140924423) (lf 1140924423)) (node (lf 8781505959233624260750) (lf 7084333445201925619756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269854716114) (lf 1071946881670430756) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7986913395) (lf 9076843001849941131286) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 1080973874818842696) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 9298113871936450363438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007711) (lf 16846340214) (lf 1007711) (lf 1007711)) (node (lf 2072827) (lf 13288128580) (lf 2072827) (lf 2072827))) (node (node (lf 1286173) (lf 900818886352863248) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 109964048269376) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 8559964867118130970636) (lf 1925349) (lf 1925349)) (lf 3260709)) (node (node (lf 12416508069) (lf 9297978754052024352796) (lf 12416508069) (lf 12416508069)) (node (lf 128106595147913) (lf 1130531058946473992) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 8707538824106122330132) (lf 7449976939) (lf 7449976939)) (lf 3424599)))) (node (node (node (node (lf 1335435) (lf 3342697) (lf 1335435) (lf 1335435)) (node (lf 15772000427) (lf 9298113862040845713436) (lf 15772000427) (lf 15772000427)) (node (lf 12249052438445024641036) (lf 747682759824424974) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132507057823949) (lf 108861583835156) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 24740957921293) (lf 900814488306475052) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308953267) (lf 105564659515436) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415315) (lf 1269808) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664461525) (lf 91264028901414) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954862087519248530) (lf 14362894422) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105565532897460) (lf 8265042163909842763828) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321741) (lf 8707529810309797806088) (lf 6510321741) (lf 6510321741)) (node (lf 794689) (lf 130856380121176) (lf 794689) (lf 794689))) (node (node (lf 12819095695) (lf 1008918473160097808) (lf 12819095695) (lf 12819095695)) (node (lf 12953559225) (lf 116561655005256) (lf 12953559225) (lf 12953559225)) (node (lf 7315693637) (lf 8781478918390379118604) (lf 7315693637) (lf 7315693637)) (lf 3375413))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125901) (lf 7822230222052832739358) (lf 130303739125901) (lf 130303739125901)) (node (lf 130856783528134) (lf 972862741596012564) (lf 130856783528134) (lf 130856783528134)) (node (lf 1648379043718709350) (lf 747680006079299606) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 918828892453707908) (lf 900827139937992756) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716973625493) (lf 131952938975276) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 138001997414468) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928259798) (lf 1098979471933243440) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118208171532423) (lf 819740897712504848) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564843) (lf 9298239976024551850036) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 101164197019656) (lf 16980353229) (lf 16980353229)) (lf 3211535)) (node (node (lf 1466531) (lf 8855148809891132719132) (lf 1466531) (lf 1466531)) (node (lf 56630687899719) (lf 123158993305676) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986864231) (lf 8781623033578455236620) (lf 7986864231) (lf 7986864231)) (lf 3473729))) (node (node (node (lf 9597689991) (lf 138549404860432) (lf 9597689991) (lf 9597689991)) (node (lf 91276186993368266130636814) (lf 112160789856286) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327403610181) (lf 1130534358420930582) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584210993) (lf 10066886678) (lf 7584210993) (lf 7584210993))) (node (node (lf 9346855575561) (lf 1008911880586788928) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957927) (lf 7896071250339426730030) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509781) (lf 1130537660177088582) (lf 123709622509781) (lf 123709622509781)) (node (lf 958569) (lf 12348588088) (lf 958569) (lf 958569))) (node (node (lf 5973155849) (lf 864785690750451728) (lf 5973155849) (lf 5973155849)) (node (lf 4094009373) (lf 8855401025763917086774) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348696) (lf 78074720927756) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473693)) (node (node (lf 10847144907794593103878) (lf 95667980976156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745223) (lf 138554572243056) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 9530015758) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391821))) (node (node (node (lf 9740205138888510980100) (lf 10940022812) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416622097) (lf 7084360466799689891884) (lf 35737416622097) (lf 35737416622097)) (node (lf 1098999269653364884) (lf 1130504672680280102) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662515) (lf 90164517273636) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 954875276826345539) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 9298239972726016966702) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 1108013062084804712) (lf 1810643) (lf 1810643)) (node (lf 8389566573) (lf 15838576708) (lf 8389566573) (lf 8389566573))) (node (node (lf 10478164998020038606860) (lf 864791188308672528) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 9298077853035035983936) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 90169349013516) (lf 1925351) (lf 1925351)) (lf 3211559)) (node (node (lf 15637880999) (lf 7822284264148849655836) (lf 15637880999) (lf 15637880999)) (node (lf 127556839325832) (lf 698139315498287116) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943819) (lf 91269397528596) (lf 16040943819) (lf 16040943819)) (lf 3391835))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637880969) (lf 7822320292945868685340) (lf 15637880969) (lf 15637880969)) (node (lf 15772262603) (lf 76974068727820) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 972858889278455828) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9597722763) (lf 810737553727979550) (lf 9597722763) (lf 9597722763)) (node (lf 62125695672337) (lf 8855247897879028072492) (lf 62125695672337) (lf 62125695672337)) (node (lf 65426915254295) (lf 11141341222) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 8707691955289546227748) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 13690830915) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655861) (lf 7527091336166825705524) (lf 3825655861) (lf 3825655861)) (node (lf 1827019) (lf 6124949611188743929864) (lf 1827019) (lf 1827019)) (node (lf 1139548161054572732) (lf 118760544075846) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12684861581) (lf 900825483422728208) (lf 12684861581) (lf 12684861581)) (node (lf 12953575607) (lf 9298113881832055013440) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 828739301008605196) (lf 1925315) (lf 1925315)) (lf 3375405))) (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 131951865233436) (lf 26941055082509) (lf 26941055082509)) (node (lf 120960038027404) (lf 16845488142) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104127590605) (lf 134150351650836) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112710479093899) (lf 1080958479508570156) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864357) (lf 8265060173910305767468) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415303) (lf 138001057873976) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513980596) (lf 108862791794726) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5838659603) (lf 15033983072) (lf 5838659603) (lf 5838659603)) (node (lf 516147) (lf 8855355988668131672116) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 82472499068936) (lf 6241820701) (lf 6241820701)) (node (lf 3227907) (lf 134155988795496) (lf 3227907) (lf 3227907))) (node (node (lf 15101075613) (lf 14227767312) (lf 15101075613) (lf 15101075613)) (node (lf 680003) (lf 9298239987019668127816) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 108861046964236) (lf 15906709733) (lf 15906709733)) (lf 3522869))) (node (node (node (lf 1105927) (lf 107212852920336) (lf 1105927) (lf 1105927)) (node (lf 1062944631225090188) (lf 8264961087021922041886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071978770662473870) (lf 747682760361295894) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192090799) (lf 82467935879190) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9961448974183116652550) (lf 12080144436) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424759972) (lf 8855247898978539700270) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288983) (lf 138004279394372) (lf 6510288983) (lf 6510288983)) (node (lf 1112522164304265398) (lf 14496235568) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963870385950048390) (lf 10469212176) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056371) (lf 8265042165009354391606) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 1107960283043233800) (lf 6510338135) (lf 6510338135)) (lf 3457297)) (node (node (lf 88255274414894044026257412) (lf 7895981168451274506268) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430052551) (lf 8855446078252865290324) (lf 14430052551) (lf 14430052551)) (node (lf 6912794663) (lf 6789077437138304417806) (lf 6912794663) (lf 6912794663)) (lf 3293509))) (node (node (node (lf 11208351879) (lf 774708756574732316) (lf 11208351879) (lf 11208351879)) (node (lf 131404458746023) (lf 9298122870339612098590) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762974726248130400632852) (lf 828752501791981604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507124990184) (lf 118757322850326) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1224988445433233416) (lf 1135014321366990912) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135802505339063) (lf 8855337970971087274030) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311374647496) (lf 16846225512) (lf 119311374647496) (lf 119311374647496)) (node (lf 860249) (lf 118759604551736) (lf 860249) (lf 860249))) (node (node (lf 1261056277933621256) (lf 11543085072) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12953559197) (lf 9298239977124063477814) (lf 12953559197) (lf 12953559197)) (node (lf 876645) (lf 81373255860236) (lf 876645) (lf 876645)) (lf 3440927)) (node (node (lf 15503581351) (lf 7822230220953321111580) (lf 15503581351) (lf 15503581351)) (node (lf 57729259970569) (lf 137997836648456) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145191) (lf 130851414065166) (lf 16175145191) (lf 16175145191)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 1335429) (lf 1335429)) (node (lf 1044936279761125512) (lf 7896125283639350624284) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15772246155) (lf 10403020812) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091627) (lf 7969822183543728963604) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624270987) (lf 1134993975838007326) (lf 13624270987) (lf 13624270987)) (node (lf 11216124835161333678096) (lf 7527091331768779194412) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232641372183) (lf 1044926383417786406) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564533) (lf 127554355527716) (lf 7852564533) (lf 7852564533))) (node (node (lf 117110136283283) (lf 1135023662652096579) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543157) (lf 100067638165556) (lf 4362543157) (lf 4362543157)) (node (lf 2056403) (lf 78074452492296) (lf 2056403) (lf 2056403)) (node (lf 1024097) (lf 134153707094086) (lf 1024097) (lf 1024097))) (node (node (lf 10551816850382935736334) (lf 1080969471201902608) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819292319) (lf 9298239982621621616704) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 1044912086343614476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359023))) (node (node (node (lf 4630585349) (lf 3277175) (lf 4630585349) (lf 4630585349)) (node (lf 90671650296583557193433100) (lf 7527046288075924013086) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 129757137707148) (lf 1130537656418992142) (lf 129757137707148) (lf 129757137707148)) (node (lf 9298240007368016167116) (lf 9003056024455457079316) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112711552835717) (lf 11544059948) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593222676) (lf 9298113870836938735660) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116164759) (lf 972878684984377400) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 130853024677926) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 16107044931) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558540946620442) (lf 9298113875234985246772) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305045) (lf 90169080578056) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 135255903092846) (lf 3514795) (lf 3514795))) (node (node (lf 15033958558) (lf 1135039055815114768) (lf 15033958558) (lf 15033958558)) (node (lf 46734412161093) (lf 8265096220299510841420) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 127552744914956) (lf 15906676901) (lf 15906676901)) (lf 3359035))) (node (node (node (lf 4764803079) (lf 95668450738192) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 7527136360068471586846) (lf 1433647) (lf 1433647)) (node (lf 16309199059) (lf 1130504671606538262) (lf 16309199059) (lf 16309199059)) (node (lf 16040943791) (lf 828744799372115990) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671480971) (lf 1008913531129298998) (lf 10671480971) (lf 10671480971)) (node (lf 31339772698647) (lf 8264961095818015064110) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288981) (lf 13288824902) (lf 6510288981) (lf 6510288981)) (node (lf 7986913337) (lf 16375513136) (lf 7986913337) (lf 7986913337))) (node (node (lf 5972877333) (lf 864777994168942608) (lf 5972877333) (lf 5972877333)) (node (lf 1548349) (lf 8265060179407863906358) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 127552476479496) (lf 1843423) (lf 1843423)) (lf 3408153)) (node (node (lf 12148056197) (lf 6641611578635998052380) (lf 12148056197) (lf 12148056197)) (node (lf 15503909063) (lf 131955623329876) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 91268994875406) (lf 15638257831) (lf 15638257831)) (lf 3227975))) (node (node (node (lf 13356032135) (lf 918820090991370268) (lf 13356032135) (lf 13356032135)) (node (lf 1071952929991475342) (lf 9298239963929923944478) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705007239381) (lf 11007123492) (lf 134705007239381) (lf 134705007239381)) (node (lf 16175186152) (lf 135249997512726) (lf 16175186152) (lf 16175186152))) (node (node (lf 10134659219) (lf 918844280247222339) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 112161863598126) (lf 100617327796375) (lf 100617327796375)) (node (lf 761939) (lf 16846274670) (lf 761939) (lf 761939)) (node (lf 1024123) (lf 134152767569976) (lf 1024123) (lf 1024123))) (node (node (lf 1302683) (lf 11677319184) (lf 1302683) (lf 1302683)) (node (lf 16980091061) (lf 7896107289032050409536) (lf 16980091061) (lf 16980091061)) (node (lf 876579) (lf 8781316788803793485836) (lf 876579) (lf 876579)) (lf 3178789)) (node (node (lf 127005875364007) (lf 98966515908636) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532535098123534344) (lf 9127813128) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16175145161) (lf 675621312529612820) (lf 16175145161) (lf 16175145161)) (lf 3539285)))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 112160655638556) (lf 3154485291) (lf 3154485291)) (node (lf 51132458639373) (lf 1071941932861472780) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104127639725) (lf 972858889278619668) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 24740152582155) (lf 783720904101576748) (lf 24740152582155) (lf 24740152582155)) (node (lf 12148170899) (lf 7896071249239915102252) (lf 12148170899) (lf 12148170899)) (node (lf 103367511405016791359471638) (lf 1130538757541249062) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 139104664576213) (lf 135250937036836) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136283269) (lf 1080981565829988419) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639157) (lf 9298023803242437673012) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956932425629850) (lf 6789068426640514777096) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389402689) (lf 9003056051943247773766) (lf 8389402689) (lf 8389402689))) (node (node (lf 10671546511) (lf 1008916274136809488) (lf 10671546511) (lf 10671546511)) (node (lf 4362543153) (lf 8265096218100487585864) (lf 4362543153) (lf 4362543153)) (node (lf 7047258181) (lf 101164465455116) (lf 7047258181) (lf 7047258181)) (lf 3211569))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238059478307602444) (lf 7084333437505344225310) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040845511) (lf 828747553519894548) (lf 16040845511) (lf 16040845511)) (node (lf 9298226494919463764140) (lf 6125057705276382412822) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828891447050372) (lf 1080959579020197934) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573477) (lf 9298167914032467279916) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061571222) (lf 1130537659237564472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798700558169410289718) (lf 972878680487821360) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118208171532435) (lf 16913031292) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548443) (lf 8855446060660679245876) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 9127198728) (lf 14832804045) (lf 14832804045)) (node (lf 3293449) (lf 9076897090125446414440) (lf 3293449) (lf 3293449))) (node (node (lf 1351843) (lf 6641539521041959993372) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 117661435084876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 135249326424076) (lf 7449944167) (lf 7449944167)) (lf 3375425))) (node (node (node (lf 2617434119) (lf 123156241842192) (lf 2617434119) (lf 2617434119)) (node (lf 61026184060943) (lf 8265060166213724373022) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309182611) (lf 16845553686) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946225) (lf 8707691947592964833302) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11745222791) (lf 900825483422752832) (lf 11745222791) (lf 11745222791)) (node (lf 65424633159703) (lf 7379562416274619760686) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288969) (lf 1130531063107223622) (lf 6510288969) (lf 6510288969)) (node (lf 7986815065) (lf 1108004263508508720) (lf 7986815065) (lf 7986815065))) (node (node (lf 3825377289) (lf 783720896249823248) (lf 3825377289) (lf 3825377289)) (node (lf 4094074925) (lf 9298113876334496874550) (lf 4094074925) (lf 4094074925)) (node (lf 1826975) (lf 135249057988616) (lf 1826975) (lf 1826975)) (lf 3375389)) (node (node (lf 56628540203047) (lf 8264925057125391384604) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964805) (lf 138552827412566) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 972855590743572494) (lf 16577781959) (lf 16577781959)) (lf 3424585))) (node (node (node (lf 4899020807) (lf 1134996726765027356) (lf 4899020807) (lf 4899020807)) (node (lf 35737416622125) (lf 7895990184446622285868) (lf 35737416622125) (lf 35737416622125)) (node (lf 990910679573217428) (lf 1107975678689460260) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7986896947) (lf 9076897045045469675542) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161207443) (lf 1135017065582231619) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 116559910174766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680011) (lf 1071975468972752984) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 972886377069330500) (lf 2056435) (lf 2056435))) (node (node (lf 10478020865789331144716) (lf 954862082686615568) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9298023808193998979228) (lf 7822338327135587500096) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1990885) (lf 8707538819708075819020) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 11208532105) (lf 100066027552796) (lf 11208532105) (lf 11208532105)) (node (lf 128107668906121) (lf 1130534357481406472) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 9076473705580984451092) (lf 16040960235) (lf 16040960235)) (lf 3473751)))) (node (node (node (node (lf 1597579) (lf 3162479) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 116558702215196) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601153036) (lf 78073580355598) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057823917) (lf 7969885233938512265236) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 42333143965709) (lf 900827139401121836) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308920467) (lf 8265042159511796252716) (lf 16308920467) (lf 16308920467)) (node (lf 119311441748119) (lf 2056240) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664461493) (lf 11140464678) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 954862087049461892) (lf 1135030264486920288) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516157) (lf 109963242962996) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 6124994647185017716744) (lf 8389402717) (lf 8389402717)) (node (lf 7584096321) (lf 134154915053656) (lf 7584096321) (lf 7584096321))) (node (node (lf 8191210140077751713934) (lf 1080976068271767568) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115624304824) (lf 8265105225299742343240) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693605) (lf 9002839847275296391180) (lf 7315693605) (lf 7315693605)) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884133) (lf 9297969747952281223198) (lf 130304812884133) (lf 130304812884133)) (node (lf 122059348295822) (lf 1130522263658627092) (lf 122059348295822) (lf 122059348295822)) (node (lf 13503521126143666995246) (lf 7305658333195195957270) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1171471) (lf 954862087988478004) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 138550008840236) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 1269828) (lf 1777753) (lf 1777753)) (node (lf 135805928259766) (lf 1107986671322202160) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118209782210711) (lf 864776894657298448) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564827) (lf 131953475846196) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 7969822176946659196936) (lf 14832738461) (lf 14832738461)) (lf 3244303)) (node (node (lf 1351717) (lf 86871887822876) (lf 1351717) (lf 1351717)) (node (lf 47833655336967) (lf 131955086458956) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449927751) (lf 9076842996352382992396) (lf 7449927751) (lf 7449927751)) (lf 3522881))) (node (node (node (lf 10134560903) (lf 138546787147792) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122169870) (lf 9298113863140357341214) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933972254741) (lf 1130537656955863062) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129722695729) (lf 972859988790247446) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 26939175854093) (lf 1008913531800387648) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107957911) (lf 8855301942174068244526) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441764553) (lf 1130538759688732742) (lf 119311441764553) (lf 119311441764553)) (node (lf 958553) (lf 972878680487919672) (lf 958553) (lf 958553))) (node (node (lf 1261038683465875464) (lf 918828887084204048) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8389107757) (lf 117659958689846) (lf 8389107757) (lf 8389107757)) (node (lf 15101321433) (lf 7969633027961332547596) (lf 15101321433) (lf 15101321433)) (lf 3490077)) (node (node (lf 10847144912192639614982) (lf 6715425576528734748700) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964745) (lf 698134917183275016) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 108861181181966) (lf 1908841) (lf 1908841)) (lf 3440973))) (node (node (node (lf 13490004103) (lf 10469531676) (lf 13490004103) (lf 13490004103)) (node (lf 62126769446959) (lf 7527082324569524437036) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098999269854716052) (lf 91269867536422) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16577880275) (lf 11006246948) (lf 16577880275) (lf 16577880275))) (node (node (lf 3556941843) (lf 963882476215304259) (lf 3556941843) (lf 3556941843)) (node (lf 9076653868811560468630) (lf 131953073193006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 1130538761970434152) (lf 1810635) (lf 1810635)) (node (lf 114852565098911132447113276) (lf 15972810820) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663780156267462668) (lf 900819985864507408) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592287) (lf 112163071557696) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 7969732107153134878732) (lf 1990887) (lf 1990887)) (lf 3227943)) (node (node (lf 15637733513) (lf 7896071240443822080028) (lf 15637733513) (lf 15637733513)) (node (lf 1044953874296258696) (lf 1130484879725854732) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943787) (lf 7969741118750436147220) (lf 16040943787) (lf 16040943787)) (lf 3473755))))) (node (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 101166211170440) (lf 8855337961075482624028) (lf 101166211170440) (lf 101166211170440)) (node (lf 13758980235) (lf 137998104920076) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 1098959680723877908) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476770955) (lf 819744752982736926) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446929) (lf 9297969755648862617644) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426781003847) (lf 16845684774) (lf 65426781003847) (lf 65426781003847)) (node (lf 7852679221) (lf 11006410788) (lf 7852679221) (lf 7852679221))) (node (node (lf 83418980840616371454885892) (lf 13691805772) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543159) (lf 7822239241346715402292) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 76974940848136) (lf 2056415) (lf 2056415)) (node (lf 1139548160517701820) (lf 127556637229126) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14832345229) (lf 918839882200645648) (lf 14832345229) (lf 14832345229)) (node (lf 12953575599) (lf 116561118134336) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 76970377740300) (lf 1925283) (lf 1925283)) (lf 3391789))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 59926672416805) (lf 138548935098396) (lf 59926672416805) (lf 59926672416805)) (node (lf 129756131049612) (lf 972862741193359374) (lf 129756131049612) (lf 129756131049612)) (node (lf 139104127590573) (lf 135249863294996) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835723) (lf 1080971124496269356) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987297813) (lf 9298077842039919706156) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 1130512370469748792) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513849524) (lf 118758396592166) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 2080563207) (lf 1135039058432458864) (lf 2080563207) (lf 2080563207)) (node (lf 516139) (lf 9298077846437966217268) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 7969669054559328321544) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 135255500439656) (lf 3293443) (lf 3293443))) (node (node (lf 12886196380) (lf 14362001424) (lf 12886196380) (lf 12886196380)) (node (lf 1630403) (lf 131954818023496) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 8560181039900245147660) (lf 16443580645) (lf 16443580645)) (lf 3359031))) (node (node (node (lf 1006706695) (lf 89620801110032) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763674252) (lf 8855256897381701435422) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728595) (lf 1130494776001740822) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 10066722838) (lf 16175194343) (lf 16175194343))) (node (node (lf 9961448981879765196810) (lf 878307492667850806) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 9002857885867424759956) (lf 9297969756748374245422) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401673) (lf 138004682096708) (lf 5973401673) (lf 5973401673)) (node (lf 974965) (lf 15570108464) (lf 974965) (lf 974965))) (node (node (lf 963870386419851398) (lf 774706000279355408) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1400987) (lf 8855337975369133785142) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 108860778528776) (lf 6510338079) (lf 6510338079)) (lf 3490065)) (node (node (lf 12148121765) (lf 8264916049926136627228) (lf 12148121765) (lf 12148121765)) (node (lf 15503794375) (lf 9298167936022699835476) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 82472901722126) (lf 16040927463) (lf 16040927463)) (lf 3342661))) (node (node (node (lf 13355835527) (lf 878296495806578716) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 117658348077086) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400518164) (lf 90170355908644) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507124990184) (lf 127553416003606) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1225005488064806924) (lf 12886237248) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 101717107859607) (lf 109962840309806) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687688) (lf 15838961772) (lf 123159866687688) (lf 123159866687688)) (node (lf 860217) (lf 127555697705016) (lf 860217) (lf 860217))) (node (node (lf 237595) (lf 864786790262095888) (lf 237595) (lf 237595)) (node (lf 16980123837) (lf 131953610063926) (lf 16980123837) (lf 16980123837)) (node (lf 827427) (lf 7969660049559096819724) (lf 827427) (lf 827427)) (lf 3473695)) (node (node (lf 12282290311) (lf 7896017197248293535772) (lf 12282290311) (lf 12282290311)) (node (lf 57730333745161) (lf 1130512367248523272) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257865) (lf 6124994653782087483412) (lf 15638257865) (lf 15638257865)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 1597573) (lf 1597573)) (node (lf 127555698213000) (lf 8265060165114212745244) (lf 127555698213000) (lf 127555698213000)) (node (lf 1679437) (lf 16845471756) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 8707691946493453205524) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624500363) (lf 10940039198) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 8264961094718503436332) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 1130531060959739942) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852433461) (lf 129753378816036) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339626117) (lf 14228414548) (lf 99516339626117) (lf 99516339626117)) (node (lf 466997) (lf 7527136372163099492404) (lf 466997) (lf 466997)) (node (lf 1728667) (lf 7969633025762309292040) (lf 1728667) (lf 1728667)) (node (lf 1024065) (lf 135253218738246) (lf 1024065) (lf 1024065))) (node (node (lf 10551960965571011592206) (lf 1135012667535654928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819226783) (lf 131954281152576) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 1098955282677366796) (lf 1876069) (lf 1876069)) (lf 3457327))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307651620) (lf 8855211861385427648542) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040681671) (lf 698140415546802196) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007368016167084) (lf 9076843000750429503508) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112711552966797) (lf 11543273516) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973740197) (lf 116559775957036) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 1130531062167699512) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 101159633616944) (lf 7986798679) (lf 7986798679))) (node (node (lf 30238650327059) (lf 16107724912) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564861) (lf 116560312827956) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 7305658325498614562824) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 9003056061838852423768) (lf 3547567) (lf 3547567))) (node (node (lf 15033958556) (lf 16107044880) (lf 15033958556) (lf 15033958556)) (node (lf 42336097181701) (lf 8855392030659290234956) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443547813) (lf 129751768203276) (lf 16443547813) (lf 16443547813)) (lf 3391803))) (node (node (node (lf 1543626759) (lf 107214061027344) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060971) (lf 105563719991326) (lf 61026184060971) (lf 61026184060971)) (node (lf 14295916691) (lf 137998776172566) (lf 14295916691) (lf 14295916691)) (node (lf 16040911023) (lf 7305739397988488773654) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 1135007172595253302) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508519) (lf 8855256906177794457646) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288981) (lf 16845946950) (lf 6510288981) (lf 6510288981)) (node (lf 974953) (lf 16509747248) (lf 974953) (lf 974953))) (node (node (lf 3825393673) (lf 918821190502694928) (lf 3825393673) (lf 3825393673)) (node (lf 4362575925) (lf 112162400469046) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 129751499767816) (lf 15101321375) (lf 15101321375)) (lf 3424537)) (node (node (lf 8412526040113556504708) (lf 7084333436405832597532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430036103) (lf 138552693194836) (lf 14430036103) (lf 14430036103)) (node (lf 16577847527) (lf 828740400520232974) (lf 16577847527) (lf 16577847527)) (lf 3293511))) (node (node (node (lf 7305658333200028598407) (lf 954852741669879836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664260750) (lf 131951999451166) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510599237781) (lf 16845668388) (lf 121510599237781) (lf 121510599237781)) (node (lf 16175169768) (lf 9076770944255903072278) (lf 16175169768) (lf 16175169768))) (node (node (lf 12013707411) (lf 918844288233209928) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 8265096203806836424750) (lf 135801968418967) (lf 135801968418967)) (node (lf 778323) (lf 16846323828) (lf 778323) (lf 778323)) (node (lf 1007731) (lf 135252279214136) (lf 1007731) (lf 1007731))) (node (node (lf 1269907) (lf 819754091852234768) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 8855337980866691924032) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 9002677717688710758412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195173)) (node (node (lf 127005338427527) (lf 7527091322972686172188) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107668906183) (lf 16845438984) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110461640) (lf 82473304375316) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 8265096193911231774748) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 698140415144149006) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 1098959680724041748) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42332338626571) (lf 810742501865848876) (lf 42332338626571) (lf 42332338626571)) (node (lf 16308936883) (lf 8855301941074556616748) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215052822) (lf 138001057775664) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664576181) (lf 8707836070477622345764) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 810733704834072708) (lf 1135024762163740739) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953526455) (lf 105565196386356) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 81372987424776) (lf 1810525) (lf 1810525)) (node (lf 925793) (lf 127557845188696) (lf 925793) (lf 925793))) (node (node (lf 12819095703) (lf 1080973869248479248) (lf 12819095703) (lf 12819095703)) (node (lf 11806208975238779568176) (lf 8855392028460266979400) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258149) (lf 8560117989505461846028) (lf 7047258149) (lf 7047258149)) (lf 3244337))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 95668115193886) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966907023) (lf 137998641954836) (lf 14966907023) (lf 14966907023)) (node (lf 9298240007367613317292) (lf 90170020102166) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918828892453707914) (lf 11678277678) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702322573461) (lf 123156845821996) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076770979996205891734) (lf 1130538758749208632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805995245751) (lf 1044936275599491120) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782145171) (lf 711654505045000208) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056381) (lf 9298167918430513791028) (lf 2056381) (lf 2056381)) (node (lf 16980353237) (lf 972852292208689160) (lf 16980353237) (lf 16980353237)) (lf 3326217)) (node (node (lf 1368227) (lf 6715326497336932417564) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 8855446073854818779212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 8560262104693537964044) (lf 7047274567) (lf 7047274567)) (lf 3408193))) (node (node (node (lf 4764917767) (lf 131952334995472) (lf 4764917767) (lf 4764917767)) (node (lf 25841409253391) (lf 8855355976573503766558) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929188018558074372242) (lf 1044920335768289302) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211049) (lf 9002839852772854530070) (lf 7584211049) (lf 7584211049))) (node (node (lf 11745353871) (lf 954868679756505152) (lf 11745353871) (lf 11745353871)) (node (lf 93694038668630720082395158) (lf 7527136368864564609070) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794713) (lf 1071965573368102982) (lf 794713) (lf 794713)) (node (lf 7986815033) (lf 1108013059601662000) (lf 7986815033) (lf 7986815033))) (node (node (lf 5972860937) (lf 810742494416699408) (lf 5972860937) (lf 5972860937)) (node (lf 4094074909) (lf 116560447045686) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 8560262102494514708488) (lf 1843297) (lf 1843297)) (lf 3391773)) (node (node (lf 10846928735012479320070) (lf 8855220867485170778140) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259987013) (lf 131956428636256) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 1107963581577953294) (lf 16577781927) (lf 16577781927)) (lf 3457353))) (node (node (node (lf 4899020805) (lf 1134992876326379548) (lf 4899020805) (lf 4899020805)) (node (lf 26941189365777) (lf 8855220876281263800364) (lf 26941189365777) (lf 26941189365777)) (node (lf 9003002018649834406036) (lf 91269867372582) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 91270471270436) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 13422362691) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 117659421818926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 1130537661385048152) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 14496235588) (lf 2056427) (lf 2056427))) (node (node (lf 10478164980977407000588) (lf 1135006070465789968) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 7896125303430559924288) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 9076473701182937939980) (lf 1876163) (lf 1876163)) (lf 3326245)) (node (node (lf 15637733541) (lf 7379562406379015110684) (lf 15637733541) (lf 15637733541)) (node (lf 127557845983430) (lf 1130537656016338952) (lf 127557845983430) (lf 127557845983430)) (node (lf 15906726091) (lf 90169885884436) (lf 15906726091) (lf 15906726091)) (lf 3539287)))) (node (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (node (lf 15772016811) (lf 117658213859356) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939107644646129676) (lf 1130504671069667342) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091597) (lf 118757188632596) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 42334217707533) (lf 918828892922937388) (lf 42334217707533) (lf 42334217707533)) (node (lf 8929043885775664726162) (lf 109962706092076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122610110881991) (lf 138004547862576) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664330421) (lf 1107976775717486630) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087519248516) (lf 15033172003) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 499763) (lf 7822338320538517733428) (lf 499763) (lf 499763)) (node (lf 6510321693) (lf 675614714117668872) (lf 6510321693) (lf 6510321693)) (node (lf 1729450434148171840) (lf 135254426697816) (lf 1729450434148171840) (lf 1729450434148171840))) (node (node (lf 12953313437) (lf 1135019264605519888) (lf 12953313437) (lf 12953313437)) (node (lf 565315) (lf 9298122893429356281928) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 9076626823570268815372) (lf 7852564549) (lf 7852564549)) (lf 3424565))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 98966650126366) (lf 130303739076749) (lf 130303739076749)) (node (lf 130855441318030) (lf 1044920335634071572) (lf 130855441318030) (lf 130855441318030)) (node (lf 1648379043718709294) (lf 8560036930209727168534) (lf 1648379043718709294) (lf 1648379043718709294))) (node (node (lf 17043571204103) (lf 1080962877555081268) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702591025301) (lf 7084360467899201519662) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603593) (lf 2056260) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805928128694) (lf 557104) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 819742003734659206) (lf 954848888546885648) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056383) (lf 138550545711156) (lf 2056383) (lf 2056383)) (node (lf 16980353181) (lf 8707691939896383438856) (lf 16980353181) (lf 16980353181)) (lf 3326223)) (node (node (lf 55528894341157) (lf 6715389547731715719196) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736542807803314182) (lf 138552156323916) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 81373390077966) (lf 7449927719) (lf 7449927719)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 1335312) (lf 11208302727) (lf 11208302727)) (node (lf 96218744414351) (lf 116558836432926) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 1130538756467507222) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194609) (lf 1107967979624628246) (lf 7584194609) (lf 7584194609))) (node (node (lf 26939175854089) (lf 1080969474624847936) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802102669491) (lf 9298023799943902789678) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709622509769) (lf 14496784472) (lf 123709622509769) (lf 123709622509769)) (node (lf 958521) (lf 108863999754296) (lf 958521) (lf 958521))) (node (node (lf 1261056275651919880) (lf 1008900880973791248) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8389107741) (lf 8855446061760190873654) (lf 8389107741) (lf 8389107741)) (node (lf 15101305049) (lf 666609713886167052) (lf 15101305049) (lf 15101305049)) (lf 3522845)) (node (node (lf 88859811120685952352403462) (lf 7084360458003596869660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 1130494775062216712) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161865) (lf 118756785979406) (lf 7584161865) (lf 7584161865)) (lf 3457357))) (node (node (node (lf 13490004101) (lf 13087506460) (lf 13490004101) (lf 13490004101)) (node (lf 62125695688721) (lf 7822230229749414133804) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761367) (lf 137999849914406) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 972867685371478052) (lf 16577880243) (lf 16577880243))) (node (node (lf 3557007381) (lf 1080976073842098252) (lf 3557007381) (lf 3557007381)) (node (lf 1515577) (lf 138550143057966) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 1130537662861443182) (lf 2056413) (lf 2056413)) (node (lf 139104664527037) (lf 16375513156) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537312397) (lf 918834384642424848) (lf 10537312397) (lf 10537312397)) (node (lf 4228309039) (lf 7896161332227578953792) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 8707601870102859120652) (lf 1892547) (lf 1892547)) (lf 3260711)) (node (node (lf 12416491657) (lf 8855301932278463594524) (lf 12416491657) (lf 12416491657)) (node (lf 127557845983368) (lf 738675560435449868) (lf 127557845983368) (lf 127557845983368)) (node (lf 9224444023324234301610) (lf 9076545763175022510100) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p31679 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cd43d98801104a1e0474a85a50bde194c3318e911cfa16ec31d86d30ada3a0c83ac1fb1ced41a67468e8920ea3a0c0fd90691ced41ee2e28fdaa0eb0134835807b0e6e1ecc3e8907b0dd23a2c8419074a11741243165083a08e053c0aa8e371bee12a47d2504785e241fa0f8ce8d03e2420c745908b1cee012c836873510021e0482382cb009606cc2e5908f1d2a170c846c1db211a3a441298e7ca11f1af433b86dd1d251b0e1cf86c2a08f012c0d9873510021e040ee81d70b7e423474846c3805a0ed4823845d0d863a4c15f8df6a11b10e46e482511cf9422e84090832113056c74550878e8e1d8a842c21f06953f867f087c28d8700b41da904708b23a4c2d386c2a107172c1d383ef07a2129c2528e371d2a0124836873510021e048418e770366170c16a81dca107172c1d383ef07a2129474a86d3210307ec74141f19d1e3a240f88e8ca0ff053c71b507d836617140ee507b9fe239da83ac6d31d2907c683581f11d2a17047ed479988b20ed474341f1a0d239dc026906b00f61cd4400879920ea38dc0f882e9029e3a0a83cd06b1fb541de41b88050ab507c62e681b703e207ec1268e7d051a3a0a83ac5cd036e07ec1788e8303e2093473e828d8cbe0e541465069809a41ac834807aa0e706546e4507184a2076a837c8310e6241b603d906b805a3a1a834c73720cf1ecc3e88ff0a0cb056c741506382fe00f405d50618db63a4a82fc2eb09521afa82ec5cf20b71b6c82ccf9b1d25415e7b887caa0ab3a4c22f8df6a0a7001c0098471057e0472828c8010f01413e3678e94a09b160c328449d8946127428a456d8ada15a4825c25303b541262c186a2a08f0e7c2cf845b076912e63d987d1077d12de25b85030971411627483c509c5410e024802d076601ec207814901be03846fb8dc9207e35ea820c03d207f05fc7fd503d8056009c6bd503b8b82123c1e0503990021cd217dc5d500c20f4217cc2f906720bea81bc037200140d635182970c6d40ce3be903190561cf2817c4a707a140b60058007027d40ae0038140828f15441e284b08287051c00981428d57100c21e46a781da045a31bc6ab0aea1a9a319c6370ae618ca814c83b0f13209c3c450278d161a3c5c25025888610ec04680d8a0471f247f85021842a097280fc2f105d6082280ec5f50ca1406e04280b0a033027c6d75017871a0e3c0f8501587160bca809c58b004540460768140a01f15c42b98650a01b027c507481b8f66206a805c5b70b723a92804c0ed0239401e33790058bea18d2801c08501b1400604280b48d8719dc35446bf8d7e15f43614fff836e175c0f84f81870e3e023d4c82f0f513ff6121824b043202ca7fdc08501653fe60b8816b01653b5622686829d6f3b5475b4ff7837208640114fdb809a3f6a7fac2cf03b93fce00a858c9fe317141dfc3a1077d3fbe1d0805907813fb6149834a9fd706dc2e9858c9fd320343984fe78a9a10f27f2c05b1f913f8e7f189770d1225d27f1c68b0d1e268a3b7c07b0ede3f8641987328f2f20ac3cb4fdf8bc2076c40688149fbb20c43c94fdb87420efc03d87c91fb320c43984fd7842e09a241cc8390fcf20bc3f341c583623db40e24fd5873e0eca7e9c02f006a358a7e8c76d1f9f20c43e441c1836207027e6c05d01013f2e37a86790a293f2610b808b01b13f1e34f8704817703b408c40b7816e002405d4fc58a6a10927e1c169070204a40c84fc18d361a542c64fbf8a9205a4095818f1f7b124c7ddc72b0ec93b5e3858bd68e272e2c5eb871317b11c1e29d8706823f1bcc38287070cee16ac2c6411b8236002c08f4ed1900e1d3e417874e9d6f3b4475b86d91dad3b567dd8eb50dae3b527ddc6eb0daa3af27dcc59703813ede25283d09f6b0bc47cd4fb38116097c06c4fb1835a14cc0d34faf85360d2a7d6c29305e93eae0ca80d9003205027d4c36d06e2073a7d3c3ef0cd93e9607681449f47112c28a4c2b8a6a145240ec831103930a66158c290a293e867ce88168f8b20043e24f9f832a04fc00c80d89f3b20cc3b74f9b8cee1b027ccc0ef06951dde076804105820472394c7290eed02460b880909f2f17442ec826a9f2b14bc7c9c40308493e160e480228ec33e143b04f91836e07c27c7c36107393e36079813e9f1703b409f4f89880611027c3c0d704dd3e1642088029f07044408580229f03085c1374f7f8a6a11d27bec1b70bb207c27bdc36307391d2641087489ef319dc35147a58a5e1092397c72f0f493dde2988f7586da3dce37987069ee320cc3e147ef90821fba7b7c74710091e1e41b87868fe717b41ff472b8e561fca7b6c7c510021dd27b5c3631ea93da63cf882f0eb12b5613f8ad49ecf0a1c13e89689ecb1e7c41788389ec7085c1354f618b9217ba7afc2170c52072c1214f5d8ae21af27adcf3d10793d662e786bc9eaf06e40dd834a9eab085c1234f4786f23d1a3abc7b70e8f20dc3ab472d8e5a1d1a7a9c1c706d209027a8c2ab0f6e1e7641b879c9e9f0ea41d585149e9b13042248464855f0abc7a5c21706d20d2a7a4c1670a5605e27a3c29105b13d163b6880d90621de23dec72f0f791c8e391880d0add1e3e413878e8f1b21043c64f4381da008a41ac83710693d0642087608ed3202c3b44f3f86d2090a79ec72d0eb93cee0b3809b02f6039c79cc757106e1d0a79bc4090875) (ReplayFast.packedGroup 6 0x7f469681df87b23a1a037c1df00de019c6e480611a5a01ac71b806d1cee01142b68e7d0366037c128906d0e6a20043c083b303ae170c1658e950763129435f406f83be3a341d882051d1a077c74488231cee1714696806f1cfa018c6e4804501be18ec1d9c1b320e101be73e88231cee011471b8e891a5a41cc81d8e950b920544745906b029237dc03785c507620e84003801301c235ec855817f02323a1c3cc909b0f820ecc418907d0f9204b41e050739a5a38dc83588231d1239dc022807b0b8a0e8439b87350f6620043e88781078204b483e50239f6206b44b9c54d0ac125a633b86ba904707ec1d8ce8910463a0c02e8e37211e017c73b805b1b92017471b8e8307420114003801300220fd40a58df712d2408c73e883101ba1f046bd817f1d0e046405984590b36103c1d8496980be39dc741805d1c6e0b3402d8dc91cfa25f4128830f12d225cc149901490473a0c7448d2d21123a0c0228007212a01a40318e771b9241ac1d081551bee208c06d90231af620c483187c10f31208e2e281b320d60e8403d88230e661cd474a8833100212a43e187810f3241f405d84e3059606840a150558b4a17d433186308f33166c3cc41f1859a41f20efce8d03e234b40ef820507e63a0c82a902f1d1642bc04050559c6e3a0c1f98fdc8db300e404041df8db207c46968e8d040a3a2474190b11c6e0e840fe8e771cfa06cc02c85c503be02041fa90a920aa0f043e788010f0241f40ed82cb04a241cc7c5505588fe39dc02c80ed20aa0512854ce8321523a2a0efc5c500b206cc004800b006e35ec06e8dc9032a036409f8ff1049a0b2c0ef87cea163015c1d081fd1cee1714166907d0f061ecc3e883c109063a2c1fa8fdda166020236cc1f11a5a3a347ee86d9040a3a0a36cc5cb074e0fcc1e890b1095e3a5481786d91d1542c61028e371d06423c1f98fb7216142ce01c814b1bed42c671b8e831d2a0b440fe82f912f911f623884e888f311e427d847ca15f00e4854c1591bed423e0a98e8aa0a30d8c1204fdd83e234b474682051d123a0c0fe8e771fba0fd474585c500b20e8418484cb20fa42841e04fdd9d0602041848311061e00e47ee897c8f9b031481887cc83bf41440ef50818a1614142584fdd92e62614149836105851b0e3e1883300b21b0a2b2cfdd0ef10ae601b808083e33a340f890810572428c7418565215238dc8178e8b02ae37dc01e90af211e3a4a857c59f1d0d42a615c8e7d01be42a46e442b99d120ae473e50ad9cee12e483e459b88e2166c74350ab8b1e42aa15cc0e11af6037c6e482b91d16056c0ab81511d0637dc71b803d02fe0654353909d8632069a15cc0e11af6037c6e485650b1e0ae474181fb1cee427474a90ab9d0e167c7498677214a37dc0a48e37032a12a41758142a14b0afc23886a88573053c0aa8e371bee065401e817f01da02ec0a084db03510ac615c82b106953fd60d98ff4a147053c0ad8e37205e3a2a84bc67f0d7915960398565210342946bd4565a146159473e506782fe069a2b2d0671d12159474a90811cee170c0d990a91c6e0654801824d03b61dec41987c3205e3a2c84b8e86a05f172c1d3902ea153172c1d38c6f18da05440a48e8b1bee0fbc81f83d1080610dc24c8515214f157c23784e8a103419c74485cb074e42040fd8e8302b63a2c817c3ef205d42960708e7ca147372406f8e7ca10338dc0a79080a13f188c3355067a0ce427c73b503b87420b5481d907d214341443e7509f8aca3a5484e8e7ca0ab0b2c82a907ca13b06cc2e0804d01be372484e87cf10021e0483e81db05960b541268f9f1c6d419e2b28e95009a39f40708d7b213a1f2c41987c320d60e848339080a13b17041df45659cfa037c6e485651d123edc745906502a238dc25782eb032a050a821c5510a2915962b28e771cfa41ac2e283a1009606cc06f80e1208637246bd8e83213a41f40ed82cd049a38dc0ca9002a13b1dec41987c320cf053c0aa8e371bee03b401e817f0f32046282ad0670f05410e0708d7b01be37242e2804b036617248358e8721360ecc0ed824d1fe21f24418873120850ece0708d7b07421dec3c188330f661f0c3e883b3076a0f04207847f207e3e6c82a50438742012c7cf8e371fe205243e58df7106600f43e19042a1370e8402582cb05d641f471b877b0ef220cc41887c30e62410c0a4803d1bed42662ae84e6a12f00b41cf80e11af60ecc1da840f08ba40fc6fb4fb7874e17241f78fb6a12b41fc741508d8b7a0efa81fc03d01be40fc6e4507982fe00f4059456583f63a0c2e4856520df19dc823c6df1d25159682386bc83e33a342b281f0897312e43c1482380960b3c0ee863ba0de1de22cdc59f1d25159e33d834a8acb158c83c85670aca39dc025906d0e6a20043c0908c8acb42042b285630b1e166c83c90890b960e9c1f783d10bde129c32986631c6e3a44024906d0e6a208c31d50938ac63f6a83cce890ac641e22cdce8f0b363a1a848c07b02b605440ab8025207a3a0c71b8df7211f05fc15f86a6a0d31b1c74948239002208a361c7cb1fe115b60a88e8a83e33a340f890690ada3a2c36186d11d293fd62e18ff48d8715b4745908f1cee012c836873310661f0c0ad8e830d863a1a847d0810ada4222841c39f005a0ed22b6c5cb074e0fbc1e884a7094a38dc024906d0e6e)) (q (ReplayFast.packedGroup 6 0xc3bcd04f05f70fc41d384a505f519ce0018e8918da000c6378e7d000619cc82747378bea18b2339c97d0e6e3a0c33980031d1216dc03781f909520bac73b88230ef11cde33980031d1216dc18490ad00061bac39b8e8a8f07062c0d646739cfa3a240018c6d1c6e000c0f88e7710663a2400185b7074219cc3d9878320fa04b440d41f183e23a0c0fc806e8ebb1d74196880b0f6131be3728e8a98db0f5c74349938f661e0a39bc6d71d2a175c254873685b70b6c1a5497d800620ce2ca8e869057100c21448238366094c32c8fde90370f043e78801103219842f0480f8bea3cda25cc5b709711f962aa87c9880610ea3bcc7791d211f0e41b87e48eaf1d5c1cb47398e723a2a3cccfcb0a2a03d422b4793836609640ed43b5873e0ed20eec1b303b901be0378e7c8ef34174001473d81b601ea39bc2f100061b8c82c46738fa2000c31dc5b7077d01be696806f0c7611fc39b8e890006054471b84af0ce51ce637280028e6f000c1f383a10b6e01341e087c91062056c0a881570e623a0c71b8df701da1b8474982bf212203846bd803d02fe045a339c6d51d29197606780228c77000c696806f0bba18ec105873d02a238dc03482e71f4918ee696906500dd16460d9904a8adb16e41d944a38b2a16d432c85e080df01bc74544a1a0ee1f920f8c6e7000501be00185dd0422082c69681f11c6e01a4173806f074e17642538f7d07a2050c12680d707a6062c6e48e87008e037c01680c900f63f6439c406f8006177410881f11c6e082c6968e8907f601ba146c23b069501be026800307be16dc1d082e700d206dc146847f07821f244188731094237dc07684a3009a31bc63690a7093a3d3c0378025207a022401144a1809a000c1ef82e700d231bc636802900f6037c0708dc91af606547cf8f8d1f66098c1a581850736069a146c143032a372406f899312fa1acc82f8e9483e3000c2ee8211041607c414684a5209d07c669681491bee012409080030bba082c1fd81f0851b000c82780030bae0ba482d41f19d12429c0f8828d20d6000c74485b707420f7c23f83c10f9220c439887cb10661f0c0db8c6f18da1e6403d84e901be03842a58dc91af63d3c25d8065010a00f42298022851b07c48538c6f18da128424d851520d601be00185b707420f7c0f8847f07821f2441887310f9e200440c807b01c235ec81f842100dd07c600184e508e241820efc81b0e6d01be74785910cba1782001c1f100060a3469640039d1a077c03780031c6e01ac81787788007000c31d82d51d2a15b400182cb0762077a001c1df00de3a3474383e31d16000c71b85f180d640ba001c06f1d1a39f42f88e8707c63a2c1cf85a51d1e169c749858f0c76012c0d981df07a631bc636879300ce372412881d70ef620cc40781491bee429c0018e950b8619cc2b785f31d220f3c2728435085e11ae235851480073a342f88e8700de0f8c74585a51d1e197c001479380de3a342f88e8707c63a2c1cf85a51d1e169c749858f0c76012c0d981df0b960e9c1e98c6f18da0f447db855109323a542e1867303ba1dec4198149101e37dc2b790a70be614542178e908be301bc2f887799d160f8c743473d82ae37da21bc4370a2917c62f88e9503be07c439e806b1c6e05246fb905320d11cf631d81b3009617c474a85c303ba1e0c3d9882500de0f4c74681df0b9617bc32983a718de31b41e8902f0aa2126471b81491bee429c28a8431085e372474882510c8117c603783d31d1a077c2e585ef0ca6166c71b856d000718ec02581b303be3a347db800300ce17c40eb459b874e01ac25783d080071df4415873d0ef220c43c9877b10661f0c31d804b1d1a077c03783d31f6e41ac2528011000e01ac0338e371b92037c12880c50516000c0418223029235ec2728df702fe11642cd80b91d0e103c1db463b83e241d474641f183e218ec6fb803903be01bc1e981f10c7b0184040463b8c763a2c0ac8e828c773a340ef81f100c240bc7ee45f184a237220f8ce8303be34b40f88d2d1d063a3485181de83e301ac83f41df83be34b40f8828d840a3a320f8ce890c76077c696805f1cee171402e8e37008a0e847468e8303e21e0c3d987d10be23a2c14685c9104517c631d805d02a638da146c28d1cf9110e1c981a6851b18ec0ef8d2d00be39dc02e8e371d063a242e28045074207c43c187b30fa2208c746828d0b4e411a146c63b03be34b40228e8900ba38dc02f8e7703e21de441887930f061ecc412805b1b9209442e28015000e005c008806f07a63a342f7906f0ca631bc636858d0be218f474886630bf63a3c35d8395051a128424d828901ba14541118d7b030e02c20efc1df1d1110fe21f8505088518ee744906d0c7541c64188738903f20ac40f506d9d1a08140ef8d2c8f831594145463b9d0618ec3748e8a8c7718ec74447ad832a050231dc63b03be34b473b8e7d0b8a01640d9806f07a641b46e4825103b61df4415873d0f82031404187aca0db077c696806f07a61b6431d81df1a5a41b473b8e8300b201bc1e98e8d20e23a547fa87830f661f44040800b032a171402c83a1028211fc1e150718b9212a427284e70a5a1aec33b867d08f541b60ef8d2d1fbb3a0c03783d31fba38da411ce95091e0f0a3e0c0dd0f5b0ae46bd41df83be01ba39ac8410f5a0cb231dce8d00de) (ReplayFast.packedGroup 6 0x5ea893cef91a9a0f6478342ad844e0ab2892c1e104d920e629186910dfa20e47a651238ff210f2890c3730e05440e29f9102a06b40d4161511f86a209d488f42718b5e073a136c271067609b288fc215046544763008f72a237187c21141f183c207c413551198a623dca88bc70d1751445622980f8a2270d9c7b951118b3620dc17a510f88160242886c7031ee642a62d590a90c6141362be904c9ecb19f422b42a99eca0aa23c5c1e104d505f63c58f3d02f9442e2d785ad0da944262668464a20f085413c8232a20b182c29386fca2070dcc7b950fd8f0e1e7487e5101864a0aaa87fc4490982124a87ec23306560aaa3fdc4ef08c91c9e39387fa8c231874308858ca1f7071c14a82c2a1d70dc487550f9838e0b0a87bc5cd0bdd43d62828428a1e71cbc3f650f183ce0bca877c5310e0543b63d48764a1d714c486f50e98532113c07c50e78ebe1fb2872c1c70589438e22584b2a1c30f342c650b98aea42e286fc6211ee543760358f8aa1b7173c35d50d99ee6435e300841ca1ab3f2c35450d381fe05e2868cf650555433e16483410485433619d8242a19713c420e4a238c16288a864c38704dd431e2348514a18b04b416c50c1a182106a861c10502f943063ef875aa17f1d1c3a650bd848242ee10d862ca173160c31650b783c209a271ec09f018209dc0c98d2381ce34763a2876680ab38f402a805900ae347202ace3d1a5e01546914e3d8092012c0268e3ca16b168c83a4e9187e63a427a1c0631e8542ce2e281daa16341d4070876ea15f158c0ed50ad80ca414a855c02b01c21dbc8484fa588fe0b2c7d250a98b061aa2851c7350f0a08ca84dc34b212b19ec14f50918b2e41d2847c221069517f62fe82208ae7160c2b986a8a11b165c2da865920de41d239ec027008e1cf23fcc49f0932145215dc2bb022d190620e87df0ff110de21884368b2316fc2c8463f82fe406a2b4c63f0ad21902844c5a31fa941fe1c281a6a0fb0a4c17b50778aae06ba6bdc0511af541d60178225038135ee04180dd1af541ce27c84b4a0df3e7440b85e0a0db112c821506b8a6a20aa22ec0350b46117415187c70e52070a834c0590b8a164222ec45d076941960bf81a8a0c30dbc121505f8076020282ec5a303823db41da505b9f3a070a82cc05b010110b61e98080884f109c27e842ca0af171402c82530fa1414e133904f8ba63e42825c38d05ed11be22a867f01f111ae237846a9f6b175c7da5047847631be2fc80868f9b0e141ce405380a631bc12a87cca07f0a4c161503d85361de23d8c21f0b190326281850b0881031e3d890308003032400080c6a0771424289843ca06715ec31650318aaa0672817c5fd010f021c11046a786ca0d8435350178a5e15827f8c5351fbf100c2114fdd8aae06a27ecc5310dd53f4e417897285bb0b740a24fc79f6215840d64fb98a5e108a7d9c64b0cd53eae1c28fa9873a0cc41794fa583ba42841e04f9f825a0f027cdc555071a06727bec32f05f9001600280c49e8f192c21f4d7b84a235ea79dc29501f13b562e489689d2b0a6407c4005a0620012749d05707813a46030883098d70a7407c4407880e0242634cc6918d61452747c34105f93a3639387809d173a1c2ca8033102e3dc41da456d80a215b2744c5b903b53a1e2ca85e09d0717441e84e7d80a209440ed9033019139de39c8e37a142206a4bec05312f91f463e887389bef140c285843c9b93198c2f74d7b818a40cc0ed497d8e72171412887d18fa2264c0ed482f89f220ba420c54d0d5520de2ec83d09063172c1e8482f89fa10f23cccf4f0f3120b61ad8f3a904f00f44be48238b72208a410c0631f3d204e0318faa9023011c2b6480b80960eca400c05920751ffe0d88fb88fd71bcc7e3417982ce05e20c6c1690319064e0b481928dfb1bb437e41c38362070a0bdc16702f505f60b3817c82eb059c0ba417782ce05da1dbc39f076d1efe1808f46832305a40c8418f82d2063a0ebc1b303ad0f061d083c083b706cc0ed41d9836607621e1c3a107851dae3df876a8ebf1efc3af47538f7e1d4a3d9c80b0fd51d4640587508e7f1ecc39f472790021c9a3e7c8010f9d1f7e41387de8faf209c3eb4745904e1d123eac82f0fa91e7e417879e8e4b20dc392432d906e0cb23edc8370fb51ebe42087ae8f4f21043d347fd904220b2390c8310e4115be409856e8ff720442b744f78ffe13da3fcc7fd09ed1ebe3fc84f68e4b1fec27b432d8f5e0cb2002c72500091c8639080048e4f1c9c0024d2d8b0618ba637c0532119206e02c907c8f6306dc80b47798dea3b5239cc0591fe11c260188fd28e0f1bcc3834705836a3ea207cc16f01f11a0e37a8682844306e4110418982d606220e7c1b5039d17fe37b85fe8e071bcc38247018de61c0a375c6f30e010f461d383d0853f06ec14f44578756115a0cec16d03391b5637987088b3717542cd467380da3df20f8c34106760bd2001c0031d1219cc02c81f11ced092e22584b0800701bc001824b0ef23a2a125c24b00061bac36a86e11d063a5474984af0baa0bac7cd424b80de38dc39c805f0f623a0c0a58df70db21ec47418e3702a63a2c03783f11036015c7444245848a0ccc12546698c9619a23d8c06f03f21ce671b8e770e7201bc02a87b098db192c336497d82fe045c419c0190161206e03787b18ce6))) (q (q (ReplayFast.packedGroup 6 0x41c401e8049193630e460883a720e200fc036859519d6128c2da8659102e3a2c7ce87fe982310e464d8c0381be308a024c0270c760e9c838803d187218ec013859500921ccc7b88f9d076a01b41d39071007e16543ff4049874e41c401e803f0b2a012403d8c030872128e67584a31935300e0238c228093001c0b6881710323dc47ce9039076a01ec02487ff185e31948ad8c688fff300c62147c79ee23e7460183b48c77009c8af863b0e5300b465e463b80e2339c0b581710c7602cc05887ff044608fc3e3872900dd1ffe2078c208c77001c3ff8c11081e18ec7b88c2198ae32f23ffc03f000e01c4111863b1f3a1ffc037463b98421f2c31d8ccc984305c40b6804d0096011c6408c2104ce0362608c16b016d300e08181c28e531ca43ff40c3844602e2013c1df1806019406182bb187e31dc6698c11191a009c83d4c77818630fc15d8c770b6e26347ed4c778186333262bc5951fa9202e2e2880a987f33341ef8ce2980740ec061c1df00e201b4061820a8e7b323464884a318f9030e03881df00da083c03582bb1936030c03882e718ae300c61f40c3800e0114036806b00ce00a66118c53181a3214014802701060944061402980f61cf40144c3f829230fa029c05318ed42ae003803703bd2ffe289850900b62ffa849c0390231030e0618730a1233d140e0508d868e0cd40b58171016602dc01f82428d871b0c844507182de05c40db806d00451dbe2d180350ede070260bcc17038115ae121812f8a2605ac2808423016d030e0d99071101a076c0eb80c30ad604bc390506f93561c6c4c85053993633ac2c88c849b931edc1cb4cf58f121eea65cc16b02da069a5ffc06108792fee289850908811e56848828b8f2a0a2a3e0c2530f8216423d7c5c71b91104620887ae97bb05ac0b681a8857732e464d8cf522aa2f72014c16f02d600a45ff82bb17f533d665c8c9b01c22faa66bc5c5078532e664d81df00b6308c06e8c0c91e719644794cb18b7235ea39cd0910b2e41ba0efc1df0e720cd40b5833d02da07e48ae4cad874e10ea41cc1031071306663082511831213e325826a8e731ce46668c0d1936255461180dd109d25561a3833d02e205b406c843904d51ce66428c0d03be326c289850902e205b41dc80590b8a255406e8c2301b210ec327864b049a32b400181db0ef61e047ce87cf212241d439c8ce30b1e0f4c2f74955990a077c0b8816d109e03641268955195b32f42e2805903b61e0410187cf19c60f5c39c49558b8a01646068c9b0006076c3bd8f9d216a32f2427cc85181a077c64d834702de0cd419e817104d2308c128884f109a008c01d8241000608944aa489f8772457a0efcbeb113e3334026898d1936455460681df19c632c483d8c8503ee32b40014cb1913e33345f583d9197931ce6398201196132b684990b0913f077c671889f03f6326c19a833d073a2fac8aa8ca9072a2642644ccdf07c632f20d5c16b02da06aa634cc3b02b630d2628c5f10292314a622c1551959302e19e83431f6e17c417b489f97d6303460583a71936144c2808425113e33ac642804b0b221dec7ce8c45197a42d40014c4582de05c40da8023008208048a98c38913f227c2d2834702de0cd40b885f50cc618c412081b51f0930ce619814902ae31142f88c889817077c6714c0382de05ac02082ba80a7300c6488c8100a6306a4c6c027005a302a4b3c335067a0e7213cc96712d6256c13c898c92d709d413e896092cf25544b5828312cd309e2d286310af617ba60bcf4503b52ffe015802717fd143e020913e83bf077c173cbeb07ca32f20efcc0d19362fac173866103bd0b9e1738beb0dca458c66f42e799362fac8aa86e522c20b9c0018c17184d0b9e2ee85130a1214042878c692156423402580470092335c6408c2118a2414c173821083bf009c8aa81df229a32e20efc027199a16dc02681de984f42ac846804719ea10e461351658b0618d28b1c3a722c605248ad8c52a2c705bc0b881b50046010461c4c17a1564234023804922b6316421c8c1683bf077c7435161804e45328afc5130a1210ea029c08301ba014a1e0c04d07813fae2fa8feaa2bb0e740d3515b82de05b42538140a02705bc0b88589202545662bd8634a2af16946e4509d8f021f3c1e1489f9936339c19a8347048e227c8ab8beb181a32f42808513085600e41148417187205ac4e1803900760cd41a1816d01fe29f484e82c2a2af30342898501085203841148335068e091c8a5895c9fc33f8403d47959f3a1e528aac0e118193196173902c988705bc0b681550292319462182e7027d077e0ef807aa2a70554654515180961642614cc2904aa09446484c298a261424280850f1836094c614489f9936339c19a8347048e144c2808429181a08a48a5889ea29f17b41fd4fe99fd201ea44fc16f02e2227c4508022a29b16dc7ed514b981a105c65e418f8256063a3f5c53706da1faa8a4c0a102f5183e307861b0b193d1e1e280d71e8d451e3d487b88bf71bdc2fd8514a28b147c8695143826a04ec0115141896e12ec22584e8a27f0b04138513d843a09ba89dc3a9084544e630c860d0b1944de34b869d0b1944d62a28b88a26715f42b886a8a263147c894512f8a7e44b630f8fde864302ac0c442358a16141425a4231846a0c84118512b817a1112894c35b0136) (ReplayFast.packedGroup 6 0x45b602d9030a2d702bc8b4c53d1055459e6fb84b2a2c70a5407682c2a2c30d041644f878c963e1a8afc36d223145763ab8174a2b702f40c65157838e0912214c4290965455660c8cf599ea447a8a9c621220545361e283f885a73d0406082d309e6064a8a4c2330c0218243838bbaa27f3d3c08f51218e322f5a88cc61f0e0d44261a9889ea20b0f1421f50f58aaa192c06b8f88a1cb06ec80950d3882e3b6a865c4f921e942de19c82c2a1671bdc10d834a85a705a47a0878d05a61cd27f9c0af1fe5414e06990528cbb0e0c0c940d181aa1972065c0d1019542c60878320a15f082402f82109d1303041c18e8895d31e243ad49d593aa227c57450aba006001c800508b9d721bec75d50898d460b1a83dc109021e008a838c535084541762fa8242a0a70334011504b825a058281dc2130695032e0658022a02b2d640958a448bff10242ff5013852a008a169c25b05a606327f9c53d031110a6285843a825f1404289812f08511ec67ab87b106953fa601f901a9fc30a5c1a546c18aea15c43604cad875232b27edcf4f1fed3f5633e858c855f085c1b48027055e09027dec44d08f53ed604582209edb044c0c44e8b889a11ca642c60b19093a262a481929c7b0dbc057824699e303045814ceb837a082266fc38d0695334e0e38b6b058533365ec8ca98e1e2e2a648c1310a920642646c52b225132263228666990b027c1194c818c86191c2c64c7d8526412a63bc09301c531d62a8844098e7085c1214c69878a12da322c6450c921632633c3831c792fee2a68bfa8e530f5c3944c618a3244224b5c27b12d520e61ac8838831f15240c74c5986ae434a629c36921c91eb603187ac98a300d482e42dd81e60b721d9c051076531161ad8c2e988715347c44c3f8a9a405a0bdc35f02f530ee02c90b2987301748084c3586ba4412608c4a91f691dbe2aa8c108d8716b43b742b7856e1b0a619c367223120de29f912080db01b441b4c2f8a524522614c5290eae4522611c11103113086291810106be05e260dc1e1202930661a88281072d30562929128913f14a444f4c11871e035c0ce4c0b83ca19247b14c03827a3e6a5ffcfbd032103a60c98d1d01d12fee22084fd0ac12e762a4812b03212dc61c590b696d70d0419881c7048505ee295817a93ef27dc04e8b6a960704a40c647418a52027407387410e863d043ed90cb032526360328ffe92ab1c2c5b848119022110249cc62b0e0d227e04e817a9023400c033843a8fff180433547d1858604247fb47af838e08423b7c03f047e073a398c5ab1fd51ca62db802d0b2a134c2658e9307691b0e07790948cb3012c74444a38a6a100c836434389b2135c2658b9c809305bc0b8804880df16ac8454027804e2fac5ff81df2156339c037834307a63fe40b8816b0162088c2078cbd008e000a1a1d0ab17fe0202023c5a3008d0a8e01f821080a7016432c4047806a1f42022c0350b460702014c6230165009e673802700520f4c2d287af22be0e9c1519071008a019c4aa404599ce0e9c1519071004e172c1a3833d04d20d0c5fd402980a6333415183a720e201144aa83a7054641c4014804b008e306a014c3a7054641c464d8c0302e205bc0228023202600a40138ce70e52198c65e81b5074e0a8c8388c9b005a01ec39987311ee2203425186c3081e42247ea8c19215d1b0e15183a720e2009c67381b5094600b403d8731101a172c64d85a502d605c405c82230bde1dbc1e28c1903b6075c2e182cb0d8231d2251c16b02e2318436184a30edd01160138ce7074e0a8c8388c9b008a019c39485cb0b4a198c1e485ee8e53300c65e9053005a3fa2361cc6118fa00ac7f0908880530a8c64d805303be0aec0228017199a41c4035806718a600a40a78ca880a7014c4c68053005600b46338ce7054601be0b58171047e02c2029c89f00a60ee467380270b4a14242fa86630e5218b4317840f047e01bc35587ff190a1b0c65e47ff82e205b4133806501b101be038806e8e530a8c0298ce702d605c4059862b0161158e00b8ff280a70ee4673802703be014c2fa86630b8e1ca2029c04d057601ec398880d03be326c01387ff00a601a47ed85630b7a305462c90b1029e31ca029c3b900a630a485947ff8576077c032907b1fb616f464847298a26142439486508fa33f547b681c08e7b01c41fc472981aa10f2251c40f01850a8e151915f004e128c2e682a319ce144c284834304ce10f2251cc8500960a8c67380270946457c2e38343049a333432cc5c50fa1128e65e83d919990a8e00381df004e339c28985090b960a8c0e884a307de455c4aa8440894700f461c815719bd0d0e2fa82e78cc61942151c027000e077c01e803f05ce128c151834303f6055c622463b8206040449c4343804e001c0ef82e7094600f401f82a31876056c0fd8c348547001c19a83431f6e17c41f781fb0586302c61c800319e2314c65482a305a22c0a2dac0ff02e9128e013800703be00f461942e7804e001c0ef803d1912314461c402780e2009c1738ce2809306d401f8022804f338c3948cbd0c76009c024804500ce326c2518c848093009c31d8049190a012c64d84390947308c06f8fe91021012601385950c76326c4aa8c290092011c25180df00f5128e3989039101a2064744873c8093306c675804b1045009e31d83a7004e)) (q (ReplayFast.packedGroup 6 0x47de00e800f016147d605e9176a3e7060c1c381ef06da47c618c839ca3df178c1e383fa972b13642698b94a3b740b47e651d58c963e2239dcf9d0e75474610e80a5080d459e1e2855122cd46ee2d5863483df07bc66651a181ae4682530c12d025229828d0c64b04d944f63a7876483df0c640f74fa38b5618ba0f7cfa31999043e8d0810f0212032c89e826d03de008a8d0c1b9036e09aa8b1c40920d9455675c8e7904563612890c1e504d9421637b9084a1e31934327858ca11715ec3174fe1827204cc0114fa3830632a61b091b498df31bc6cf86e31b7931be36686c91b2d17f637a8fe08a6b14d47d1408b811617f20c1d0f1035a32a4845816b0e260db4379818322420a4c1c68c6f0695036e69a8dd301b636225e0c4d3178131be29f836d220620dc63791baa2432be48ed91d921e232a4845853f06da060c17f9103106e180415f8189012645545c550f18632060a870c1011abd403604d900ca16314f41b590b0995332a45ec50c58bda19b2654d08b218a067c65450c583060c640d6508b83060c640d750298d6643127c7c44b08f5375622985148f1b3d043c6818d04b604840e882f299d71d945dcc74f02c12ace220843f08124382163c2c30b5e0b1a0c1c71303063e3c1b58ab3220618045c58af9156e0dec1888c190f6e1e1c88f809f177644648904bad83321e62559c183199929a62048634919b100c8e848cb871a43c2118c29319bd060e7c7819f14d61c4c57c818315663e3c1b5839d01820e148d08b6283073e3c1b5819f15f2060c41b86970e26446455b839d14d60e1410a827723aa440c06091ed0ec61d9c3c3878f04b6074406082770c02468446688cb169a44e404f85e519d608c252ac5dd041d20ee7a0818e8fa3152426187d08307060c41aced717b1060e7c7819f14d620ec30091db1f1e20d41b59029073a0ce41bb8385058a0b1c0de817f03062be410a91ed0ec61e1c117823106ba027c7c98bb89077476c7c7883506d6067c41d91ef14d20e7484583850612291241dc27715f120d67c7819f14d63e3c1b5819f15f21c4c52a860123b6085413b91d50d0a030441d8093013e3db41ce838523da1d8c3b388350f1e096c0e88bad0a7a0624287810f0412081c2f6916309d2020402d8dd4975b2eb45dc852306ba1bf241dc0c1042a09dc8ea8bd906ba08cc3c287891e8220ec0c984eb0df945a626883ad08c213d420c4b618412084402f8f9094ab3e3c5b08093033e476c04f91ef22d229528f7caf90182476c10a90291f1e0dac0cf91d5073a0e148f687670f1e097431c866aa3db33c45b1502995f21c4c13b8ab696c33e3c57c836b033e0e7419c838516c1373e13b821520512d865ec8713156e0d7453587130d0a2d848ea8ab7042a09dc7c7836b05a61e1411681bd058605fc2134b61956e085413b91ed14d22d8406083091b0a42ac6e751eda0522eea8f5c39d071206a28f4c53b0c3e1b52393c2c506720e720eacae90465074e0ea81d30e4d479e031813ea3cb17347c851e38aa60672249c4f5092547868908b8aa3bf100c3cc4f8f9f1e06ba8eec6091b5d119e292810109a6119a814c35d186a40a464251db8e262ada7c7c1a907123e3a8ecc37f16c50b4e1698b62a3af175c35e4ab384fe09dc55948db8ebe236a071c09b01c547561c18a6aa3a31104323860f084542be05190af00451c4e8e887132241474e3e18464a3a341945c547138e26454c83281aea2571f6c3a2841d01ce100489551cf883a13d423251cd8d662ffe224854917fd472e79c80eaa39342fc0b251c18a4a47028e3d003000e3fea8e2d103035d3f6e0cc813902663f6a8e1c52506a647060808178a37f018421f506586d20c641ce81c706320da419c833b071241928dec621219b43341ce428d8de60da429f883722060afc159828d031146ee15f8188a373188433551b782023d328dac387073946ce090876ea363174c32851af813a05da8d6c0a3012146ae1af889ea2db45b43b2517b86be3d228bbc3c7087d1c4e8bb8b8b0e260e64389838906760ce41b4917a8bff18442ff858ca2f7071c8324713a2f61c4c0d647d188922ffa389c7d1042e3e1c389917b863245ea8d4c3d71a8d469e14982f2a31301e426c8162a2db1d3c0b147d1a2ee2e2c18c87d091bb169c33748db907e1bf2014c02904811f468bb836922f6237446d91a7038e45b414981e7058606bc08787d0a2db45ec0d6917b234e071c8b69188a34f45ec0e38207035a45b68b7917711b623740d7916d0fa3071c1b487d0a34b414c818517b86d20e723e8d17b1ea60d043e85189842217347c880652311458e8b191a380ba04fa8d0c1290612373c4108e42a33f3f248018246a33b0f148cdc551087545b602e916c9bab373c6e181531ba945be0e38369007200dc8b744298aa210a28ccc52b184204048c851978b921af28cac00901b1464e22b851481c705ec79c80e2a323439c7a6518f8f4e1d528c6c7c31e99462e3858b5ea31301a4818517b815245ea8c3c05d0289461601b8240a307018c7e4518187120e728bfcf4d22fb1f0c3a6517b86d205fc05190130585419616190651ea545e66c58d3701b63752827c05f209d43c609c90f0a2ef0e4c6665175842e3e1a7a5c38f1e953e1e1c78f86a2e702a4120517182520b628b7cf5306820b0a7b6c5391ed9) (q (ReplayFast.packedGroup 6 0xae2343c7ef092110860818f4c865b1d943d4822e85a713640b242b7842a0d5419642ad8c4638f2117c291060645c20e9c07102c503f61ac86fc813315c42d68b60812b20d491281ad055a440c41b83730a7e1bcc37c810f012a185434680990b5605ac1c382171eae24741a5867b0b1a07948788f628133043c8c58b6316720a441878bd715f229ac060812923da1d9c3b287450e9e1ea490982d90126062407d86d102c1025641b868522060dcc29f810f247202541c3839d05fe026455b8b3917ae29ac5b18355052204a407e8bc909a6040c0b081bfa40e0aaa07ec9250c261bcc0b583731eae16ac342853f0d2a3f040f280fd042643c413540fd821e2ce45b1829114d60e040b4835502d603f40c480fb05561e6c7a0873509e63f0a07ecb6314d604a40878b3905220e040b48355050a18040498421214631248368142813316ac0b586310bea087c842826f056e42540c4800b2001025691c91030c0220dc3428b632316043c55b8b39123e248c5eb8af914d61a1c1428355042a0a440b480c119e20b4c3b187670f0a1e6c196878f220e08bc15586ef0de2096c04c8095037e03f40e9523986e61a3291bc30305554896156819f23c1486e0e49224923b247490d923586e20d2a919c1cb04891efe18087bea46309042fa85ad0c593cf61ab8f3d240148be00d801501b148b62028514a4570c0c16c52298d1e3d325e3c68f178d412e265904a9ed33da462c5227807a045a912c0ad0481488e3408453053d48860f0838b1ec5487e22a8682a43b1bd414e834aa4371624010829ea433006400580b2a42f0064059521384fe039a156c2ad03513d260818a16966b188c337493986e224e2156c2ad035d236e0da81b704110ab646d8a21055a484c7a4830f06ae0d8c90b8bbb16c6227c14880ff0eb21e7c15586850d1e2cd45e44f3d820a3cf290bc363127148560e480ad04893d260878f491671484e156921186c61a32907c0370165482e2b88650a4130a6417b4f4994420ab41b1868d07120e7417f80ff06ae2f649048f691e9147e630f86ea855b0ab455b4ed786ce1a32746c3a11d1930be1bc8b62980b04ac0b04bc58bda19ba138c20904e2083a5dbc54917a10ab615681ae8d0f0c145b142ad855a28822dac6770d790ab60d482ad0d0e16d41b391b50c9646845afc1fb0cd92cd629b87028b6b0d6c3438387055a0d9c08791f90b6a0a14346839d166a2edc5af82ff185e0a443ac80ff0f3e0aac342868f0e0614dc5e245b5821e2ce4156868723f202dc1b3809b180a0d6c2da83271dad16d60b383870d1a0e7417f8b630ede035c14881210b6a1e9c39a82d70426074413451f9870e0d9c04d835b021e14ec381868516721a341ce8b6305fe0a4407f8f3d02e927561b387028d1b0e148a4468793aa06a22b7c6870d1a15ba8ecc68f055546062e5858ca23b14ec89649d593aa06ba806c11b1ac92ba68838ae9185d2bbe1b3839c93ab2adc4ea8a20959b19dc89986bc93ab0ab41b391d9223202dc087835b23020bfc8068ac313aa0c5c3ac80ff159a1e7c14882ab0d0a1a3c381853715dd40361ad900d06ce043c13b821523f2482c5918101185e2cac88e875aa417043c1b3900d04ee085407f91f986b605d46af875b023644763c48537223a08ca8c0c2ad06ce46028ecca21055a2be404d810f04ee2ce41b382151dad462e8ec8af8a2930c5c1ce4ed786b62f5c07f81750eb61e248a44e8d80b23a3461d4a8f951e2dc25dcc3810f4e3d0416b818d03a202f41344a8f8682306a541c64b22490ab615681a8938f2ee43ac42ad855a06ba130c3791831022e130808a855b0ab45ec45b58eaa16d2156c2ad138d232e0f091a0855b288455b8c8d0eb21e7c04d91f90712043c5418ed7073a0cc44658ac30d160c3c07f82ad228d232e4658c8d0eb61e2404d835d021e09dc10a8a8f190a17b48c58b23163601e407180bd0aaa40c460191110d55462e13b809b021e03fc187914684e300ec1384a8387122a0a547c277042a483c1194a83873a0cc41998c1b032a2dc24e3c9c7021e2ce454189f1061e482a541c29115062be48ec821514420d7437681670eba3232541d18b138f043c5418a8f060a271a8c5c8db23162882906c2ab02ca481e3a887a2a31747e490692070606462a903c389240e0e72907c6010cdd48368fc8389073a0ccc7c3809b021e03fc8a3828517ad0ab61ae82ad02f547e617f8317241a271e08789c7151e2a0c1ab920301fe0a448fc520d821e2ce4510920b86ba32343ac879f24132d8c148868b01fe0aaa903c3331f0d48162d482448f1b0e0c3c651479b0a209c70047bfa28e1efa901c52b18b1451e8a38396a4030d5c292810502f132461c08c90a3f31d643cf868b055543b601c8013022d04c6098854905b243b40c851f38b4e1a9279ecf69055520f641e8f3d18b1236e0878b3882f714ac1af88db02f51c4e00d800d016507be5b186b317a1060e2f68210821f1c4c0c181ef23e648040d6810f02d60db4379838f1eae20dc881853f0fd61a5c34e80d70aaa3d3c87891f90c6217dc220410f906e1a7434b836d22064464492816b06da1bcc1c78f570a7e44e432281e50bca043c1368189206e40040e6820aa40347cc0d751ff800e04628fec039040d47ee0088007016947e63b785550806111428a84ab0f31) (ReplayFast.packedGroup 6 0x1bd435d86bd08fe12a416588d31c6e3fba1e0c6f518fe17143698ccb0d761af423f84a905962f9440d90a107812b2e400881500ae3a1c0da8bf30b522f9c5ef8be106920cfc1a285c90b8e0bd45fc826b15962fd25f3ca5517ce2f7c37a86d317f22f8c96d8be497c7171402c86f50d763e9435e4a558dee1bd41d391808dc71b8c67748d382b6322a40ac8151949231e2e5820e902b3a1c1078e8717c6205465383d918f606d42d48c97118e171c46948c7992e31ec37b86f50b1a231c469d0571965231e02985ed11f1014e37b8651049a014a40ac6f70dea06d41d38801195e16a48c048019d0e2952283c5b9009620544068fcf1f3e206a02bc345067e0bcc74383490a0e14341079197100216cc2e385cb04d612ec02b8cb7192a328c62f8d01059a234a02bc055067e0d1417988c700ae0d2419f826b1932320c66c8acb859e234e1298ad280af0d2419f826b00ae311c168848f16b9015e7fa82cf0f021f3c02b8c5b15a6094c62548c786920cfc135834505e6325c63d8c4d194e32cc16a848f159520060da8345067e0bcc743820f0b52465c37b86f50b1a0e9c1a2833f05e6200447c88c711a62fc65fc8cdd07b2332a469c8d3059e0b5462648c797be320c1ec8c7e90030e9c1a2833f05e60cdc1e98801073a2fc463c8c47192a0e5416888c697e333cc16788d2900331ec6268ca7100232da5f2cbe517e233441ec8cc297cb4b745f283dd19754b761ea83e317cd465e37a91969597094c56552db89521aea96ccc8700b2333a743c1ff1d0e080c6724e878dce32aa662c6611d0d165666a8cc507b22fca2c9c5950b26332296bc5c507663d167a280449afb089c0e049ad844e35f24ced2d7135a182c4ce52d78c12181c4cf52d58b8e174c105405780ae123c1e152d38202271c8e052d182523f0c1818cea9857100c61541c58b4607122b2c56505114b3e025807a9fdf17147f752cd829e3992965c2a71c154b2619783310b3601b41794baf9556182c5d752c78a96438a962c5030ac11c9e1b08726838b07141db51ff802647fa866c36321994b0e19d839ca58305dc95fcf6f0ab54af61b38700894314642a284a11e994aee2998188a57345ec8438190a56f0d9c88c5295a52a10fa8d7c529235d1ca6026872895330d4c54c514586ae451290fc29d243d4ad61a380270c020cd412352b38056000a886c5312219448e2a89122a1fb0d5487e4c2986b630a2888c06b222143961b5907b21ca0b22958d04507f613a290ec16f24394abe2539292a55b0dec1bc8ad2a557006408c52a9865e0bda54cc35b15314a9e2a3854514cd4a9675f8d3507b23b0a951c50708794a862a38952a53f0df45ce529d80d2404294dc06d087d1976060865ca533036c06f80dd1a0d4a5e2a884b2888b140c222529380d60f428bcc011000e02c22ecc5d90b1928d651a8ec49a1f45e49498d0f01c2357294acc7507a117fe2c6821b0bfd28d651a8ddea527037406f8d08a52309dc54d528f84f60a0453c528d86720cbc162528b8ce6300c03652898032002c05a528781e2046293ec1b524f94a1629f86d4a507141c288843a95330d7c54c4f6d86d63db2930c07902c50a5e14b9260a5030f9477b423182da08c293fc51f105949f60dc8242a4f716b431a52798c02009a93bc227044a36ba824c5ab209218d293aca0316fa02744c85273825a1acc737527192ca25b413a8990a4df0e141c38672a4db147c28d8519141549ae1c18ad2a4d3341c933cd4f082e3502514c4f91451108e29d8422a2cb15d48b252658a7a108a92dc1b524b526ce04e89b2912b0734021484d912a213413a8848912b0a0413d8894907720ec40151598ae24562931c51d0a3e146c50952618d321de2863c009000e0362236c46d218d497e28e851f0a32286a869d0d31dd149760e38634a4b706dc10352599e0a3c5c1ef8d4aa297452c67350cf86d2433a81ac369206926e63b08190929b027c04d89b8929325244a652578d1205ea4e0c09d138145ae13b8adaa0273d5c809834a946b037c6a5494d945628d413b894c8d4715f42b886a29cff188c8b54a2989fa10ea4a4c949145209ec4a3494984ea0a044a44d8b9b1608ac73f52558a3a146c28c8bb0888b142c2224d379a6634dc0aa8e04a1130b1c8444d339d6a34cc0ab8e00a4a70f148a7497b861225ea12bc38302d2095a574c0a10c122ba2928c3831739493e2e485750d79493629b8fc10e05492e2659249825633ac5ce52478d1e3cf2922c7551e823f0a12bcf410f4e1cd40c6825705ad490e04a89aaa2db05ac9215149825645b280ac365229129865309014a48714fc89f524187ae3142196c381065948fe184816297af16bc3524bc797ae2f1c59b4bd78d162f5a917c31706320a7a2b1d22f0ac616328cac05b232a020291ec5ad039d48ee8f691e6a2e707248b9523985d60c6a8c5c2ef231548966838dab02ae35923dfc3790f7d47b600c801301b13f567a78fd50a291d061c180c10e81158e2b1801d01b1472e21c83f6a31703cc8b8c67f053d441e1488131870204c2861c3570a4a430a7f9c36f1fe52ee60948bb8984714e41b780a91845434604e91cb113d428e0348f8ca10b03040744f4981fe3d225ebc6891655247e1a782aa923b04f43b745a18b42070241ad0d101f91e1622885148de314e483646efa3f6))))) (q (q (q (ReplayFast.packedGroup 6 0x218c23e89250d92003c00e855f0aba02cc422801710f216142bb863510ce452c305809f18263d3a00bc01703be3d3c43fc337069200b4120486388fa2494364855d0abe008400b800f003a1bcc8758f4f0172077a38ac6c9181a303c2af855d1e9d162608e818888fb00842c48907001e007443189030e2a11f40b9809d016622aa23ec55708fa21fa455cd890afe008448188630c4222c413b88aa8e2b241c431800f003a1c544758621116202d41408913813e3622481c8a1004216244838863001e0074481887f0166027448988b106c60914123866f067608041ce4913804216244838da11b5e182c49a91130a6e244c1d68bc511f1240e2ab847d88fa15fa469cec71d7e0f5c76148b986c22f82455c64b1171229e26788d291431c6c4754893891e3492411c227008d16262c480208efb030413b8dc28e2b24d438a88ea8b1327542bfc70d126914264118929115618244814021925e14242bf85850ca209342bb83a7075200842a6852f0eee10f43008267004e3d3c379862f044600b41d38c8725b232fc66780030b8a00d42d18c16804315fc2c286511906218c28485770042005c1d4889318fe4994645862f11622f5c14285510282246c0958e468a1322842c2857f114e1534492850909f219443be86f30b0a15dc0108589070e0d9c8898631042e0d2c917839c914f15fc2c286510de6229c7a7853117ae320c0d443ab87520eac235846d17bd324e08091ae95d30d6c5744c8f805a0d2419b824299170ea429e80af0849320e1d383a90aaa035c21e4c7f87521f0429d893918f747dc2124c7982aa37c262ec51f18790f7e1ef8d4098b7470408091c898af156c3ef8808989f0f4c27485b6989b04ac7304c4b87b23772623c5ed0101310608192d0987b156c7b791448ec31d842ad4c3781fe05825f2c717125d2326238818891770e0c84248b38ca210fa444c3990695143e85b839c88fb20dc881862106e614fc5f281890a1e067c95b89250afe22ec8da839d070a11f42f68b6088fb2f5c2a1888908fa16da444c853113a23bc4448c67116522ee41b83730a7e2f940c4819f17ae1a342bb8589214a16dc15f80fb0a860e9c32c88c91176222426b92d0985b14949144c2586e218843804c1f86e2437a4eac53b13a9304690090e708c9302694f812b19d52fe609483031b892fde29b8bf58c42444a5f8c62118e52f9e08b847897cb003c00e92b722a602d25f1c37303112f8618987cc97bf14dc23d413185220c14359813097af1bcc0b5853f1e9d2dae5b58c5291ff0a4c189838505e5234e08092c08d9323fc36488d295971c3c49a49d58752446a4aac53112e523fe2db88f891a715342b085311143228449a48a7802e003c7fc81de91431c2c4974823904623fc30588a69047181430388a0903f152c2594819870e3f5a2cec59d1af9205e29888158a96158239dc2270089031639d80c48b6f003c1e98017010216da400c2251b711df6497871d11d516de2db877c838b00d40e247c1924a24bc38889348efb352c1d38ef707b23c123bbc52f22751ca62a68cac8b6f16dc1d387288e670f948d447299a820f546a345b787c616da371c369038e45847a946e185260da487c46d78bb246aa364c3a70cb317b41fb45d9813a43022dcc7590fce118a2dbc3a707ba3bca2d7c45f076d0b6e17082da8b2b17d42fc826e8af715c42bd86308b2717d4905862c876b00d41da456d8a62275225cc4e10ac1015e0258056860f33bc36486e119e612e467042e98a224a8a0d9c6f50bae0ba435e407b8d9e1b1c67c405383663a32016c02d199e06d4029807b0b5e07cc0fb8ce50dc632aa03dc6f70dea0e9c2ec402d9d0e2fbc016805303ee3392016c3df0b6e013402981f30db60c1c64b8ca5196a164c0e681c7198a00b440b88191ee240e462b807b081e038406f8c092002307a183c6db00a615b4394859519ee053c62e86d71a0612a4183459580a6164c160872902aa053c61e8c3118221b5c62045938dea1bcc5eb456d8db633240ad8155029e330c61b8c4f08e21dda183c6f504fb175c35d405380a60c1c13e877d0db6324a25cc6f5097109f6743805304fa0c1c3be85078db62fda25cc5d5094a1aea13ec30704fa141c1ef804b0971141e029877d04fa1e0481c83070b26141c1f28cbe8a0f32fc025802d00f63274667882301be141c676427d80960c1c13e83df193a15b42c88ced199e141e21c8c2484fb014c37a86f30b2a012c02983070f8216442b685b903ba0b2c32c824d04fa1ccc67f8c2d0872336c410850718b91cce36d830684fb164c02585910b72077416585e119de1b2440a802d0cb209fc13e92cf0e663dc44009082902b1bd46658f59198d2006379868f0d122e4418c8b3e8f831df436d8ca08efb1bd43798595857a2f5a1e0c77d103e15a2183c0530402339202bc6550f81014e0298801102a015c37b86f5036a0f0418383a70b1a16bc67c8595095e1aea2cac6cd19f90c1e02988010782323c7438cd50b2a2f8c18343c1860e17542e79282860f200402988150da633f2029c8151d0e0cfc1a280530bca17242f382f507820cdc19f839d16921bcc183895516dd0f060da85a914aa1b4c5f84053836a16a452a8acb102a015c74386f70dea163466783c107b2234c3698ca3192a23e42f6805320ae3402469c3c107b2) (ReplayFast.packedGroup 6 0x5400f813f02521df645b8015003603643be885e90b7216c22e8685065e1c0c29b88c30d1e243a42dc9310d16230a3cac4e112e511763ca845d108b1c34490445d88ba1bcc4984795915a225c22e800d003632940d280b10f2a180442d885f118606d443d809b02f62114600485b8de6230442d8875013603fc5fe48a3866e0e7244bc45d066e47c2432c31911b5117600681b9002a06ec00d845d06ce32541a5802703be180438380b888bb11740dc801503760e6c65d445d996e11741b088a90af2162c3528c8b06c2225c1b2870d11463294432830f1c21117622e8cb699770d2c0b58cc303bd11761b2836108ba330c2bc858b036a1a9465d8cc5198e089c36f8d78998f18040da86df22a933160da822b04521b7c73c4cbb997608ac1148e809987003400d80b0997736041138d8e996f06e40dd8cb50695242e65b88c10d1e242a65bc68b0d1222f2623ce851d7208946cc483d8a5620f437e445d804e3d5c65d845d0736236a22ecc4706ca0d840da845d000608942bc800d003e162c08b88650d4a322c712445d840a003400d80b10b0e15e400a801f036a020408b83d30bda0fd43178da31afe36646dc845d1ad5311e65b8c4719770e6c92d4c478736161c2bc862f001a005462388da996f0d842bc858b07363ae435286df1db132d60068015003605ac05881de996706e40dd836324fa49e41a54caf8c560dc493e4cad87120d9c7ab4cab8b0e15e40dc81b50e2618b4124402986c600340dc81b5003600a493e486f81fe21ba653c62d24f92296140828711493296006801f034a045a45ac857018222d2651c18b034d328634282aa902b14b440a48698202040c4344c9f9a2e386c1ec8e129933134462d4c97801a006c05889390e2532560b586f306e63d5a169c07905a5322e44b868b1151219644b80ff10c9322619782f2990f0a4491545918716085c137816b06de0d2c14c829b0b22028c0548022933b07847d640db81b64a6468680e11ab5258604f809d139525764ce895d12c218144b14c839906349472881551bdd320e6418d17029e382a641c14b029234ea4cac10f132932060088007016531fe2a883c50d5531ee4e3917a98e313048e64c638c5638f2627c6ed0a461c9260bc529020205dc1d6875b0eb21f7c3f3841b09ea118a609c52122d130462d38f78981f1a3c2324c0da30e002c7e64c078a8e1972190c09b03aa44c2088c3730a7e0444190423d9e9a08f45ce4be5878a4a5a2c8c21704d23d542c88240819f085c05180cf221d2f86269831125a52f7e675819097af0db43814b3b878a10f2593c525020a30423e8c12b0fa108f63f38764805700ac025909103b908e611c823d06952c962e4867f0b192b2e16882cd1d3d0b3e72582cf1c712ace6fb8146801f021401e800e8f8f173c7b985f5023d00c601887c6950f17d42e8858c884b02ac212424b8a96092a4dcc5471372156a007c00f1e852a1600790e48bff003c2ff4a7d801e404a4eac00f249924d6007907a925f003c7f04929801e43c2466c00f119924960078ab29237003c6404907801e4692481c00f215d034600780d091f3003c82940cb801e032a3d8c00f0f6123ce0078fea8e63003c3984611801e1842322c00f0c8923be0078c8891d7003c8a148e5801e44e2307c00f0c1d22c600791369157003c7c148a1801e3fda44ec00f1f81047e007811e8b1b003c2c64023801e008a287c3610a1d18fe01e863e90f306548ca48678352065425d486390c6219c53e86051509219e30586071649218e5938a870c122cea429c6f70de616943164795805a1e546318c070456327a425c08100720622422c2a717f911f623e8ce88f2b00b4422879518e12116113822518251f0601b863c8f2b08a460045b781ba16da394c0391f991c562b886ba88e7112c26d847282ef04040bb46c9801e091c12180851f09195e1a08333058516de11287948b23003c2d68fea8093003c02481de8b0b002c815457f8e362df22bbcf191b56105c77b40218fce1f72007c021001e228449243a788e220da007c00f074d00761c2801c8a130c4c7d64017870e3d8a007c021124a15fc007801723710eae1ad91c0803b0c4c83e400f801e0eac0108925003a24ba1d5c653074f00845f28924803b4adc2bf400f8a120eac77d83a71e120074394800f040a353c1ec88f8801f14241d58efb074e3c2400e87290aee07f400745778a120eac77d85770006168c00b8f29074e3c2475580590b0a3b242c8877b1f3a41d43e08dae8b0b081c2bbc50907560e9c7848efb003a1ca4101800f9a9e0f6400743ab804216142bb86350e5223e42db8509004e195c62784e70aa20eaa00ec5850aee00743648630803b14243948017074e3c247948efb1e420f5c36488f31d91003e477889d001e007405a901910a5142630080170cd6180400b83a70e2a14223e0d037087d1dde11582251d911ca62c285770e5218c40108017074e1c543e047298bda1b2238aca2922251b2600b866c8caf1bcc010857f124911f60168003044e32721d4cf270cae3cb2010c729002f11f44928017034a0ea437c8020875311f449280170d920ea42ae8bd687532b2c4724021959623aa00bc47d124a005c29780210eee188c1d48c7a802f241c422847d124a1b24007801d0abe157405980170e2a028404e884a908b)) (q (ReplayFast.packedGroup 6 0x343e34591801a1642364c00d0d9121360068a549093003454245ff801a17fa422c00d1fa91c4e00689d48ceb003449a4645801a243a308c00d125d183e00689288b1b0034466458b801a233a2c3c00d1235160600689068af3003448140d1801a03422b3c00d11f1032e00680ca8ac700344904501801a184227fc00d0c89117600688ee8603003447541b9801a23920dbc00d0c1d06d600688b083570034455411f801a2272023c00d023d00a6006858c80470034011401f8ace1c0a00dc53312e500560a681591c8500364228857037206d4006801503560dc4120884d034a325a006c857001a14040d28028801b215c11185810af206dc006801f0b1606d422e85870036081c10585ef07a6158c3528117109e0d8c1cc8cab060213fc20780468ac706dc0da801b040e19d4389401b90ae11742c386750ac6006c389c31911cd161e2c3857906de02bc653401b8af2162c352845d10920f4c2b188570446003400f801b016619d408b840f0a5e239c1cc8301008f143423d80468ac716042bc81b7036a08242f783f507e6158c22ec45d109d158e2c08579036e06d410485ef07a6215c2c381b90ac62144389862d20c121462bc858b0d4a215c111800d003e103c0578be7008d158e2c085790b0e162c33a88e7034632a42b18850908b215c42a88451261215600a81ab117a2152216c46b09c9011e2bc858b0d4a003400f8117036a10b44858df9008e385a22ec1b9036a414422e48e186da1aa246fc3530eae470a428c5870b0222ca427c84f11be1c2c47045018cea239a27fc4ff0a023d5a25cc52d09712136426885097f3072c6394bf18a5a25ca5f1c1e301aa09b25cac66d0bea19ba027c20f00760822002c04f01060012592c29922290a2e2ce822705152b2e2268c2a956713ec1e28f47105e2084259499d86e64a12495c5a70b4a1baa0a2c00b000e0512493ce0d029234f23bbc7771b11230e28288c2847300b411c44258a7a109242fc38110bd05de2928176820b041461645af82da3d2a019c0330b5d1e562968794837706ec592424b89b6092a492c363236914261c2850888e714b423949038152240a490c6f3227d243e379916c91b70d1c7ed48d186ce4432467c551124917fe48d85fe8f7f0d3c3df40998b4a0262460c309205122fe184904a851b05ac146435d86ba321245bc385202908be1c0822e916b0a6c341488f889613745f2488b8aa24752443c277110122163458f2a83570dc40d548838de648d243ac5c31cf90c06659845c84c30c04148891e8357188493e412786e22fc200ac8830de6049c1b880151eae32cc0d54249813a220200ac12706e2220c0da801b049222141cc8387070a46f44438caf11820254049907910ea098400a827f1102223a00ac01f002a04fc5b3888b116a2fe445f4261870e22da124c12706e2220c0dc81b504c218841249103192d230e285842f0961230600a801b03360362130c261012922d645a888a917b1c5c495426184c2239a456c54718cd225e1ab889e9107225c44148a989be31a244cc3c51565220e4418898914b0afc18d4899913206944734899992e221c4738883112f43ac0934887837206d41b3824108b922160b686f31959220e38c892a9103301c0608d2282f30d4c294817890f703fc63d4875837606d41b482c290df0c544ce48698a8e3f0a432c4d7172909d613a839690bf04a46384857824e217a426c71910ad205629d91f88efb152c26d85608e3b136c40a46b5899630221dac4d325a5095612c82551d39098638e892a824f0ed422e81270efa1ad442682bf10ca069c130870f106e22a2130c45d10ca069c08982ff057e03ec43482610f721d3c487888f09a604a40b048698e1e20dc467486590d222b44688351034203ec17f82610f6e1d1c43d885b813605d2426ccb510b61bcc3be836d1eae06ec0da82c90d3e1ad4006801b109a14fc0c48865016921a638d810e90cb0db438c91191255213622e81a7071e2134006801b016221ec48788ad0136438242dc9310e1e1ad2427c70f0e32249a424c5810af206dc0068015036a02043fec5ef04151dfe1b592ba8efb049c1da845d0635049e09386b588ba239a141c6db1ad1049e1da8315024e0a0c456442d90d221bc45e42838506003400f801b0e36248446181a1016221ec08b809b10910a0e22e81b9109a3e1c141412788ba049c4268283071610b2093c45d034e049c64a86758e1e24c2093c2ff002a006c1bb82e305ca0e2c4568c1901b21ed43db8f41024e375c44780c1116d049e1c588b7002a006c1c580d906ee0b2c0db88c3111e05a494f80c10efa30746e58127056e170c0ee86750efe1ff435a484981fe357a216c1b70372213a1dac45d11ce0c44216925b11b611740db800d002a06d404085ed07ea0fcc1418eaf1d6239e474c8eb50b46171402c84d309963a4c1da442da4b6003400a842c908f14fc5f14283908e2294424828310ad211e42888df050a226222ec84706321172167c85b10ca0b3c721486585aa2b2c74c485b9d7a2b2c725445da4b6211c432845d0b020e1c1c48587001a005400d80d9010217b41f988b2908f11741c48875070e220c440885b110a0e1400f8015027e221c13b8846910f0e241c28887060606dc1cc8e990b02390c75d82d50b6a3af243ac45d070e22b41c288d10712) (ReplayFast.packedGroup 6 0x235e1bd8af691ab0dfc64348c58c22236c20591ac915f0c643d7489b850245aa448d087228922364388bd090ef04a44dc48718e1a2f522dcc64b002d13360e38f5302fe143a230c01d253a14221f4c50111dd0e9629f8bf487474914622432d865a3f0a1cfc103181d0ca610b8c6280430ca42dc887708c20fa495b890500424af48898537099a24441d288c50d2e161a194c3e908c216e495b89050cd6008601083290a3e0e7c1d186010c4221c2266c4cd065121f61b38712899b1334488487790ee0fa61f4832890ef11842dc861911ba21da2dcc5b9126521de30c92bc90e714dc08f86ea88c311841944871915e028462289090eb50e9601083a5123521b62fb8f7290d70a44182924690c30f14201919a80430084194485d832a10fa130d0f304c11fd62a98301033900362258c7f08063dfc0068fc4814b029405580228fd3169c2d2899c8fb335046ed80df1d7d008626b802088ef14e422584768faf112c32047d383d200a23dec44b0a721a7c089847a8eaf1ae408f4191886e12ea010c1910042248a320c4dd028d0e8629f8f8e804321f42dc871b0e2e008429c893311d224b48818837033e4adc5fa86011122241445781690a8e218428d839f074a0e8c04f83a10c8211c466040218e2e1c6c43e85b9073e0e941d1893311d224444969103106e146495b86010d0a0084482447789ba11da2dcc70d06511326229813502123cea1d0c51b073e0e8c1d088468837106c61544618e3623a220dc44f0acd0fa638b892c8743024c62b841a8653248c0c8c32911d20fa40c883a50742246447b81a3112221842a4812b0992124423087f487d321843ab85b909b612f43de886b0fb223ec1f487d30f8621743eb47d990d61d5c2dc84db097a1f641f487d30fb6238c1cf83a3013a14a420d47d98eae16e425e886d10e21fa40d2885d0fb221da438c86b0b7212f4230486b8f7a1d5c2dc84db097a064447688f110da21ac47a486d8a421d5c2dc84bd073e0e941d18c330ada1804342802090d7235c0d2886a8faf069443647bd8b72136c48885b9097a1ef446b87bd10ba1fa43eb85b9097a064443883e911e921c63f6875f0fd21f5c3de85b9097a064449c83ab07d2226a42ec5250b7212f443947d9873e0e9447e47bd90fa06943abc32911d11d4e15c86d9108d1b5e1e780808b731b5c2dc83290322136446a46d7834a21843ab854b081e245c3a9887d12660e7c1d186d68eaf30fc482475391b221dc294890086530ca44828753223a1c3c49947538e3224b2211c61f084517663a987d888c31f5c1f4432986522fc423045b9873e3bda230c91108c221f42dc819109a223da230c53312e60ca625e83291232118442e889088c31ef42ec886088330dec3ab43e9873e0e8403c83e88653136c25e8191073e0e841d188f71222218403c85210b721c3c1f4887d12661f4c194910280431064010846090bb15244878fbb253d1d5e1a9830b0eae3162194c60106511efe09687be8323064448a887110ba255444681a110ed21764388915032221744aa888c90bb21c448a854f121a245c42e490d8a9e21c448b854f10e224542b0852f0a5a2404497890c922f14c42b04871897a1384438891692371a3c593487190e224442dcc39f074a149408085b92385245e0c888910f7b068443e472f8f7a1cbc8808396922b1c3c43849098fbe107a46bc52b073e0e9408085b91841233e87391c090e70e7c1d2891a90e323a40c881a311211f8e3f787e28bb30e7c1d191090a5217620c8c1910a62235a27bd11906e6069a194c7db0831064648b88cf06521e541cf83a5032221c448488730a4613da438c6ed122a21c42958920922b15240b483a50746130c627891483231bb429981a50ac2150c488891911d2148c095837d0321245e38e8911119e152c2b085330a2e0ca443e839f074a13de0808929184106460b483a5074613dc3b581908653233c19489170a96158438e852f0a662434480887710ba24be0808517073e0e948d789298eb21f9c26984628653233c4b985490a2e14b448684c3121e0ca43f8492182d20e941d1854909961c9448ac7f1121d2366295852710d9235e4b988cf89c2137c25e89210f8623642a4890f0fee1dac94f88cf122a235a48dc10108c524561cf88e90ada1a1423381a510f9235e2708910919f137c27089210f86236425e8549121e1fdc3b5929f0652233c48688d70a56238e0d28870919f05a41d283a3189e149447181a510ed0ca62a4890f0fee1dac0b488cf06522e7246cc4bd073e0e9448488d9122e23f6344852308c1236648d85210a4a23f44398373034a236488c87191229248626f89210a922462490c7f1097a243c48c491b897a0e7c1d2846108c61a14080883710e5243e1d283a102561242485c3611fd9241e16a802a9207333438d8ccd0e1a2e4247cc10f131523be10b83310532090c7aa803f004523ae29c81ab08f5239e04e865d018209fc69148e598b2463c64348cf87460e9439241f1871607c2466c613005122f6033883091634a348d34777a4ee1dda08cc03d242e0462242c38b062e07c2240c4850902393a455c995163522765d187111751215e2a687c890ab393c72c84811ca5214642880ff02062812428c9e102022c620ebc25100a2075a007c5ab0bee00a2006c00d001d213e0068a868f8f))) (q (q (ReplayFast.packedGroup 6 0xe423a48c780ba018487146b788a21ada45ac673116904de09b8b24916b231c60a46b78d6e22d260ac20f182a081a676c9ed165202740bb89ec99d7082c96a8f9099c33f941204c6383fe318c1224cdd83fe3ff266ad02d1902335266dc3e318a12f9691d8be498133dac6048242913b155c44e8ba699b3352c6d580e11d89335690b813e99a71bd430b8c8e99a3019402d820e999b34dc699815b02b2344a665c571206528361b18389206204d414f8a0c999306540d44cc781ae06a2662c16f1f31330e85e8244998319cc7ff84b69977320415c4c958aa2448c1e6858b0a1646c464a84ba996f2b4c1968ac88ec3151c3b08c06996b381475a814b1c9132ce388827f15fd32be0bf8c82995b387c6a581491cc932ae2fd865097e315442c588c312ea2fc421e4bd189f62f4486e84b0994f47b4863811c994b091c2d68240992f1434911834a8123008c496809095d7147428d8aea8daf2f9436b9296992b3f341074c8b88a2488c8598028990f2b7c6348621220641da56fc55712050aa63868ade81fb0aa407e4c85852203fc91b4c7187ce0f846a04c698e361c5c5c74c678b0e0f343e44c63806e3ff262bc36919a5313e1e28428985b04347bf4c2b82022eca436c27b13ad158e4368562982f0dc427d84510e062b6c7b94c158b5217ba604c03f1ff5300621787f892eb05bc6ea44078d5219e425840a7880e029c011493f8c7624fc07f897492f70c444bd4bfd9bee12ea5f8c3cf12592f9e14e911496030c441848b008ccf17a43334b01861e2c0258ad027162a1a245884bd189f641ca30bc6290c2e00a2203c40700452f0634484648e670f2c2f383f687bf449c39983df1de52eae09d8301114202422c4c4fb08a616225bfc4510969101e45084069633085c58c4b6d81522cce01c8846964f047401180a3108d2c862288682963702a40e4824496330dbc8b9492d814624b256dc6270d512a1e28c8a8695470a644414a95842e0902543c51b17652a162808bf90bfd2a06537871114e129d638689b094ab1c345384a0d91420d2a4fec9b10e2226ba4f3c241048a169485d49d384e6087c1b3868d11ae155c10f827317ea14dc1b38721143e24a45e18b5d10d62cca494c31923d51c8610f892904e64adc0d2872106ce1a345e884d714ce2d741c081291372146c5da49c58b92011a49ac3990632426a498c013000e0472494c273034a235c5e840ef803203bc84748d78e2e2f4a44dcdab1d8a03746ef4721833e09ca20cc4d7178109ce10f89310a6224d48968721034e24c42a6821f0a6224d42b090eb134e09cc44d91a101ae192c21f866d07de01b2139c931126a087c2a685310ac2269c8758721016e27144f38bb512523dcc19783330832035c32589fd04e510665da831111ae10646148a1e9253087c4988935134e43ac39080b70a9a14c42b089c513ce18044948795062224144e980d7140b192c21f806d234124a61888929120a13944fe841913a62c845d5830d141927f606b864b1f4e10fa4e9c92911ae10641cb8c290f6e274c3c3911e93cf24c449a821f0a9a14c42b0836d0fd61c0c7b984e50d3a1a5c0dc85870bc7178c3364273a53609ca4f0cdb31b42117c6b249c58a9a14c4875890516ee2a544fe8c4506b61d6c3a2878911c62db425c8b7f020240341b687031ee61a7434b86010372161c1199177042a035c56d4419954627145408a750a521062390cb89043e24d449890eb134e1c841408ab08e432e244988935043e43ac41b91030c3218342a685310ac2279c18881a1134e27843ca8471108e024c3908ab118321eec3a288e31741278641b910306221c843428601156230643db8bb51786278459949e78d3e275427249e1813e040c87e49d58d2e06d42c391ef22ee0f1c81b805b0876211c4cac40b0ce9262e18580ff22b90c361868c15248e1d1c1928dc8926b2f4c38c8b889267447410f493192622f422c6c4031f961632498c71b171124be14c82fc925b02a4011492986a60d3c4f3439f89a60e7a491c10302c12486347810318c1246633e80f508ad24563138615005124461e38028921f1a3c081891e8f170e2c3c5489b913629d413d8a94921b15d469649098a2a1a0422b4905920a027c04e89c4920b2a8c04d8a0c92031c4404a48f786220e5a46ec1c70a1d087e10f8bd491b3192c480866c8f1b1bd47d7472186fa299a010c7210ed9001601080048adf00842b7472180421c82391c0210e45087e387888d11ba2e2410f88d90f1a23dc47ec64b187e3e9c42b48f791b222343c688f7043d20ce419814091ef153447b478d843e223446c81a3134e287c1af81670dda24145338ab115ee32341c180c1042a09dc3aa87351e820a3c47e8385062e1e32482c62311df14bc7ef40e980f203a210fcbb511b2223450f88ef134e46ac3af883f070e0d7c295854d0c9619b433586010b4a1bf44808635043e3cdc135806d09721a245e14901924a07ec00b48ef976a269c8d587551e82068c4778a6712022ac2477d1ab0eb61e244778af69203484447ecb5d15ee0e0467848fb8a461a4407e48f78c96475433688bd10ad23d610a8277046523c679c80e491df09dc10a835c91db0274474c4d1182d238e03c80ea91bb22340d28b8891b718e440848d98e162f4a462cd1d01c914461c69031118a184428883492359) (ReplayFast.packedGroup 6 0x12ec801858888f30d8c346904d1eb210cc21c855103fe0c6423c821b0b2619446819133182e20dc433447980b60d8c8cf819f18c50866054805500b6321c1b1868d087215442ab91950102067c01b81c919e200e44948cc9048a084c8a085cf043218840c385b524c611e425e82898e1a2cfc5b48a2715fe30f48a2829106fe059c1ab84f30eb908662ab8551015210e4643836300aa46540cf8cc92282173c02d80810392086c32841c1813a03fc6b240558152321c1b1868d1a6e10cc2ab8055073a47ac410833b067e0e2426686f1194e320a0c3c8210872061c2748451252d01560548c8706c610e402a83fb0b8e080410d85ed0ca101560548c8706c61a348568439044611fc2ab82190402070433185e90b0e091422890411042015494b84e9000611643cb8d351a9e35041448fd10e751e5e03c8c510e03384c0a48e5a8383086410085c7190e02a41b1868d215a10e4111847f0bde000c2c78d010b4a169c049904104861c044108341222a07043b8ca810e72231457d41c180aa159c01281c10eda3f3c14487398e2e1c3403c8ba48513351c66b8d30843302a464383630d1a42b469b84390aa2155c10581cb043219bc2c38399104208e433f91408433155c8268187887215447ac8821228103ce2748a348153155c6438363015247ac2a8839304461a340798c81030e194c3238f91043217b4100820503520e640ce800308ee135c51a84e908b21f640228c510ee24a943cb82890e7234c41288d0c8e73037c6254477894e091e26b8a348433321c1b1868d015203cc0c38c810cde0864123421b843641720c3c0f3190e02a42ab836323d6061c2e38201203a171c23b8242830f086464083630d1a061c123c23f19d508666408551241e00dc2058b3b0101061e90c8c8106c624a434691eb1a6e323c0c381a907324134506829f007e42cc8d8820a830f00dc66e40f38152321c2ab80f3030e198c10c418786c6091c122833b0392061a10cc0f3190e194c1b18557015247ac2a8822301b606a41cc81f903fe08640ce80031132135c44d84e908b2363c4be8d5b1bc237746ed900b07ae1ce244cc4a709ae226a411c09d1b4103ce2ab8c8706c602a48f580f30b8e080412084778436194210cc36303fe01fc120833b030f2eac0d440f3990e02a42ab8363125247ac11180db03f207fc12280030b26189c826884f105e1c0c35484591b4502a60798647190e0e940cf85511a6e0d8c346821914aa02a42f685e90cc617fc647845108ee071c100839d030e05fc1bb8515085e22044118557228212c409084bd1371220628e851b177d11de1b1868d08a2323c0cf8a550126154486682ff0632061c0bf8515085e1144001847710471ab433b847b096d11de2a38557228212c409084bd08ee2bac573855b1da2498223bc0c1118a1d844408de31bb601e428d8822815303cc10c80a9047e19ba054cc87033e03cc1d2821906c61a3432385511a6e2d8418c866f0a0208ec37a8451118611dc22880a917e2004c90f80810c6e137444c4bf18aa224b48d183cf0975230e5b08319041619cc7c88399002601a467944778cfe222210ccc8701e634dc10c866301b6080c1224219833e0e9452a83630d1a191c337850101b608640e381ff073a0ce423b86ad118603046ec86e71bc1230e2a38cb68433036c8278363048208241a0831908ee1ab433b82410432088c0018db3096f151c92a84d70ec232da23bc6f5164218dc29c86f1031211c446140f3990e067c69b80f30b8e194437b85f50812440c378823797e22a02079d04d201e321c0cf85511a6e0d8c3468f59096e02a46e18593191e2a042a38477038e08dc5f8844b0a721bc407985fb1956230c0ff84dd192903ce826900f0aa2112c29c85fb236203cc1074bf1a4aa35fc26788078ec22bea079c55106c6061c1cc8bf10696325c600922f01e612ea23bc593191e413464383630d1a3d64807819f0aa2433412182ff0632086c3528651030e05fc1e692d500e22fc46fb84bd097604848ed816308ee1d3c92a88070ab5370e1b1868d033e15443798837220614fc11f88f3109e082410583190d522fc46fb84dd23b612ea25bc55101b641341b1868d1eb2403c0cf904f1b8620dc8818847109e37140e386a908e212da6e2c847106e0904104833b051a429425b4dc3a01e0d8c2c98cc3048e07fc96148c5980e03044624afb8e1a1c5c57d4db388b2112c47583cf1b47363c4be8ddd1bb649046f0497d81ba360c6d28da11b5a0f5c4be4d8f9d8e3afc9208ec29b030f1425d4d7f8e1a1c5c5e544b7896e12c4816844b0b110fa615292ca83d707ac1f480490695164640c81eb0b21302610b8363181135f640c81e3014d34de01382bb1a6718048464d238aa20e1c10b8363192e145469680d50866034469180169a5b15447c088190c9e428c84b84ba9a47487469143e9853607b41f44d239f1a475c25d4d1d97662cbc44b8a1c9a271a3c52e4d038de614dc83648a78a3e229a5d5d031026a1fd42058baa9a0316949024cff9bb203746ca4cf98aea3d722b2cdd91d66037c69d42cd84a20b342b281d699e307248c24b259042325c678454189ba150245ac8b5164a450267bce7f035133ce1a58cf1a2e212ea60ac1c70cae3d4a592c98d041e172460a48c788962c94463808099df2efc44b8b3e964b)) (q (ReplayFast.packedGroup 6 0x2ff23fec36d036a1c0a3ecc3810fb11f966228a9a8fb3135c43b479783560e823b8c69d0d2e1d762c3858a8eaf1c5c56e47318aae1cc483747438a7e1bcc22581ab043606443ab83a08e7702844ad473982022c42398c0550e3616e439844d589aa1944471473180aa31a438d8a9b0afe155c56f84d7035e027c88186010ca203ac471807124a62dca328c51b0e861d143ed8809083a13c42ad464d900a44ac404463d8c522b741428a728c5309fc13b8a968b734a4457045b1850e25ac1408a768b273c2c79183d71df914d623b863c899b19d442341cf839e010401f884688ef00dc59942d58aa2340c86a4239a01e213a10cc20920be083a02ac0550472321c2ab8363070e0e743259175002e08640d441eb842e07aa123c0271a664ad202acc870472091c5fb805514e9091e1238c870aae4192127c5cb0961091e643823900aa155c12381a9074a29d2123cc8706c61a3402a8557190e08e40cf811b09ae24fc53a8621184a2f142748e05182e154c0c58acd1c5612c425a8673104237f443a8dc08473015411bc717135d086e37b916282771fa42f740af8b86241a02acc8706c6015449283870aae02bc09d81a90b720866605821703e6078c54a8c73125a4874280413b80aa45d4057c13b190e01544928387042e0d8c2ab921b0432035c0d48ff3015e2a540168cc501a108661b1821724363d7c1c38f81103235f42e981f3243a086c01441c1a14230ea09dc0550276035c6438d37124a0d8c2ab868d063206a458c813506c6085c1c38c9701ae1bcc29f8883086e348a09dcc8700aa34dc4928387042e0d8c5b88319192e04ec1e281c11a5a0ba41a541c1990e015440c89250632085c5b88f810c9a174c0cf813510fa1c5c16a413b990e0d8c02a8819124a07cc54a8c731a6e085c5b883870632325c0f181f91f02155c09d81a9019e24b490e8731048e23ac274413b990e015440c892503f20d8c0f98217152a07ec5b88d37033e1dbc90c8477105e0ba41ef89350e06445a09ac7170e1a2f6a053c623178901560538c8706c61a3402a8557026a04ec91d888f03520d8c7f980af194e0c649618f5282770f14430855106c61a3449c8389033e24a4410888f023618dc09d81c109763d64826846f0c4648542b341c182da0f1443084531916159c2e3818780fe0fea09dc629039617ac2d84135814e321c02a85570276427c09a8cf68277029c02a8551190e0d8c3468557027648ec8ca88b5063246548f690c70aa22f740d48ff3015e329c127802d094504ee02a89390e72029c64383630d1a155c0b6819f01a624a409a813b19a60f343f2413b89ae100c2a88c8706c6155c29a84e924be0a24109921b0102352a09ac19f1992154421c81352282173c6694135880615445ee853506c61a340c340a7814e155c02a81a90a7a02bc7c940a78aae321c02a84030aa20d8c346893902da0e240cf819d125204d409d84d7014e486c10983490a6a497c14440558aae07040d48c8706c6015418c92c30999015602a8219218a086464383630d1a155c0e081a91a6e08e491d8551111e08dc379853f106e305c56681908473086402a91048433070464383630d1a155c0d48239074a220426b82188473321c1b1868d0aae07040d48d370e761bcc88188370b2648ec86391ed232a154484a88b5073224d411c823b049d164e2ab8055038206a43288b6d0b251cee5408881113a135440346518aae321c02a83630d1a07040d480db01261dc48818627047e10fc1e686730ff916f62de83c3214245422c9d1bf010107060e08c8706c60e241ce80550b2608143364593990e067c2ab836312521a342c9819503820e242a98055218a194493184d70512084c1b189290d1a34dc64b839d044619b433582010bca090400185012082486437a8935069645c459284b5208a11643cb8d530d8e3552328cbf5184a2fdc27d84e9159a12d22c9cc870712154c0ce81c106c60e7402a866d087e081423b424f8482228403380652282082c2e48d010bdd0706643819f049e0e2402a85932062033490780d306c60e742ab892903fe09041a081c100fe223c2b3811b2229070664383630aae24a404080390e2e28945de81c11679164e2ab8cc918ea102c9078899087d0b565128bcd16ce21ac59e424f990e01541c4819f0b2606540698c8700aa0d8c1c4839d0aa634dc11185570d1a24a439d865105aa080412783df0e2e2e9a127c431049e340c39c8d348e771a341e2919d111e313c79b8a292506142c93684bd03222b341fd87030bd606ec81d828885ab000c34685570ca21cec1279141131a082c9278f60849f135c3ae84310ce6129468192630e720a246598d251aa234c46aa824f05aa2b3a3aec4291a9610c468187388e77112c22c8d35193a1ce46818537081210c40c887130b92363a328c55709d2135c6608f1b1d8a3a9c32d825315f9164e2a9819d08ee10fa2a0c71714dd12de2f4802885cf17d42e382e688f316ac164421994aa151c3b0855b10063d04054cfc315a5015669b80a9086610e42a88c8706c6155c346805500b6086403f84790c8e17b433786210a021bd422885150a8247b409f8fc92006223c25d8f530d5a12dc52a45898e1a2efa2a0c551033e1504559447980b60d8c3468433087215448268f5908f20e748f5882106760cfc1c484cd0de2) (q (ReplayFast.packedGroup 6 0x12820e9c6b30925060e2628c0481e70bfc0e940e78d66292a054c12d0256292a000c0a9000215fa054c0a900022c42054c0a90002015455484d70e1a2efc1b391b505fe039c0cf87d9142a2ecc1ad91b325a5039e05480010e1a2efc26b80550aae06a452d88372206151c306861901e6156c0738a8681e7200c7a08fc3116e2d3a073c7bd039e0872000c0e7000231a2073c7a100aa00040c5816d046e04d4328809f01e61c5c07340f386ce340c29b8409222615ec38940e78a362b745e6895b0305000605487a10002155c0d78f4701ae0e3c0b6890320de135c41b91030a7e16ac30680e708161fd423b8649023e03ca000c7a101521dbc0908f470c96035c02a8653071e062c1268557033e3e1c8d080b706660e7417f890b09ae26fc3ec84e91b7635742b488250e7e00040fc8d0e937f135c51889d314ea445c62290bf24c1248e1818922926f0c241aa8291020647623ecc16d0a6e086c49b91a08f67010410547a18aae06b43ec854101521f6402a851b0aae29541b381a9236a440c41b82ff0c02186430686851466254c04f84d70d1a0c645258a3f039e0a441aa821d14be040c15587a10f461f7c3d991ce93670c648da47d98aae1f640d646498c924482443c71b15351c462ab87108fb3221c4d9851b0fb22aca4d9ced70269221e4d980a90a8e015428d8557137e0d9c0d491b5220620dc30086190c1a275404f8a2f0632073c10e84d70ab6200c4028f410fb61f0c7e1841d16ae221c586421d870e047c49b86490bca082c136826b00b640dc10e81ab108d28be2ab8a23916e06a24eac5570352151c02a851b09ae156c4018f411f8622dc54849bf8a363f7445b87d914e526ce2ab81ad0152146c2a38a7506ce46d426b855b10063d047e1831713052636517860b14d9251e1c58fec926f079443e4921926e02844a349139276027c4df45e38c92178a471c1e11d1e2dc2456c53f220615ec3fe41eb805a07aa453cb8718262dca44cc71b149d1f963f28a02910f13d449044cf8a8e133a398c5ed18d9049e1b391b5024e1884100866e888b31646228a8881cf1bcc2a882d51f9614543fe8587079a1112054c0e715da146c07387310ab20d9c02a896d09ae29e444389db033e28dc2a3855b10063d0434680a8910f027c1b38c4505121d6c3a38af50fbe201429b855b1ee613c486b48818e2e2bf22acc70d15fd039e073851b00aa2aa439888a704ee22640cf888106ce145c3818a87089615642758a5b110e22ec049807100f2211c3468b9308e22f9468748a78a36268244cc51b0a3e2852440c88101cd0a2604e81838202229c0bb84f109de1d6c3ac87df0fce060a124c6091445060e20e89b308c9039e02a80e7155226840c1873109ae085413b876114b6067c50a912906421d643a386010fce201488992bd0ab614dc34284ef176630ac23240e785121cc40c180e700aa241c3288249115a2b2c3aec19f0a81092610a82490a820e24574835b064249fc30080bd09ae444c60191e30a6e2acc0908bcd06124b4a328c71715750a2611b80e78e62060c1448899013e09dc456855711c6067c881883709ae180432884d501d6039c5288071017a1d742f692b11d89238e398818311320a2413b8055016e244a461c7c7100d22663988183051222644a2819f12a60e0c88186190c021cc40cf92a112a620dc29f816b06ce1bcc26b855b1372200c402812102523d043ed87c31306064c05e88e3108e024c823841d1186100416a48e38aa220dc34291030c321834300853f02d61bcc02a80fb0eba26946098c611332111c1e289d50a2a201c899856291330284622875b0eb21d1c3ef87e7100a135c2ad84f109de10743009113257a14dc34289a502023182144c05512ca0d9c26b876114660e240cf89cb12161a34548839d06322a2462c886b18ba1d6c55784f10fbe14dc86c41838b1201543988557030627f4483828915021c44471898d1132067c51248e3842a2ba4190860b17b51c4655e889915750a264568abd0e222aea0c1c731164a015453a8a3114aa09dc10a8b33030608b60cf89d28307027c0b9835b188a1d6c3a2878911c603ac11684d7222e01c40de82890632060a599cc03033e02f441689d2964b015453a88ad14612c4638b8bbc95f71a345a74aeb91722d3a56eca25033e29ba565c71714492ace38b8b6694ef1c5c59e49b38c0226ca0eacc45014207521d1c54714e60e8c4e94a738e1a2da2518c70d157928363868b3e93a71c3451344cf899e3102045c08b1e6e3ed24d9c685257926360cf8a268b7b027c4d942558b7a09546e982531b9925f63028609146104de09e81370b0125ae37986f1081614dc0b5821b079a0f3c3cbc11f0f2d256e2678bcc921f0c3c61b490b92c225140508964920f09dc13f8aba8b7b3b2c75682511bc9013602685bc8123228404848678622243a006c4dd001900c62d180308c7b142c43345b18b6218f2314c27b0c5108e682682388ccf187433346f182d61bc2480c357190923161b490fa91870e1448548b58dea2b2a176c2ed21452266329890090ef01544e9486f842e2dc22cfc38b10dd00ce2cf803290eb0c6431b486789fa11d2250c4c5094115e611f857886430d6c190464586e619123aec6950d361d723a1c6f302da1bc42058551027a300c06987429013023c11048078aa2) (ReplayFast.packedGroup 6 0x28bc56f490794861f22446c6b316d120b61b6893922321942190c321072d147e13b89c686430c841b689390e0e446430082370823194448389c6864329d42ab832110ee2234518827722621d6c3a2809b0a3e20b407580bd00f231fc88b4321880629b45188215226209dc19087590e9e18042ab890306c241c43868bcf020222fc2084a6d8aae4194481400d801a223a521c647080622d4520c1b720e128de5da86b3169d28be634836d22320e5a4f1c037203527568978396938f0854190490d921a115a4dfc9951a9526e61988f7c932b31c42c449719a9a49641ed8d4692b701ac0a0494b8292388a48dc5cf005120a600381168e47040429291908d271c8c414869291c70cc464441d586b60752453cfc3065a4b443b186cb114d23560948309076910662658418914f1e7448046878e9613b434348998a2a12ac35546b586221ad213ac30b1ea209d2443c38b11c5073e1b9853f2216073a082d0c321ce041243dc4490982246a412c449178120162908f4c90070c5416247e58b8e04ea3dec8bd088119d630e866e8c9b1a2437e46278d2e06e22f1c1b91ee515fe2b68c330b560d9c29886f3070e085c123801f122a183c0f2801682131a5c084816b0de615fc22b84090a29165626f914c8b230dc431385a70da9162677c8f1707c635322bfc16b0de606d434b8109078e179c22b83fb0a2a01f44ca4479842e0e2c551434199860d0423c455b90de2c64068446386d2118a210c42118b111162228c588a3704b40958a428a234a248fd814089ab13544f181031415135607f8101163d124e04d8232872f059c1cb851102ce15fc0b38a5b09aa00045da851b16521fac249451b82ce13541cb8001176a296c1b9813115f514460cf857e89ab059c2c44397872e059c26a85110afd0e8e1d187548a2313140b380010aae162450a87eb09c630ac45c86bf169e04b43598e6f1c56051405d44d5872e059c2bf816709a913c630088f489ab162450a83671652451407f87590e9e22fc57d44a192fe026c54644939766217c575444581fe0c3c4e343978002059c5da427586160d3c1cb426f86a20dec13a41678e36059a0c1c30b186d059e0b3818318d1059e137819f02cd0e8e3f790fe82cf00040c183a302ce146c46b86511596151424941678002060c2508717074621dc2a2851b0ab6200c40287470f862b2c62c8167088a29da250c183026909be0c1826f0942000409a8721220620dc2d5863107464a9c28d855b10063d042a08b9d031e0ddc1c180bd0b2a2202250c183026a09bc00083a3254e146c3908c690ab6200c7a085410de62e740c78fc3070602f45598591110109be0008183074609ba222c7eb1799108607f89c68747131446b426fa54e235c2a0851b0256156c4dc8805063a1d1c565889f046d062633a818883a704b40958a40830709bc00083a303a6060c0cf9135110e135c88186190c0220dc29f816b0a36155c837809f0ab620143ed841d080215547e581b90b0e0a242dc84d50c9a0f1c5b9428983ca468210ec4570032004c94484cc83070004953826f03a6087444c826f00022e2426b83a303a6440c306883703062c5c3f581b5025620dc34291030c02146c2ad89b9100a0e0c3ed87c315c2178c45341838a360c3c1448b87020610848be8182851320dc881860d0a36047c095855b1372200c1c18f4115c2063c05e8648843b000495383a32206183441b83730a36155c39084c5043a1fac0da84e30512156c4018f4106321a342f291b50d7e12844128eb704ee28da144c7eb0e42254c4d2885f1172260a10ec00107460dcc8818721098a4a9c30c88370a36155c2ad88050f86087427186a90cee1a340a19273161a10845ab421d80020e8c39084c50a364a9c2ad88030f4e3d048818619039e0dcc346821d104a28fc51b87bd14950876881860d043a20da0e9c00104de0e8c28d82890a8a13140e992bf0fc9074e00083a30aae0d9c4948545098a242c1b3851b088a27b42ad8803100a1fbc3ed87c30842287429b868d222627d430081d2888b13142a2851b257e1112144c51b17122ac450f80a1188a135c4d3875b0e8e0a243ef88051786156c29b84f121ae444a250ca33155e217c54843a38aae28c44818871098a0e8c2a2819f0a36274c249d2bf18890e8e2ab8903146221c495383a306ca295409584c50a3626e41c084118d1a29ca1d1ca550aae240c20888b90745104626289d318ba283218fc333073909be1378877063e307c29b8c250d0a1884881841114062e1c08084a08823155c18f8c1f0a6e135c61286850c42440c832851b0a8a156c40287470a2234742498cec863f146c00085571206087c53a819f0a8a13142ad8803100a1e9c3a389d3082222e418f426f84de18848818fdc84df0004137483b860621ea412cfc324d62e72137d2a70a36155c4818a550e1a2f54262826f0e1a29545ea812b098a2092137c387042e192c13780bd1076156a412c51b0ab20e0c4dc45b1825a292213cc5b104f11f6618a91a68f7b04b435988d48f430c4c81f41d3883a04b40e9473f825a04ac4a54323861e25c20b3c167089247040bb81010645108634784208a2325e48a2894488c7071c54a40cd984614e4288819501a603342b381ab21d10c7e44f91ab063a0c7c4608b68882346ac677432388c60c8c20844938206)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc05941eb8c02187401381ea8d93488443781e1042e021464092191ff6483c36481c90e6e169410548c1842e48c47aa44c386760bda11ec5490256130c3e8823d0d9a2f7a448c5a50e6d222e37a86f70051220603083d08453311c11382291af110c621887f890ef21dc51d8689147921de3458d128b1326fc4a692810b1121a60008b130d1e2e023d4ccf504dd1e360008ba28ebb0dbc450892d04811cce29f809580020252397c70f167d1c6e3258be28e2f1b6c79847078e1e1c2c5c746f197221c645ed46518a9a145204acc1f0129184e087906e8ab3000459c410f8002043a2abc00111f115565d786070c0a2a820f7c00103dd151e00089aa898313042aa453b8002025226bc67908ad133e03e820a898b100c8214411862e2a3a1cbc36f02d60e5a0f5c21707161e3427f81ea872f033c0f6c64b03d7085c1c5878d1ec607b40f5850104850b4e18782d2856f040c07f8a1c851f1bc4390425b81e2047209ac1d304e500363478b548003003400081350e362c5a09ac00d026a000453b413594da003450680018002155c09a8934846f0c2c397413580020a3c565875d00020a3c565825b026a0d9c8da868d05fe2acc43484cf02520e043b2874f0f5200045598291026a0e5c11b8717179a23048c486130e422e9c26e8732851f000409a8367072e14ec3818685228a1d643cf89010d1a2aca12dc001026a0e5c1b3823711020adc565875d000204d41b38237072e0adc56589390ca209dc10a83550e0e180460380c107061d8c3b387650f0e1e743c7874f0466096c04981d1108e03ec2a38001026a0d9c1cb853b0e061a1449c865106aa0c3c26b82ab25a205841478ab302420e1418b82f2856f000438389390c021042000c00113aa156202ac9c1152500062ab8903000201542ac819f116e29542678a72800300042ab8397056e43d40d640018ab20adc29c84c5043e112c43b8000898b29d423f855906ca0adc1c3839d098a192c33690c50aae445c2738079040a352a43bc88b0c963ecc201866d0c02186c8cd8027109a10da2acc397056e155c87a81a8856f0adc1cb8557223a240a15bc2b7072d147e2dc8a1e856f4adc28f82b70ab1147e73f851e856f27f428f8365256e1a340cf8a3114aa29cc13b81690706301c06082910ec60adc60e923b025231222a2d1790571147e95b89fd0542155c4e98559112229540b680ff0a8a087c43b8553146209dc28f86010cd619bc52185ed09ae046c2748e049123224460349fd872e29d42ab912f256e06ba4fdc05d02811516262854518b921c6065887081d317a407449ef8cd6169433649c786624aa24d9c695037126b68da833316e11ce64128738932b1acc5a1482581fe040c4fd45b98d6627d21bfcae106fe2d0a2aac5231049141694785b889fb141427e441b8aaa106a4acc525236d253625e8994826f0e3409b493598d24782416c37d1059244e1b391b491af151c5db447982de11e2154c2a915850a7e07b829e913b0e6c49a41918aa20642186c3530619158e27c8bd089fb13f42b140ef82de03ba20dc16d0835007e37a801e91331ddc0014871922627ba400c8011b1608a44d648019d2e200476946a58b561a92309c3732206184c389482d87062b823fac61f0cd51d8605089588e23032411c8df68e1b242c4d0465d9dd2089c75946578a7e440c30687fc8b7b16f44a68a2c8a833b7c250c48f1ddd032e04e84a0801b155c06581ad054208b40064519889e30b2264c35b25a5032e1cb82a1001a032c2ab915f045a240a167c5e70bd600a2065c0cb18d106660b68bac819704d41cb82a1001a1dbc1b0816d0de614ec38180cb08fe1fac0cc91de84bb07348fe86568197032c12e85190542003412e90f5000109761cb88d7026a0a8400680d70a761bcc2a982a1001a0e3c0b691e308062262116c3611365032e150800d0aae09cc00081af071e132485880cb23a21fd20b3cc791a4d00364e388b9001a0aa411689c702ce0e0c5ce87670f1e11fc0a1825d0d7e29cc1c1855714ea030418c90651462085413b825b03a20b3a12ec22d001a11fc0a182a9138e059c09584c50aae1fac2718a6d072e20b411b82771c91059e52a8397256e1502006c167001a097428cca6d10e1097646b800d801a2a1a074c61b0cdd01563868bce801b059c154822d04ba000495b805505520e0c2a38519001a28c453a911704ee0304074451980024adc28c8a748a3b100c2a887108a33000495b865d0a3a14645e747118f9220441e681b71055197626b87608a7b09dc810425d80aa00041c185470a7a27f432e80c10e221d9c10a82770f1e097431c886101d2227229ec0010aae06a429e83830a8e20b411b9113106e09dc32e80c10c2606d43b3878f204218e420183cd23352a1e0b3822d0a82000495b822d14a9059e5438167151a2a1c38d8b76951b0004543cc6922be2b7a3abc27d234d0aa63ab82a90e1a1c5c5638a6d15891d5e154871b157d0aa61548a8d11010aa63ab839722be1c6c154422d845a2a1c44047578e361d5a543c22d150e2a361cb92b70ab12a1e116871b15c10a7e340829e95034794103422d845a29dc116871b141a29b458b49e58d12279253cc20f009e3f32536d2b7072d28be104804f24790e8e1d191c086431acc4c1422d8642271c1b08397045a44640cf8aca938f) (ReplayFast.packedGroup 6 0xa1c13d8afc87130e2413f8bbd11da27fa25bc9af0e322642211c7ab1ece2b544cc4137a50604da16fc5e5096d04de09b816d0696022c2a981a30846157c21f843b032a142c0c8867f0bfa0b7c33345fd82da0d2c0458423087e06542af85530876142c0c8867f09b6137c0d081a3026e17f411886678d7a1724309c66d0de117f621f80d3023617f48b8800b0102320a2fec67f0aa63cdc35c802913de1bc2211c43f032a10a21c4c9cf15b223b456b41bb9db63b7c1ec8d3a826f04dc045816d069617f411885310aa610fc21d8f370f9e0654285869d05660ad40c891d70376082209bc08b0a6205b41a58553026e10ec3818f73003e003a180c0b702362c0418d8e011b0a08d649f896109a9086e3818f73003e2b6a09bc553011604dc29891330e0504de26d824b2316438a045c13702da223c681840b071225ac3a183730de614e410d84230a8e184c2a9853b106e307c38986950d36191c2c580d301ae022c0cd81ab0696211c9449094826f151c29d888f046a04dc16a8f47078a0e2429f86f302da065424e910508160c0423b83fb05ce440a09bc5470a7608d41e2914f100e151c1c4853b111e08d47a3853f06e61bcc309855302da11dc2b3845312ea06442048433106e2b3433b838d026e1aa433380ee900f0e2411a83c5111e14fc1b988070f8e441216ac3c50cb108d61c4888f0a7e151c0cf853b0aae184c2a9816d09d221943c68837220601e489985730c32191416a8235210204f429a831b1a79223e1c4819f1205108e2018389033e151c29d842312050e262a3861307122724601813d017a27f4520888f113e22d429d489f86be291c4558a3d00f2227c04e88f0948f480c3ac874f0f1a03fc1694a418c26156418789c9071227f407f8613023606bc37c8aa50c6e0c5c70849c993fa27241c48a75145b480c510c7590f3e1a2c4804a118c36319c0db48b58806154c0b688b514861f241e68a409393184c2ac49c3820228ea1c4c547071214ec0d792b712990e264d585470a76184c1c48558935318845fb8a3b11da2f144554753842608547c382a8871327f44d4894d081e151c05b8357113e1d643a7875b0e8a02746c480ff0a8e0e243b781af12263d1c09082ff02ba01e43c643898a8e06bc1c4836723d60bfc3a981211992057403880da8ea7151c3099031017a039403c8707111e4032383c70704ee1d4a4d4c9a9242206ba4d4c1af0a8e27f43098553129a0d8c1ab889f0eb21e7c5fb8bf5184a47ac27d8685159a0bfc4808a7311da0ed453b81211b01184e3098361033e24a2466c719135d0da631288cc86830da4122834104811b8618a86e092e3394469d81511dc90f9e4b8925907ce0f74783448189023b8a4cbc5310b210f261e783c909c926560958b88931b146c0948a5293170c3c92547e38fc643fa4bec3531315257e59e81031431235e22584530239206618b82f68fa322e459e47cf8a622f5a3d5c99715ca09ec5b747a78c2248240114797932a2e223c0c71916e51da61a98be0898303ec26046b187061f42356cabb0e162af20bec35b02fa08ca11cc4030a9a08e2320c7c312b108e642082390881181e6b58d9902b236e22b5c5712115150e2a18df31caa055469445438a86383c0a48d3e8a87053c0a58d1a82cf150c0b3815b02b234422a1cd211ca6055c6f544a39216026c50a43a19386181c50942d992fa28b43038a5885af263452b424993920924508428f92ba30cc4cd895f0c1226a20edc16f03b60342117c12b025a291a0edc0070093077c0248347066a009c300856a83a30d1401682c2817f0cb42a486f3051e102c46b853f02d6086c181812907020a442a380bf03a20b5c3d58769031a030449a81e303ca1e5a05fc32d02d61bcc46b84a30a920a3c29f821b12d6112c2a1830302520e041488547033e02fc3c684dd028e223c51086ad23460b6408587ab07421da434a811f031a3d648fa40bf9356102c181812907020a448c4874b1e821e9c0c6822f05ae02f406080bf0d5a1ac40ed893509761e0440c902d0f9e230405a83c3013e3692196c3030252151c7e1832d0eca1ab43a78ab7158649840f78a6b089619043c64ac38da20cb255bc4d31881288629f853b012a17b40e7820a906b0c0c1488691106922ee13f88ba8aaf0c44187855714412ad61ec8ea4956710e43364ab180f20d6c64c400180023d22552c001178d22ae00088aa94c300045304aa38002490a54ec001185d2a3e0008b58935300044d4499b8002266a38fc0010e3d27c600089f0951b00045844a8780022d3253bc001168929d60008b6294e700045a84a6d80022e02535c001179129160008a4492a300044a84a5580022de251ec001164528ee0008b2a946300045984a2180022c4a50bc001166d257e000895e941f000455a4a0d80022a924fec001144127a60008a0e93ab00044f449d38002285a4a0c001128127060008b8a937f000453549ab80022eea4a6c00117b124d60008af89183000455b475380022b8a383c001153911d622584748d9310fc02d875280d701ac02e83fa83d707ac91086c9118221bc1b787068c3b1c3c51341ed8c3a48ca0f5c86f010a07ac0b5836f03da07ac45b86f083d721bc0f5870786c623e2378c7070de123e606b81a68e6f021490746c98c9648820f5c86f010a085c36481eb0486)) (q (ReplayFast.packedGroup 6 0xa441098a0906ae0a843ac879f0f1a0c14435837b02f21cd45cc437b86a22d243c687590f3e1d3c1098a090a5a03fc48088bf0d0a15b43be8b9e86a3084c5048a21169109be90c92268427084c137432b82c213bc8e9874c84df07545b94213834a1e320eac719042607543c68ae7174e26641bd827b04de28241c490eb153e457c04d897d163909be1098ba7225e0e22109c9990426282418881d515ce2e4c3878ba9073e2a7c1a8809f04de1eec3c484f12205084e4cc8b9306a644243a387b704260dec279421395ce07561c984a30e1e2ea40ba878d062213dc5c9871d17361bcc0ea837d0316108c1a883931332069c140809f183205ac1b9883722061ed43db85ab0c023d043c3879d0466084c195864b10ce2c744a386971692162c094915a89ef1c3c5d481d503161c6427b8ba689471e045d341d587121e34528842313320a0429881a114121c645d3831109462c741b68f730c0207548af8b9283ab30a419381d489470a040ba878d061a128a211ca9f0726108c1cfc5170f19098627784eb020609841cf469b8d361b7436387168d371a6c79a86d11e5d1a6e36786e51e65190632086c70db638ba320ce2d0d9e38ca249c287013a2ef20bcc1a510a1035e3b780d70c964a4c21f41758c822dcc1c48ba10e0e28243208b730ea60d4c249817902ea2e4c49c899901362a7a249c763163a1d4c3c6853106a60c443ad87590e8e1e243cf87b713321a6c1938325123e1a1437587030c020dc454f828109251a6e34d878c8ec71d4c3c6853106a60db43f5870317361a14292919123811d4e07f810117361fac58e46418e0e28245d084cb0f1a190458e80ff06ae0c3c3998a510256492c4878c7b064a1d345d4879d0e6b32842b6473383461e32320c78d0c821c7e0d18a508c8326643838a09174204ac2a4878d045a2b9c74487630e8e1c7c5d4856d0fd61a143208b9a8e3f08b457383830632323495c8a9f01f62372383c78d0e0e06945b9470787122e843c681a114a20df4188929f1e821ed44cc869b98322a7c28bd0eb0a2d199e27d92c48b7b16f4490894e8c73345c70983e51c4115a64b08a0b01362a8227bd2b709ed000600089c313a909c682782708a7b440c95e8fd9035d145e38c8ba689e709ec47b44a38e3a2e6a1d2c9fd14ea151c087853b0ca602fc516855886ab0c5c05f432d86c21e82169d2011eb623ea141c667167902fe05f906f017e0b4c4e08289035a0a0c53a42d3929a02fc0d787330553270414088c08513043c2ac4283811609cc0f787be820b023c1a540cb92c2128c50640bf929a02fc065810f12a2067c1b3892881971eac0658105074a151c4fe8bf50a2e309434292b7024e26a451e41279ed22402082c7ab01960e945fa851717ee309434292b7017e151c5228a87151a27c4539889701fe1d643f38f4d01162a3a065c0cb017e26fc0cf89fc819705cc0d487ab0a8e049c54692b7150e225c3ac87e70e9e03fc0658173016e022c54781050d0a256453985370d361a5488986bf03de06e42c38d9105a60a248628706820b0d9c3818537020a29ca093c8c10f56151c09392b7147a31143ac874f06ce0a0c0808a3b0a6e444c38186010c1a047c1448753055209dc0ea4283917e022c518412786b61eac95b8173094602dc1b3839305220c0c07f81750eb21e7c1558685257a1c0c29b811b1abe09dc38f8843103a15a46b69055050502fe3d58783129a062c29e8127070e244c0d482ff14ea151c460810f0ab20cb4148835509e605a405f879b126e29aa29ec5470a7a04a453a453d94ea0e0429e8735031914f61848381021e4adc3b187670eca1d1c3c7874f231226ac49a87350ab21e3444b90c513fa18e41d2853d11811cd62a380c1126905a61c081690e6a084c5dc47ab8a7626ba3c9c31718351d0e10890f7040d146e4c6851b16951c563858a708e1b2d7c13546a98d1e286a2bac5750e29199e345868f1795194644587b0845308a48aa45d79642487c0a045938a5e100c32844a38946266c05089408947027c04d89e88853088c251870c86f31bcc37843498b7e1e4a09bc137087d066e2698b9a826f066c09b404d9d463bcc0268d40802b32d400a8de902a6380209bc08b0342068c1a4813706660cc442b816d087e035c0ca842909be1aa42c985d706da220c08d80b706f235c46d28d6510a201e46838da10296365410283d71b590de64b083788b27199c2c9405592c2015404d89f88b271bc421187ff0b25199e199833106da220c08d80b70cce359439cc739104a277a333c9610cce27da354c33306621d0c4c2893d1312261c35488e911061cea3a1c3330662175c1b68883023624fc05b870d1ac91aa64c885d78bae108a333ca93161e2dd44fc830f15610de6594850517662aa41868a148693022c2a984db10ba438a161cb3d01fe257a0c8c319058504de42e81370692022c42b855302da068c81881a1145210ec214850b03220de42e484fd0de219ac38e84df0c02108c2c985d78e1e2f3c4d88bbf11da289a2c9c5931402263c5bd88ed1709164e93a8b8724ae280a211cb7307131c3c5d443798cda0d24514816d0aa610ec2858191011610a426f871d0ede3cdc06981a310ae1bc402385d70d72086417f838908461e045a38a0716de2e5c1bc88de871312dc2c988d30cb617f41c48b828bfb) (ReplayFast.packedGroup 6 0x14de2829270860b0c6418244fd8aa228420c8c3610321134628984fc899b14dc2a9434980a20d22256c66311210dfe956837e885312543fe43d1895a24620e8c33703a10f063e7837a821312540844275869e09d21d6c317113903f61ac80fc861b0a04186432391162112171c70f177d0b663878afe85af1c3c55e428d802620a2136c5230a56274a0adc15b12e10986268817484b303fc1c0812904b213ac4534259861e049c21086cb11c9087659e8b6b152d086e7b988e10dd507761399113043d076610b8363070e0d2a0dac86d13fd01e603c817482cf0b6416b415388aa183a0a8c15302a104e609c8eb282b333340ac8139827234ea0acc15901c248920accd1702b233620a9c15302cd048e2148aa880ef157c218404d956603c2018c5cb005f10c41e8402b8b8e14c4495855d09c217bc33186eb10e611a42fd40058a6224ac37981a50342440c41b86010d0a1b4401583ef0b9617c429a817509ca06d42f784a50c42195c0e78005012605fc218802f00f2345c018804d0aca07ec13685051a6901361ca814b1a3d00c61f7817500f2345c2f8803103f615940a586d31a5500c613680310206095455f403184da095456c402f80e600bc4c8896d0f522592017c4bd006100161f784e502ea17c425e843101b601cc002802f03f60134018d1251322254c4d2897913060984620402f84da49c44a9802f02463912002c0db00e60fbc0ba85f1006201340fd9271005e39ec0028d86805f26841d689a4800b00bc0d88ec11ba2391474d8259000901ce1888322809b49c4759403181b60fbc0ba85f1049a09b489281fb160234ec03b80031b2a376472881b1000900ae3688837220614c4495855d0de601341e984df07ea17b42f3802b0c6242a42c185f7043a1452015c1a504e6440c300883703420dcc2988615122a1ff433c867b0056085c58c821b07160c6c5808143096e00c40bf854301f2078c59340319d6604e40548d208057069425b85312206185432287fd03420dcc0d2802b051a14c488186150c8a1ff411181a106e606940ec817f0476086c45982731026400c0328391059600c47878e771bfe0524720403180e600c475285c303ba1dec7ce8003008a3bca018ce770b82123c71d8de7077e38d401887ca8057088c881837300560a3611f81d9a57606ee65380da805700ac0fd8d3b0da63552015c20706360b2c17380031aaa34c46a38d511a82168c2dd80590055013688181b50d9201320dac6630fc901362ae81a506e606843688175009a06ec27285311e6e27148cd843f0a16102c25d8063204a07c458091e71f1640b426688c501690136368883709ca11fc0ba910303420dcc0d2855d0a621bcc10281fb051a415436e86530c1a17940da82df0c8a0c6c228867b1f960b2c25d82e30696023c110824d03b24a9402683d9156a3c2c1e09150809b013477e41d983b235546988d510b761b920eccd2f1a9216fc1e081d88dcb076402c909c8dbb15ec09d428d83f608040ba8837044643ac09d9133062a0a341c884b7049a01e46a08d311a8e000c7a28c3a8da320dc8818373034a14c4495855d0de611c423684db0fd6138434a92bb0bee09cc0ba800f0d86172c2e485c7087e0b7c3188c2320b21d0c25b831b00f248846aa8d471026224a31cc019022d13ce2798a028b13132c188816282a3059c493814d02a234522a9c6951d15125e0a88cdb1cb5056e24b815b2599140e6568503029a055c6924543840e08fc2a14517837605d2281ce1f1bde054468b43ff8b120ffc0ba44d7886e10c423484d689ef1c644ca8a4e89e704045c340c98e22183c06441538296054c0a78d1889e30c3c59e44ef905a492215bc2b713d900ae01581dd1e8a3502251c1750c7220c464f44979a96054c69244958a620dea0cdd1030335113e29c88c887ef0f141fb4355851203fc0b980cb016e0c3c329810f035e046c6b0844f1ade1a2c1aa444f82e6043c08d828901fe02dc06581af061e358432986370df20d52071c27701c510ae5218f88884743b436c441b81fe040453f43fd8642269a1f3c44f11d50f7e30d81b711161e121d5cc5901fe47221cfc86509d218dc08d8aa5000238a212fc9b10e1e264209cc0e11b2904461fe83e702e9021e37c8653017e0e340438013000e04e42c040f187f60f7c0ba40878222100c30f853f0de6021c2a98975014a10aa043c37b06e647a42b991330df2194c05f896906e647a41c6853f02da1bcc0cc839f033a14547e5845701e203dc4238ff306960bf412f8086873f140c1cf80a502fe3a521cfc61f2195044630f86f90ca602fc08881390266029483541118df2194c05f838d20620444379841a86f7043c2a34351875a05d2109c49709de12520eac31b041106261b5818882eb07540ba8b7283373dd408d41798ee21f3a0bac17502f2084c504819b13322e6c08083ab235e2a7c49c8b92833705d41098a0902f22ea46108b9a82f31e3438f878d06f615b434287590fce1d547a08213141205e43f58b9b03360404292846509de3f0c1a8417982f22c721c4c27f0e810dee1bd817582ea1e321bdcb9b1752084c504835f0e6605e45288b1d11aa0d461b0868d16910c160e3872682f31e340bc81758a5a1df40ba41798f1a0a84109811b02f20c1437c86370d163892182c3051dae2ea2182c3511692))) (q (q (ReplayFast.packedGroup 6 0xd240fd85a50b4e17a42f5858f02ea075c02b8d4f1a96167422d87750f8a0edc08a8aa280af05d406183e31d4e3c642ce876d101a454478d8439146a197c02b417581863bdc77d8d411d461674113876d101a454477e84391bb60ecc2e182611e02166c24b40c381863bdc6a083dd1de5030e06183e307b23c12061cd4707aa352a03ac5a9040a00d4001834903f616942f485eb018610b42ce876d101a01d43d5854700f209fc0ba407581860f9c03a84590b52000c1a48205006a17ac2d2842d0b3a1db440685e9048607ec0518cbd1a823a8c779915110160a2c6ed854d086611aa051c5a900060d2410280350bd61694216859d0eea1f142c780a3076d01d62d480030692081401a85eb0b4a10b42ce876d1f9e13a403a84e4885b1e3c77d407588fe07ec10285eb00ea351c6988059078501d623f85eb0bd21694102834903f601d41e18f091de6028c32f8bbc87cf16947f885a50bd623bc27443479d460f64752428b8ee23bf20bacd47187634c2061c5eb214e16947ef85eb051617a42d2824302ea030a145c49f2131090e3798c8f08fa1ab20bac5a90b4a169c2f48335068e34dc01386d504862572061c5a9040a00d4001834903f60bfc2d285eb0da20a3c2208255081605d40618efb1a8201e41f341759d5637347568d3101be195414540c3877212f407d85dd018605d42ec8164818701e41f38de31e5245442df877b1af63e746d78045007a05fc06143e78cbe0a2a1a4c2050bd63afc2b78c9b1d8a34d464e879b0be2391c0a48e03214e0d2421a828e869308142f5856f1d8a326c75f879b0b52000c2d38ecd1a6a17c472381491c06163c2d281fb1d3a429c64e86d11ba63b2401a83491d950a3e2178c010859045608a85a50b4e3f6208ac0a30bd60d442f481150de10a0e38589ae84df052473541d79aa60f8c78e4115840a16942d385e90bd60c6408a8d01034a103c640826f106211cc0eb80791a9e354c68b82830c0a106a0ebc9af0e16268a08ac40f0b5216942d381a5016e22649348079051e258c4428956814716a400185eb075e103c0fd82050b4a17a43c784170ea61e6c051859d016e1db43f4880d12ba01e46a38d311876069431440a38bd608143cd85a50f1e105c3a985a70c2616a40018351081e07ec2f48223132e01143b6880d014614cc296882f190204547f182830f3e09fc3028c0915e5028e2f5820503f616a40018223008a1db440689970b4a103c3c784170ea642342d385e9014632041b78243034a075c86781130bc1075e3cd879d191e184c2a68631063611cc06682cb03ba131c3c68d471e0a075c219918308d639840a48e1a814717ac10285a90f36265c2d2878f082e1d4c2d386130bd21e0458d875d014621240d283e70c611e062f582050b52000c3cd85a5081e1e3c20b87530b4e184c2f4811504de1e0432f8b3c822b48648678f3f02320454450479f8f3e351c698881b05960c6a3cfc4170ea6103c13780790f0226bc30289768c6318c47f1479d8f3a351c69890691aa11e761ec877122a23a923cdcd3507b23b0a3c0c781054e0f6468b478f9e120f646a7478d87b2206c69841d79bba3b0c0eb8ea48ea7341c1ec8da48b8b17a455140578ea6352c75382270516015c1288f1b0872377a1e1c3c30b8a34c41ec8ea28f0710e407847819c360a9c786477d9db634ec1f28ee68ee30f64785473587b23982399c719149d1aa634283c08c273c346a983d91dfd17ce1f28d4e89f71aa44f54105820a145210dc57d0ae215ec10d403580064acc01a8d4089f317cc5e943a1a1a63652124c249139618241d044b38202040c4da441b943603fc13ccb2d020227aa0adc41b139504f678c8f09255e39a200ac4f909f61ccc39a84950726069c2af838d027a300c259891d002a0c540ad40158872019c82c86d9062a1f648b7801503fa19b413c449591721dc439a8733092a184c26c855f04be069c03c838d027a350c0fe87d88c2722e439a855f0e66125427c84fb034e04f460184b30872184a3b8c8b90e6a14bc5be87350a5a0d445c3476f82f61c3c5014763a07e0cbc0fe8fac8ea715bc76247359172125448147338a660dea38fc0ff05111c5e263871180f2058a30dcee71db60f5c76f412f8c6e000408d8aa51c21035693c812e8063153429791d50c9625cc47e80d503b623bc33687c90c362134018470789be30fa375c1e7099d1b9613d89348dbb03d48d1415381a2164c0a988568da310c445e46cb84c20d446a146c99b4236b41f08daa8cf73c0478783d91aa9189e31383c08c8b19fc35d463185060a1c58a45f38d662d9a2b7cd3507c63afa1a4c1b10b7e0d242f9877b132615bc82d46218cce207a2fdc17f04dd179e1dc80f08bc305fc8ff44838e322df2240c85509023b842478ef08903120c24045df8b0a45e441945c189be0f147e9401f9f96202400f45bb89be205a2d1c5d125250efe71b83be8abb19dc48d455392563d821f6c3d71dfd0f4e1e985e0877f0f4c1df417587da05d21f5c3eb02e90f8e1f1817487cb0f940ba43e187c205d226cc4d902e90ebe1d7817480eb01d40ba44c7898e05d225fc4bf02e90f761ee817487b70f6c0ba43d987b205d21ebc3d702e90f561ea8174877b0ef40ba43bb877605d21a7c5df02e908de1a782368247242c091428f8c020a3a2a1c38d0f4d) (ReplayFast.packedGroup 6 0x2c641b781a1257624b414e86bd03a703842a584b509be04ee04081ef0ef90386103827280370004070801a8223235c25a40e1800204ec0888257034a0684580831b01c2097c03c8d3a81c3000418d8b0109be1384139814304960384096812b03a61c3c52440e19a420384721424b8c6e050c7f1873f1cad072e0958d2482770004164811104ae06940d08b190496137c27083f107ea2c0418d8273028618dc10481cb06420ca408e86bf052e487c2ed85ff02750ca600081110c6e068412b8143034a09cc18d8b010642047435f8297243e13fc09d432180020c6c580836f257608fc3378eb30c6e18c4776424b9632092c04042a99cb639841eb8e66849704440d2871b0de1044608882570652092c0d2831b05520b2600d80008553000423b836f02d6136c26f8081002624c495d80050af2440a125c001034a0c6c58090eb034209cc0a186bf040f0a5c09dc6bf028604ec72c8ebd03a60a1c117413b82861e5c27c80a9050e390a088c32902760444000816b000a03c2088c0010276095c0d2831b1602068429982c90222164458c820705520c8412585c9099a1af2190c0010a960dbc80492bb047e26745668406855300042a582a902a2438c08e42c984e6050c35f848082770004299813b12e50a5e190873f1cb104ee09d8257034a0c6c1f7820e8277000412b81a506362c04875829702761df214bc31b1602172c3be425784ae11e42ad42578716095c0d286f084af192c7b142439f2a00020d2c1a5000107be01985ee835b0d8416441a98bd219d20cfd1650d7905a6201855107bd02fe14b85868003151c00081ad144602fa0aec64b0f1500060d68001033d043e67f8eb281bf19b442780f0817f090c4df81ad0a76194c05f810f048615640d48a75052207bc390835901be0dec09481690e9605740b180fb020612f4535853908e905a609486ed035a095c49a838702d107be087855906f611fc0f789bf220e29d2121c1ad033f067c1d241ad835a14ec3298001048602fa152ceb3054a3b321aac71514dd037e45b81a5033e0d54530814300f201c41ca80df154617b40268dc6872b067c0d2835502862984723437b861e0c2454643658422159409c8cd1047e19a4801410b821605fc3d680da81c301c40708caf1ae10d561aa836509ba01e21b2c1a506aa13a403883c5229e2a8a1aac079078a1cf20abc157069336fc06f8e02868f06941b286f90d1a2a8c32980be86872c640f18022811b023404287a485971b1c3678e708553114c40f428b86e243bc7b989150cee2dfa144c17102de008a13acf251dfe0f8478e426f85c62df2136c8010aee2aa2135c0331ec108de8f986a50cdd08ae2a490fe843b47fc36c41d787022c0a0d7c761127504be4cf89430142258a066c12909b248fa065c5310bc5016602c83be8117137c4b94001835e0334551812f06f6067c2a38001019602dc0458bc50a8e075c27380790686359c2118d08800304bc7f88000825f04bc46081af819a067c18b836323d504be2a38289061e03340cf89fd06b618042a3809b025e1d6c3c488f503ae0dec1118317035e0874066819f0a8e24d418b8cc719fd087618b88271c1506be04d8223228d03362a3853b0aae270406688c1120606bc300861f1356027c3d488cb126906be8e28902825f27f40eb885a819b06bc0668000812b1bcc41b91030d2a003c23640878572212a000caa3012a1be404389fd04da0d7c1bd800122f61d7c41f8aa5073e1bf43008bc4810f067c04340958a8e021c04a812f2422283a097c087033e27f495b921106a90256043819f13fa088c04a92b706a90256043810f033e285c1878317025d021e1bd8559035e06b410e808714da06b452a85210116021c1bd88690aae29b4081827322fe09aa043c1af14d606b411581030616151c48180870a7e0dcc04a870322061a14300826f046e1fb42a388c11356148404f8f4d0f5209cc48e893484df0aa42a3426b8a8e1064271816500e21fcc03c42438df2240a115ca75035a194c05f89c104562a7453582910a8e1a44081827522ea0aa2115ca75153a151c14886e514d61a440818274844f019c078421d810e240a0ebc71f13f907166409219028105d60fe826a806700cc2d485a50b4e17a400181750b8a3f6447781c51dd23bb432e865f0df62ef455c83a116d62cf42fd83e8838b17a42d385a50b5200cc0ba85c511de075c00181c5072a089c32f830f0439075e7ec8727219a07141878862838b1b7c795417580663acc2d386df1d99045620b822b155102be1458d5081470d1c69840758f363afa02bc5851f99012e02c8cd680670d240fd82050b5216942f58003006a02bc216859d0eda20347e7804b02ea17ac2f4820503f60d242d4800300ae01d405785a70c2600d42d2842d0b3a1db44068fcf00961dd43e283d91c36117c01980a30a760452025cd411d463bcc025881b05960f0c23f86c10d6619ea057c05700ea08142f880af0e023502057c057077201d425e85a50bd615c40ba80af129604f2057c1fb00ae17c40ba80750b52081401a80030692169c2f5858f0b3a089c3ba87c500f204541db845909ca1294057845f04dd02be6fd8def015e389a08ac1150a8d05d602b80750b52081400183490b4a169c6a78d531a2e089c153845f038a0454144854680af16a410280350006)) (q (ReplayFast.packedGroup 6 0x55c51a46278b561572312c70b136113ee27d868b13c906fe0b08325037d188629483aa8bff180425845fb9a821bbc6d045f784ca01e22f9d287007a090a2f7c1a302850f666868ddb07b2377218fc33b063d170e13083511dba053c72e412f825e170c4b0809b1425170e0978961154d1136228844d09c9117e14e845e8453091411445479552170c1d0430b86161cba114c2290a8d17ae1318514817300f431c80b88bc7081c60045e18b92271a2edc24304dd011e13282731f62069c1f883f5052e1b9c78380470c6e1b7c7924047a20620dc1b9860d108e44cc61c80471cce123c79345d980fe1eca2e4d15922ca1aea2e2cd690db635ba2e1c31106122a2a2e0c31100a916fe50f8a27143a20e44f645bb93720eca293c52b0a4e28522dbc73b12790ac6158811a8b6b160c08f877906621c4a2d0c2450b410f561ea8daa8b530d4441145a784c6241a2d0c80112c90f4e3878a708387070c7d083d28b3b036c12f42f38d7e173c35d867f05e5166e76a81fd11c611aa2cac61b0dbe0fb22c9c0f10a2e1b7c36980330c263de433d45918c4e12c21f1c06107c50a9e1f682a709c1163e0a48e2107ca384a0f8c1f1181915fe20182630f7a105a2bcd22d005115de0308e83006e0e922b7c2b9048508be1178b5b0252298a2b6c77d029e2fba2b0cb3d0586384c705830b0969157e07680410045106e0a28143034202ea157ce5b0e6a349210cc0611d2201b410c427984f20a84081841a805b0d8c10b8241005a3dac3008387055e32a22adc263087515664ad8143053244422abcd251cce0f9472d45518da6145a2a7d2b717ea02da2a6c721143d152e32590c68a8f0e8455441158a8e04546d28d5b25ae360a2a3cf091bc64b5c755442d80c210b229fc6890d662d5a216ce9107c73a0c336413d80c230047414083810610b2062c1a504bd020e0418efb0be63c82041cd4f1df633a404183e3040e3c62041cd4f0122339c1dc84bd0b9604f413181491c4607bc147866a80a3018404082b90076380c71081fd1b7e37ec7098d650006020c06e825100a2031485a453b89d23b1a29cce151a86052472e43d59b4a0f546d045339df23a8c6ed82510b6d14c63878bce8a5f096c048452d83c6011a283c5c703dd13fe0f18f728337078c0cd405384a6014a270c4e11c4113a676183d71d7d0fb679283ed1e1900d601a85a10005139e7878f2707ae3c02271cef91e0e3b1c75492d71bc100be033802e89c3386c1eb8e1289bf1b2478b8ec51bbe32c475344dd85fe082226dd1590c6a17dc94a44bf86a2098477b445f853e096c46343db94520242046c3db01190f8625f8ef51c3a117c788426d848a09b21edc3db07c23be2266ca97013627fa1f0c3d51e0d0f6e04683db07c23bca127c29f03de09ac127406f886a01ba25cc5ab1ef112d65c183511779023677b8f0507ae3c5a000c08d00010a2e14580008197032c00044b19eee0002045c08b000112be9638000893f188400040318062000224bc5bb000112062e0800082a7054c000447d8e0e000223cc955000105e60bc800080ef01dc000447591de0002015c02b00010016002800088e73ee4000446ba1de000222ecfd30001116e333800088a73f9c00044418b26000211cc239000110d648b80008847165400044198afe000220bc8570001101e420800087d312e400043e78efe00021eec8a900010f0e38e8000877f1e5400043b78ada00021d9d2bb00010e966218000873f2fec0004395a02e00021bdcc3f00010d966198000868743ac000432991a20002190c7a500010a7e2a58000853b136c000429789c20002132c4df0001098e2a6800084b714b400042578a9e00020d0c1a10001068e0d180008497158400042078abe00020f2c5330001078e298800083a714bc00041518b9607ba09dcf011aaa0f9479340378002416401b8f948223000429786251fbd03e637986370a0e2fca070c6f70de646ea067c51508d6096a048c9730001006e00d836f042e05ac0f0809123ae1bd433f834b04ca098c06783b1087d033e000801b03c607840d080e101220dbc8eb80cf1f16114458c81a50dae419c1ff81f71529033e000836f042e4aec496846f243a12bc1328263087d024600080e1012243ac00d81e303c22c640d080f90222033c0f2836f1509033e000836f257624b437a921f019e18f431b41118002152c7c5811081f30004070809121d6006c0f18b1906de136c0e98637243e24b408e92ba81c30004048801b03c206941b781a10276038454a81f703e607d40a1827316020d9414b40e18002006c048813b034207840a181e3034a0dbc496815101f20c6c07040f983c2050c0f281f518e6140422a829d20ce03e20a8c00121d605440e9c1e50a0231cc0fb8bf908b9054622a829d0d0603e423886368277078435f40e1a0ce0542067c0010a960dbc299816b0a2a25d446b892d25750246000801b03ca078c0f08b19034a0dbc10b81a102d62c0418d80cf0276142c286834b04c6024422980f508aa1b14070413b800206840d2801b03c207940f18b1906de14cc09d85b50e061bc209dc00106362c040e981430a96081c25883c50275081e00084df1f9a129c0f780f083a7074c00040cf8002006c0f081a506362c040f281e306de085c0d08339068a0a7c1768207198a033c1a142078002) (q (ReplayFast.packedGroup 6 0x19dc33d803507fa097c18b8550806b0ee42f3867b091e0abc243848b080201e402980350772179c03384330342204c33581d90285014e1dc867b091e0abc20080530866065440981a7090a050a029c0790772179c2478487091600d621f8663022e35045f48bed0106104c392874d0da61c5a010c3b900ce139412d82630bce00cc2f2888b0a2a102420583bb08f60084009800701ae014c1468c810fd600d431a80db060a159c0d3405380f2098c1dc806709ca179c2f2809520f2045c93486631a6a350468380af0216036c1d78097055e019409280530145035e003801308120b7c06b81a5022601cc28b831b207a0b9491c8581055e04ac4a940d78c26102416f867108b200cc1468c810fd6035c31a830504bd035e15089a10106455c2cc896501ae180c42c869281af268453489650c16020a010c3b900ce139412d847b01f6098c2f380330bca222c28a840b080206ac01080b30046043407682af0256123424480d700ea0bcc039851704020b1c1dc8663087e23e412f83430a6d035e1dc861300ce12f403c807501b6035c6a08d0717d22fb420a87250e9a1b7c0b240d782620d0c1db8aa911f209dc576403580f249a429e811680430ee403384e504b611ec30982630bce00cc2f2888b0a2a10241de800b004a010401e80d7072e01e40109269022d008603c80330c6a036c11181310f5a0abc0018d07006a04940d8809700410e5e1dc85e7058e198c21f87ad055e04ac12f82f38346254a06bc3b90bce17941a183b7034e035c29b8074859f09cc1db821e858f22641228964847737846d68d7b1d5108be1eb85331b4107ce36984e683b71c3c2d88a6483b316941cb800514d106ce1af8b8c835b36f46b9848f1b4d03e600b81a681eb0e6c44440d181ea03dc17b40c389b21c42006c68b062e069427d868f001a068c52e400d84b20032042c22f0c5100c62538142802f02140d281a3006202dc90c8737016641048e3865d06c6106401f8c09199642e4061801701a20ffc103892518ca07642d581db0a1a0d140d9847b035a03e40f981490c8107ce61886390585076e0ed81f283b3076c1c3922f0ca1034601882c6818712b43c140318346069423a80310186016c4f190030c9e0342061c031087211d407885c70cc607640f7406787f2030a018c4750806074c0d181a504c6105c408803103b6019c80d89e3001608ec17985a5109a10dc167845a85e7074c23a8417034a068c1318403102200c40ed806713c6406c005823b0c7e3fa41ff82cf0a1a0d1437986f71f4611ec0d682f310c2129c2ab858f01f10bce37981a3034a177c10f8c550de604ac1aa42cf80ee10dc01784d7077e0edc486423b8ad6172c37983b709ae0ffa033c38700ce08ec7cb80d1870e068c1b180ad1f92185c90e80d083b3098c16381d3072a100c1f78473101e10ec30085a5059e198c01386f51f9614541db86810c5e076417342c78346069405b9219238e197412384191812249442990b903e748bc0ec41ed8ca63624330865b1b5a141c6d8415984ca127a0abc36313cd04c607e86311779046669a86611a9903f65df826f02ae19bc33681ed02b203f40de821106320c5c59490ad169e068c52d89a104b204c408c854c837b0fec2d681f324de3dec80240fd8c02082c10781bd05fe0c6418b8b29169e069434582910a4e03f20abc5ed02b105361a48d168233036c0d28265078604646409219146a055c68b814d09aa349445c813e83db05640f682c707ea0fcc22e42c784de05640d283bf0cde18045df8a151766149c1af8c211eb619320f6c159077e09bc0f681a3034a046c849822d23d907b613781a50e6e016c02481590bda2f14336822509aa18dc0f6831703fe0b1c8028cf90c810b1e1b181a319c107b60ac863704de069426a85ed0cda10cc5ca8bc504ce07b413186472396081c191864084cf068c2199165145e42b4133868d23da098c8e58337040e09948c9422586323054112415984de0564163905902ba19b40d1854a82bb08140d1815c858f056413781170786069465d81c506320c7c7a9821d044b0d841ce83390a1e0b1c10190070cd907160d28cbb1342046c26a819f9aca36fc06e8e0282eb13540ba415984de045c0d283c302b20c6426a811b02eb268403c8d1682b305d42f28033111609bc08b83c3034a068c4d08079038a19742c98d37063e068c1e181a5053e10e433580770496056408d88b91ea6067c2b141c59342036c08c80b71a2e237426a417584de045c1e181a50cda19bc07883ff0ba2180495784a5004e155c0ba856d0bc505d6137831910ea046c26a8640822f09bc2d1811701e209bc08b866f0b46068c02b82a90a36484418b85e10d19057618f815c822f045c101826f0346081418f815d0006069465d81fd1342168c21f80570cc643340ba83850a3639446b8830910e105d613790cd1f520bcc28d8aa91ca235c411286d31d9d05768ca83870c9605d208bc26f034607140d285a30caa0c5c45c831f02ba204c8f68c83218e045a32ac1430ca907164d081a30b46036c0d280b7038a484432ac51b055d168e2d18831117a3a440d286551341168e036866d0ba2168c44081a3041e155c18b851a8cbb069405b88d9238d195664080da8c7b37846ed83d71bb918e672386611ccd18c63858bbe8c531afc27c8d2a82af) (ReplayFast.packedGroup 6 0x49617f86e70da60c441848b43061e2c5c00786e900b2038c1e18b87053e1b7c09281d90bda00cc24a888b0496076c33d81fd04061d8c39482f883b70bfc2f8849905f241f40fe833d088204c41a88d45029e397a0eccf3119f633f4103826509ce06c6600866c824b17943518f3481c70f0c5c3849722be16445be85e50d720d4478140598de20f0434b84b10b561bfc0f1829f0496022c02c84a50d721f1c268919a80b32e3c2cf805903d223cc0f783a880b30be425384e70cf6141c43c843e801f0c441848b43061e2c5c14986df05fe2e2400787f70ed6016460d8ae1024a1bc41e0869701c606c2092cae10fee1dac3f887c3024a2e1c4ac8a03034206c2092c7eb1722049412f41b1a4a2293a02cc00f0fee1dac3f887c306220c245a1830f162e1ba436f86d305fe01642be8583085206c202cc1d9149e2e2402c86f109620f0437f87eb0b562e1c4ac8a0302d6112409082931f7e49445ff80bd15c20ddc131886f0c1e19447c4857a80b307645278b89052601645c3844912b2280c1b581db0b223efc92880bd0c922b820edcb871722130484440598fd601620eccb890342280c4ac8b870fd606c63788059972206c412f400f86222e241848b43061e2c5c37486df0da61b9c17f80590de22e3c37981e309620f0437f86970fd62e1c0ec816d04ae08c40718799011e003c30881e904b9076639984f70455038e1c6875718f901665c48b4305260bfc0ec8c1b15c201640a7812b149e06841c68c7d140640c48d380bd04fa07a44c885830cee10a46298b9101c62a6a02ccb89042600842f68e731ce219dc4b4827d0b66016471f41d9971204841098021077e2e1c87f84eb0a92293c0d08a0309e626444ac81b10fda2e443af915f068644a48d78aa883632e240908125042600841df8b8721fe152452781a12332280a092c7f10fee1d1c3b58125140606845278b9d031e20b405e8a82824b45ec64680fb0dc22a6a046c7e312b100de89e8588806b17d43134025811a13940788037004a015c1548125004200d402981a70256045478381b1026b076c09a41b18dce1b3c36d861b09ce0fb418a86770cde19b411b85cf03710496078802500ae0aa40928273025606ae3998a6e824b0494012808d09ca03c402b83170552186c0a584e108e21652092c02501e2303415480a9023f299c0948b5c822f10cc191411392c206ba012c0f1006e068465d811300423694091802501e1044e0d180f1034232ec041810b820e2ef44d7809d1449041e38c92748107020c6d24045874e211a01bc03701e100e65de8621167900963368257011a13940108037034232ec6d2816d00a6116401a8223068604c40898025007200ec270825f013a042c7798ccf000637740228433032a1dcc23682a90e920a9c09281068227068465d8da520b2377412f810b81ba3b0a04bcb010636186a029c053166a0694032c5450485014e01a81a300ae0aa40108053034a32ea029c12b025a069402981311b4a16f4908873f013a26da029c3670d1a02a201ac0210e42087c4d3893319760d0c4828da480430ee4010805300ca1c84139821f134e32ec1a18367120a1a341ea86bf09ca00d42f284e70d9e36b2032c05300420ee4263806509ca0234101845d00b60ae40488a290cc609b2032c3b904c6008412d8065101e024404b820503fa198c16f843f089a016c82c815d0db2002c23d87ad0cee1a6417c8b010942394204bc25b00a6024401083b90216025c0d080570552044c08ac343106e0dcc377844e8227096c02980650772042c01080970342098c40783bb091e139c2ba85c9184619b482c80810aba37dc02f847b07da419c36d823b1d8d042e02980650772098c40780210346015c33682a90c8e123c43e84e70d7e48442e44097834e025c47c8a04812f014c0d3810b02da008465d83b909c2008404b81ff03ea186c53c814b0551025e336864707721384010809703f2017c7c8861b02960aa480f81f28217069c1dc80210db21ca402d82a91f36123c35f84e6812f0194336864704b602441dc8263101e025c08f81b9089a11ea04bc05300ca19b4323825b0772098c40780210006025c43c84330552123c27380d78aea0c8a04bc3b904c6203c12d86531bee11ec2d586350446138c11784e880cb014c12d802100ca32ec04886530cde081410181fd00661794122866b0b0e222c321844d10e6025c1c9815d0346015c00182c7026225843bb8d891b06356c6b882cd19fd025e335802100a632ec12283b904c6069c114816d0a2a10cc001825f0b821ddc6c481151b41020e6d683d71b41019601083b9034206940328f6d2206020c04b80570551025e0298021040a080c114824500060c2c3bb8a9a8107014c0108121025619bc102820303fa179411482450cd62c0432582f9129225a4001830b054a28e2032c1a50042068412d83b900a60ae402d8df7087e191c032896920ce11ea032c1a50342419c1dc82b900ba017c37781a50cde081462b82f916021504728405380420ee401bc263006e1aaa010c3b90bce008413187c90cc611d2010c5e70772019c27280330bca00d4010850b089a161c2ad403584b6087c0ee89b3059d00862f383b9004205ac28980490ab63204331914b05762682010c2630bce0ee403380330bca222c272825b0a2a102416f8021023e))))) (q (q (q (ReplayFast.packedGroup 6 0x26ec3a8812909a6248a15dc70b16cd0abe51288bb13b50a7e035901082e305c408240e5853e039405b812317660a5c03c82ba81cb0a7c072800f097a120c0d18aa9142a296c1ad822b18b617dc5da429f81ca18cc30080b712c20a7c22c82a513960a146c442a98e72171214fc0e50e3218cc14f8297170e0ca450e8aaf15d208b457a429f92c2039405b8079053e0aec55740e5801e15ec3198601016e12f45de8961055201e415782bb155628641ad8c4500721d6c21487450f1217d42fc80eb01ca23d414080bd15e243245c142bb984e15ec14e8d0711020092157c3511b410aa65de8633144a0a5c4b08bcd0a52099425e810102ee1d643f382a708922f4a153cc0f08ca1aa459e42a582ee1d643f3875b0fbe14a420e84f5097a040423286850782046c4f0429f92c2103c05b86530c120a146d78c27069e3632149c5810046159c19d910e815703c420184730486100c131843d002e105c2e385a511160a4c17380ab11f10a4e20b840304c610f430082e7004e054a0bfc17f0be5047e13e811f015209f2146c017048509f60a186bf1cd9097677786cf1dcd035e0f2816b01ad095e4b28945099226920c4c1e50311094e81a8636849f0f4c527423d9bde058c13c874d0e8e46ac2df423b84ca459a09dc13b135d08de19f88a2846301fc03e8022845f112c14e807909b20d3c22f824f1aad08ae2a4812b09960404292823d063a023496986cd0745089e1c5892e844719cc937881883831bd422a8440809707040254215804e0f7a0ffcd391c12052472641f3857a0f020f8c6f303c604f20d9c3530365077632385908387165c0e141db8c3a280a0d7c1af0a2907662e581d308ea100c33181690f7906d620b84410a0e06be226858683270a5c22d8f7e807b00f495580b082db016c113410b979a2e3c8e18a24814745240c7405984c61bc40f186f3001e092c02c80a3021613940b681a1043a064c24c80610ff20f3403b8441057210242148c030636365408385608327098c37881e30496042c0d0816d0146139402c84b70de604dc283819300b610cc47c82b90a2a090c24d84e701061b3c0838ec71df206d424984b48327098c3558cbb02ab18f404180dd0a75042e37881e30146016423c84e5034e0dcc29a847720b23f34461843e81471bc40f18091078609cc02c86f10146042c17d802482170de40f183c304e60554273853500c215dc15c810b1b6905561e1800f0d9e1abc3638ee719c63c940fc84691d8e00940308437057208ea051c00f040a09ac0f781510a0e17347508eeb0a823acc1298e510cb607c457e4059896e01e4378800f1a7601643f5831b0146353428381ef0b9a064c6a892211a6234d412985fd15c1028e1e186cf0db635540aa8d5280b312dc03c84d91a96139405180590327141c6a88d350cb604ee55d8281171d028e37884b700f213646a584e5001e34ec65c837906e224e423580590a0e07bc0a885cd000a354489980a31a6a069c12982b30cb616bc57e40599a9a03c436784a5027500d601a870b167a08b4567403583b22c2a007c00f0dd21b7c36982ff006a0c24187805903260d9c3e681ae832706941e18193161a27b408d89790c6e2cbc908868d02022a241988e1f1c0e38cc13b84a90f262b220c9c1a311720d845258b57130627d45b491b5073a148c610810115a60ddc3aa875901823d043f387fb032507661168ad0835f06941e181e3092e4adc2a781af12de2c1c4ee85a9160906be1b286190c1a0edc2c8869705be19b42e7884f09cd00d601a81af06122d9a0d7c0350e1601640bec309061e2da44c18b0d03460d941a387eb045a292c30089f516ae2b4c080852504fe05f454889390e822d3a0bec215013605f2092c8b912f100d602c8035061e1c2c0d782ff070a2bba01ac059061e1f42007c00f006a1b4c184830f024a1f443858ed7035f22e459f412596ce1c2c5ae8b0d16d208b40d187eb15a6292c3588b5681732e344ff9199170502364678958806b016404686bf0dce1b7c37480350da60bfc0d18385061e069445c839d06c602e410f8b3f147e27b44bc8a89025632342f6875500421fbc10940b98d7e0e141ce8363066e0cd42ba866d0cde436c802867d088100d605c8365076e00d476a866c8173078c17f812506220c3c05c85ed01220a5c0d7867721b619b20d7c8370782046c39c8e2c8173078c04880210d7e0d0c0f184e50fd62c3c53d8155106e14f423589df0c1a4b240508f151b520b7c05c8fbc82ab25a476a85d50049049630f881501c719dc86d8ed50cc90236369808d00b20d0c17f81a3256e0d9c18481a5073a02dc1c285ef01c6269c4bf81af0e7e35da071c8711b69023637486df0da61b9c0718059043e0c2418781a50346023445c897902aa0492046c08d16ad055631b85ed1e69023652589f50256152404641258042139403c8f311e263a446ac40e380b21ba436986e705fe068c0928385073a0cc44e380e32222015c33d41258612087c0d186e90dbe1b4c37385ef149604ac7378e731cea0a5c23880211bea398c0aa8e911a55038e2f682971e610166187830906221ba436f86d30dce0bfc5a18b17001e01640718125078607640ee826503b63cba0eec3c3053e125412584a507da076e25c866e83b30f0c14f85ed1822125412584a50952164c10181fd1161) (ReplayFast.packedGroup 6 0x1a3425d81211042244c17f825700f2058c3a687db02ea14841a88961083d01de1318015013e010c02a8207009201d402d801b0bd2179402e80670ab6142c33581a30cba11640988a69242223644109025097647fc7bc86130dc613ec2d48fe280cf068c32e85e50bd2198c2198365022a452c098405d9972019a02dc043002a027c2f2801b087e0f64325866300b6069c601805d0b220c6c580851680bb04c412f835100b9016e1b2813106a2016c02ec0791a81016e00a813106a2027c22c896d0b2609440fd8ea28093015400a809f00361164038821d040a080c65d8049087e198c02d850f038a003c1d0405b848a010c04f85e50036069c1148c03052225ec580859100b901261038043002a027c2f285e90036016c024815d00cf069c09b84330229015600a809f00360dec03382031976098422e815d11f20f6c173826c8087098c00a809f0bd2006c22c84e5004210d41bd8067043e0874102820319760f8422e83d504a6057402a401588b20054272837b01f9005606180fd0186006c00a80b7048e0d0c04982610772027c2f285e91116177410387f91802100433581310c0214841a8841f0fba1f843ea875f07d605dc03c8944802b027c06183cf03be17942f4888b002a01dc07e4015818603f406180150036116410e809f0bba014410283cf03be17942f4888b040e1fe4600866b008618ec062c00f021d010e2f285e90b223054534401584c6030c1e781df013e17942f4888b00361164021811b0b22005406280db0226081c147866b04be136c18c831f1ea5044e06d89a104c2027c08986cb0402170a062c09f0bca116400d804302360f3c0ef85e9111601dc04f85e50b22030c0624015813e179422c801b0086046c2c880c3079e077c13085e9111612ac25380bb01da0104089819523ce005421b411381b61684256839e8087030c02184a701f9010e06183cf03be027c2f285e91116006c2818fb700ee036c09789a1008622541a8820103ee072431d82f903fe37b470c8d6305a2044a097c0c3079e077c130809f0bca17a444580db13420d4429c820722463004205858b17ce008a061c263013e0f3c02481d8813f027c00d80c3048611d431185448187030c22c809f0036087465d812f09c2040c08081350cda14ec325864702d20d0c2c8815b0c7609dc4e64169844a0ada09ac1a7026e191c32182b70852076a097c01b013e32ec07e812f00c219b40ef81f0825f03f406184a502620d4478086cf1df10456131888b0f0a161a07ec263086a031625f813080ab04bc38780548187027c1f18024813f0ffc103845909ca021c078842f0cd9021e07883ff010e339467187f8810f021c3fc8beb07ca32f2043cbef07ca32fa00dc26308b207940b5801b0de644bc21a84e5000a06c402fc263086a44bc00284e506860dcc0f280f108ee021c82c86ef108e05e4498401b834a006c5c8826308b2079412584e5001e06940b5809f0c9619b433585e502d209bc02f8351065e0ccc3868eda813f03140d280c3013e1412061c263018a04540d2801b15c20304344845903ca092c27280c300f206840b580fd1536373c5be8403037e05a409a88db105506fe0d081e50afa191c28e40fd9cfe03f209ac1a502d607946e7902116fa1e440b4872d18ee20aa04fc36f1cfe017e131845903ca092c272847f022a031403c81a504de0d446a0808700b6018402f8ddb1de63a8c060804a80bb09bc04f83510bf5006e062813505020b5c062813504f60b6408a8079042e0ab400d82e303d6118c1a881bf1a8204a415c805d1cb50a46213854684db109c136421b83c6086a0a9c153080d04f61f8813c82d3074c0b441f187e207c2002c16b000909262be85b483c309941fb41c1852e14620a3c265028d05be0b781c083970a7425741499272106206fc3650c02009c1318435076e1a542d5860d05be037c14b866d053a07c4012413584c60794022824b09ca05ac07e840324ca092437a84fc81fb03f41a88ebe822b06940d0824e818706940d0824f034a0df40228b8717220314344826306fa06941c08b43105a07840228b87064a0c7403c81e50496139408a81210952167c58b830f02060aac90380c2822b0984192831d06ee1f640078b170206483204ac12b026901161318149059205ac022809522060454002857d0ae2037a022c2c9053a00843908045034a06840e5829100ae351a148cc4d049d072e164829d0e4201140d281a105224abc127888103950a462f285d10cd909e645e8ab28293098c164829d02d6290c2bf866c808b0f0c13181e50496069403c827904be01c40d0816b225e20dc1a18045000a11c494491fb0946256c0a4855684f301c40b58279225e0014078427980f20312124c265098a11d422684fc837f1c3c5b4405580aa16dc4d04127861e262c265812b063a06fa006c00d0542092413c863702361a3c712400d8542092413c863702362ec45e58a1b061e14a400681271c220c5c5aa400d854209e408d8e0305420a1413f800d155a2494579424984920a4429582bb0aaa1a2c0988605024e48445a942bb86b21a2c41e429184921c2c50c424985221a4408182a10c6e046c1248e31242218ca124c2bb0522484412442bb85220b4c098860b24221ab2148c1a30576148c348810306b220d4181829102623cf415586050f46)) (q (ReplayFast.packedGroup 6 0x12e1b988370de60c6c15988a5069640bc423403f84c600441f485ed0cda014c5e286190de618040138b950036081c00a8fb508660134017807f06961c141b6836703a9000607480110bda19b45e28001109e05bc00880010e62098c07480110bda19b42e8888b002a10e400d83f1178a187c0538601004e2e5410383e90096100c1e48441048605fc01780a500aa082c107803f247a0c6412f81db008604040a640558446031c0d340018022029c2f6805301e201541188001080d015600c80110bda061c02a80b1048501560d091ed080d014e39880108097098c2e784030645011646f8530806309cc446870f0f2d00be1318345121100ae07d802189de093a00dc011002a00ac35f801b0bda2f143368021109e16ac34d402b84c6006c12581e5002a00442f6866d21b6008421c8f9b034e1a3418b89c680431964008401b84c6006c21a8011072a17b45e2866d22ca48447e391cb1f35006e131824b03ca005421a821f00220e541f48bc50c0204c400d81a3023e01442dc888d013a14fc0bd401b84c610d400883950bda19b41258015178a04c48e586010d7e079410f845b1f8e097c0ed84cb033a027419c86830d0a1dbc4468f1e802b00441e281588023098c008801b0042074c1ca80e900560f0c00a92110d1a0c5c1c288b901aa0cc419b86370d6e00bc47189c703d2126c2bc402f83a612a424e82f5080a1f4a00ac263002a006c008802b078600844d281a314be0e5425e81a500f2003c50e8bcf16ae00bc094883b093231ec59780fb063207444b38440805f098c00a8011034600ac1e18a5f00422d5c09480cd07021d2c7a0915b0d5500ae010802b085a00c4203402b84c60044010839509ca00ac908868d062e0e1406a8331005e44442d3402f84c6004401580212422035418b839509ca3eac03685a68057004400d821f0346050c02880a900f23492010c011034a068c01080b7242200ac01783c300a100ae00d8011034a008405b921103464864640813f197601e4692802b0152087a015c011034a008405b9211034600541e18a5f02522d5a010c02b07860084022804b01b610b47618da501ba3772025c01100560f0c0d1804b00da014418b83850ab23eaa025c01100560f0c0d1804b00a30ff408f404b802206944d0802b07860084908831712ca251400780a11b25011613180110056096c12584bd00360f0c10f8021034a068c05e82790062016c4a985490256063c3b2872b042612444a283fd09da1114092403180220574029402b8022068c017802b0062057482c854b0cd900c6008802f00f2005400d81a50262341c04e8a1c805f00544d2402b8022006c0d28d3701b608741128637005600bc0fc81550062081c26c84de8063098c125866d027a0c1c672402f802219b400d863701b608dc08786df04ea0fb4103813c8057036c10280c48037098c00880df256e00541a181a5005e15a400d85e50b22046c2ee83650c02009c1b3868d086a13940f1854f0de6068c01580310862036c1028051021e052c6b8402f8022005406f89a48057098c00883650c02009c1db81e30c1a006c16f8fcb081610d406f84e508a20d9c2f2852d0cc611fc25e92b7034a153c1a181a3002a12ec21f812102ba018c06c824d12260bfc0fd825700f2016c2b4804b1a09006e131801106ca180401383670d1a183421a80df09ca18641db83430de6078c3368c010b0e192c0788697003e0e64138401184c632e402a8207003619b4337802b0de6186402e801b00220094022802b034e300c0bc80968057006c0088015004a0f0c021401b8056019c00d83c30042004402d825e8057019c00d83c30042004402a8cb9005601d4335805b005e048402f406780ce006c0088055197201dc015843e80ef006c1e180210022011465c85a704be076c65d8131013a3692033c5e50bd2222c0088055197206d4033407580561fd2033c263008a069c0ca85e50bd2222c02a8207197200bc335805d886606ba017c01b078600840088045005e076c12f8131013a01e46d28cbb1a8d00be022801b078600842f28011068606e405b8249005e081402d8965134225140508da480b701e46a3402f80360f0c35f80110b36003c28b401b8bca17a40088055040e0114272805d002a010c88e80110bca005402281a700aa1394021859118060c6c580843f0cc60d0c05b8517040608a2008c26300aa081c02281a71972005403385e90bca17c4426802f033a0cbc1c6838f0022010c1a18591223214dc180401180aa081c03385e9109a32e42f2802f008a069c1e188311d220044003801b04be016c05980da80cf098c02a8207008a069c65c866d0cde174421c92af033a0cfc1c6838f027a0ec4945820b041e30042d6831b017e139202ac263086a092c12d805480bf098c21a84bd008a0a743f5802104e625e44a28073132210840c184eb0d0d016e131842a80931f04121404584c6068465c8fc7008a44bc00280490cd901160228055802a010a024c04509ca07943798c0100bd010e2988b868037098c21a84e50de6078c949802f033a3e6c19786bf0492032a00ac043013e179402a8207002a100c13184730c02085200ac26300aa081c25e8043002a027c2f285e900361164024807500b60174033855b1e6e19ac200850b05be180403b83430b220edc1b3811b0cee) (q (ReplayFast.packedGroup 6 0x1bfc08240078022000424b8003102644741a180b704c6004403f8007001200041f485ed01b608442af81cd127e01cc6b0400380222f141318001034e065c0088497197244744098343016e1bcc1f485ed0c1a000c0048007028a01fc11082dd05d60c54158834b0dfe036c025400384c6069c00180010022125c409911d068602dc1f485ed00d6008c005910e8027098c00883e90bda08d4320400b8de6078c199808f033211aa001c001032e32e41a186f30032002c0098133063612c41b6860d044229f2000c263003e000c009800b003200040088bc50c02009c2f68b950cda006c103801507d21cc43238021005e00fc02280471172069a023c2630a863e6c2ba8116808b00442f6809924ba2d8201fc263005e005400883e9178a000c00f85ed0cda191c010873105fe0c6418a8044805f098c00883e9178a000c00f85ed0cda191c01087310026002c00c8601004e2e5400a811b0c6e00bc86d85870a0216b4110803f0a1a03dc0238b6101a2150c83f404781ea069c1ba8cdf063500fe1318011178a17b4336800307d2007c08d8647004218dc01785870b5a005410f87310002004c300801b097a3a54675809900e20bfc18d81a3023e014451b80a9047900be237921e804316440dc811b08aa31aa00fc263000200441f480030016004c00c8bc50c02009c2f68b950cda006c10384bd002a06940d08721003e1bcc1a1883706e64a2434283b3031203ec067842f0e6203c4077807106ee008417f84ef02ca297c3a6874f08921f0c3dc84650a4226845548c191499008607d81a1034a12f402a84ef12923aca00fc1a1034a000c00980190036004400f8731004203640c4825f005706840d2801101b6011c087401f803e00860008003251206a40d281a120ce00442f6866d0b0e013c22a8e94803f069400885ed003e01342ce401f84c6069400180130032062418d82ff002a1c840d0800100222f1400d84bd07d201c40fc80210b92007c11391ec804306840d281eb06de0ecc07d84ef02ca297c43b8a5b0e9a14848c6401f802a1c840d081a5000200445e2801b097a172444389b90055000e1318001002217b45ca866d178a006c00a83e90006008402d805f005e018c00f85c9007e01fc02e403f803e018c02f805b034a167200fc263002217b433683e9178a2e5400080530042016c00180150036017c01783150c8e018c3008027040e211c41b8373037200fc170801e80c700442f6866d00c610bc205823101e1018e13180110bda19b43238bc500060fa400a801b172a0004010805b00be00bc18a86c3030a014c823872103420694300802708a6035c1f8820b05b61bcc070824f02560b2c62f402f802217b4323802f00c60024044845307e2084493d86572479018e00885ed04620a8c05a402f84c618040138207002217b40178231042249ec0e78847021220da017c2630816443c01780d70985017e131805b034200840018053000200445e28601004e17b45ca866d0036081c00a83e9086642ac863802f0c8e013406b805d05ee0be44e3833f03ea0ecc28a8ca708ae19e4162405d862a07e408e85ba80b700840018001002202dc02d807f00fa017418b805e80bb00440008021016e016c03e807f00ba017e14981a680bb098c0018001004202dc008805b046201741f48bc50c02009c2f6866d0d1a22e41b3826680bb3e6c0d38317063e443a02dc003000200442f6866d178a016c7cd81a7062e1a347d5821106ce06f202dc0110bda0132025c93f0c810086131800300222f1430080270bda19b400d8207002a0fa49088021034e3e6c1c68433005e012c43f85151eca0bdc17e81f90099012e00080110bda1cdc0264021800600445e285ed004224b411f86ea8043098c1b781a9000600442f68b950cda2f1400a83e907660084025803f0aba173c32281c7100500861b783b301f6068400a8343043e000c9088053003612f40f3805b05fe008202dc26306de0ecc0d0800324220d0c029801b00220fa402d8ca700aa043c12f405b802217b43d7916f038e1d7202ac011008e06ec039404b86de00442f682f9062a00fc1d986c3099e24b201fc0110bda176408e402b80560eca001c053002217b4336801500060d0c01f804b00b601160188263009e068400a821f00221afc1f48e6d025a01541bf898113e62b445a0827b0089016e00885ed09ba071c5804055802a087c35f8e6d025a1c3c5a1404f802a087c35f804f012a39b2027c0150061012e00a8343043e00040088bc50c02068c0d2811f00a228dc446851f013a1b1c0bd400384c6014c0008011178a180401385ed172a19b400d8207002a0fa4001927b22ca412422b803f041601fc1f882310816114c28a856700f6047a01fc0110bda00fa001c053002217b43368003007f19cc82780f08007000400885ed0cda014c00a86bf0ca600fc197846b009609cc1c881a1016e013c18d88a5054216440f985b30ba2000c38481c3024606b2027c001007e0044029804b0722068405b85ed041e013c03e8292809700445e285ed0cda0e640ee8a2e807f098c0088bc50c321bcc0298601004e17b4336801b040e00541f4803f2062012c0d280510a9e0edc1b380db073a08c41d68319011e4352025c2630de6180401380110bda069c41b8373009628bc104820f0d2e0ad4118845702e1) (ReplayFast.packedGroup 6 0x4941b281490c02185404880af197646540039211022e000c22f809303e20f34339821d08520954077810101fe2b02057c07909b2003c69d8077063200e203bcd350232196c07480e1015d001e0c59211023e035451b800715a61acc57b403183c604b4048829704ca04cc1b281490c0201dc57b8bb5000e00c203bc22b026a1d9c3a28af500ce2ecc029806300ed04d69288af482672e1c1158272825b05cc0c58442824b05cc6514047897a00bc03c8259075614ac02340d382e6062c0d38125023a090c1e180f92422101c1d2811f0f82034c06a4125824a05cc0c581a7242204b418c870b025f00bc12c805e825b069c1b18237073a259c22083390be604a409682430d8611d2096c1a7063e24941b190cd048203e40594129838e0642092c17303160dec0d3893924222da412c8b3f060a071c1168319219a143c18f80b308e247fc8018f52823b0a5c1bd40c183c6100c212800d80d60032056c087012b03a40708416810f100c0e9860104ca090c04380270129021e060801708a61f0404340958486100c0e9826522461fe404a816d01e202b404040a58de618ac04ac40303a6099412180950a8a03c43fc807917d50256121840303a602540b580a502da448a08bc0e901c210fa08ac1a3002e46542138d0724ce04c2089c3c5093e12040ca9022821f06940d180f9080e1f041d280d380f2038408c40bb81520d6c00d80ba8093012420380d30add032620685ea801b0444379844101920da41e3845702a647b2001c15500050006000800d0005042e0018001055d0426649800281cb00040728002820b000415340fd800204ea07bc003000208ba01ac001006900e6000803881eb000408540b9800202e2079c001036503be0cf800281db00040ab405980020162075c00103550216000808481d300040a840e38002133400140e18002141a037c00104c601ba06fc26305150376000835481b700040f740d98e2e000a06bc0010435035600084f881a3000427840cf8002309a064c0010191032e0a6800280f301e400140c7800209aa062c0010e85030e0008340818300041bc40bf80020b0a05dd0d1000502d600081668167000411c40b19176000a054c0010d59029e2b28002814304e4001409f80021bc204ec0011995026e00088ac8133098c40740979136000a04ac26312e9024e69b8002811f0c34001408991ce000a03dd109000501de909800280eb46ac001407386ba000a036c2630f3101ae1318fca80d3026c00140678182000a031c09d0005017e0008b6680bb00045c7405b80022f6a02ac00115f9014e0008bcc80a303ac001404f800218ba026c0010c59012e0008632808f00045b2404580022e0a020c001179500fe0008af0806300045e9402f80022cf2015c001152d008e0008aba804300044eb401f8002289200dc285000500561438002802709dc001401184fe000a005c001177900260008b8c800f0e24001c009001626c40d18953034a251400389a700060f0c4d240038002098c0018009134206944a28529002225e462c87590fce0d5c187800b1362068c4a98007134e0edc34281e308b20ed42338329226604841a882650515004600488b90002002400589b10346254c1db8685000626844d7898302fa0e0409481a5128a14a412c89790fd62694269810106562f7a004c99100022332001c001119a000400184b70002002423e81d3034a251400589b112720edc4b2835b078600442a981ef0b9a14248994011934a06944a284d9001e316c03883170ef9002e0008282801300044d789a7034606944a989450c4a001e11589a5076e1fac342897901fe049a001c9910346260c184805112a604a423e84d9034a25141e189a525a60d7c12b89391361000602980010022000c0f2808b1026001c1318003034a004400581a1049e20b40f2808b04e62e743b2874f04be092c00088130242004c00483e7097a00ac07980da8013098c0098003001600440d081e5011600040a183e90bda0022009c26300060694008800b0342093c0f2824b097a022c13980fb001e13ba005c01103ca022c0d080010bda0d0c89783730a220a7c1d940098a221b845e2866d0c6e1b0c035901f0282487c0d48586800f098c0d0816b03ca00442018f890d5616341e3864301ae256c90f81b708e9000e00180070012024c12f81db013a176a004c2630006002410f8001000e069c0ca812100220fa4005906304be076c2658043020205dc3ac874f0692057a005c2630006002410f8001000e00441f485ed0016106c07680bb2126046c0208315041a1ebc1788c6f0029002e13180030012087c003801107d2002c3428013002b076c54c808d0085004e131801107d2000c00586a3001225a431b80070dc200c46da400b8006001c00586e3002217b40ed801302021712009c26300220fa42f685310551002e1318003000e0004090801107d2003c0ed8a99076a010a004c001000e069c0ca84810021001e008800704ca0b52003c26300222f142f6866d0346000c00083e90bde161418b88b924221a343538637145e177c19882f100d2174c2eb81b7002631bc0078d9c80070004008849700060d9c34685ee80070d0c88e8123000e000c0d38cb9016e003c1318001032e004424b86f303c60fa42f68d970db61b3c6ce8d9f0d7e0f4407182ef0c22)))) (q (q (ReplayFast.packedGroup 6 0x297c10e80070002149426c800500e2000c0078c5b075628fc1ad83190a1e071c5194007800226f2002c1a30007000407581a1000a000c5014005800203ac00181a10e32007a001c009000e0014139809f00061c64005800d023a2e1c43d808d0d522c5a006c0030e322a6c0348007013e078c0b9800d016e18241df8091054a2e1a005c0030e320024003800504e6027c1b8846b0d0a02341df8b8680130014139809f069a0d5c1a9835b09fe11ac58b8a9b0d0a1a7c3158b87001a1c8c0844007800a09cc265809f00060d3c03c80071a9a003c38c8095001a14a41d58b170fd6004c01a40078002000c1a7809f02e6001c0048719127215146d68069009228aa004c003012a001e0b98cbb000e08140b9800701c2003c0838d9b0cb63612003c34f001500160018173000a006c1a780091976001c005c1071b590026001801b01ee001438c8b7d00262e1a003c01b005a03a40708136800b027c24b8005012a000c1a780151d8d001649c809e800700440058007000605cc022800902021a2400780b9000a09cc00dc26502250046003870f00b5002e00380f300061d343a391c10085001e02e800703c6000c188800b005e014c29287692386134c43d868f075604843ac827300f21d3c3f382650022037a005c007000624e41e084b100161a1434b852900f624543ac874f0fce014c008c3110ed2134c080846512b20484002844704e609941e59296800f078c0018173001e001c02280e300561494269810102ee0d6c62d875900f21f9c0828449011609ca003c00f000605cc1a9805301ea005401188df0eb601a404783270f1200bc2ff8232800b13640034003877e0162000c0030316001401c801103b6009c10f812b0036000401092110a3e09f2010c3bf001e090c2ef80f9007a101c1f783f10c72029c0658319017d000600d83bf0022001400181db001e000401b8319004200ec0388017014100ee00280030022076c00d83bf000200dc0078319004201c40534021800a000c00881db00360efc0138001006e08b410f85490215006e0088039004e087c09580050006076c25e800f00f20364051874b0e9a02f40338f410f0e2e74648832713ea484418b89ad139600c44e8802113b2006c03940278072099401380ad08e9009e01c829d04ca0014001801103b6000401b802706320994007825d094a186a013c001006e01e406d8117045a027408a4011800a062c0d3803b03c600e4002800303160d94013808b053a287405680e5142a052400989db232a019c0088dd2804f00ec01c8365097a001400780030a9a15240138079014602c405e89db029200c4072402780720d940028003077e009c50e80e510be48444fa403b800a000c00f4039800a000c01c83bf0076134c50e403b800a328c01c83bf0122078c1bd8001006e0c640078ee4807314bc26c837b000a328c00780911dca078c0008319006f2cfc385802e800b0694002809e80270d4403c8d40800b00140094035970e1c640294013868e0162006c483001500160f2808b0e42069404884bd001e062c095800501f61ad40b0874d0f86027c0f2818101f606940458721077e05ac0cd846b0d0a03045c3880516f900160f2808b0e4204ac2a481a5012212f41df816b0316003401a8373220611ac060800500ba004c94f80710eca03c439583b9092211240294035834a027a006c1e501161c8409581a50316003404f81e50122022c1df816b06e6440c23580c1000a18e2006c71903ca06940458721077e05ac0c581430b0a027c3798373220611ac01a800d00da1a5c2d580370812244201bd10301321b8404d4035970e2c5c081868f024d004e0958037253d001e03c81648007000c0b9818b000e004c0d34031880e0e9474191790485004e0098173031600d423a803100f2090c8bc810f0572005c0428411016500d61bd8065015603a404384748063177c1214013824a01e426c81730072002c018801306ca0edc3f580e500dd004e150806300f202a4622875b0eb21d143a78051019a004c45c8034807301e40b9834f0e16048c01c836501762efa01cc4d9016e033c0728db6805b05cc0d3400782e6000c003802d0072049200ac0fd002a006c54d403983c60d940728090805b001c092802786ca18041db81110806078c1468407074a213c013806a801b100c0f1800c800f001c1df847d043e08ac029870b179d001e098806302e602dc02580a9077e31143af883f23ba016c61a868900a5000e0698003000e0494098800302e6062c031802d007200ec10f8265078a11748e38dab09a60efc5e7403b8a9208ac1df804101122bca01cc02d0a52000c0b9818b0072087c09584cb088a08b459f403981260e1c10b8363078a00e411d826905d20bb41a54039842e0d8c604801701323294026402d800601d438587551e8200e401d821f03d605cc0c5805f025e075c01680bd19aa08ea01dcc9103d6017a01ccf410072087c1159251077e00fa01ccf4104ca0f1422e80bd00aa0e0c0c6812102b1001e0698007024900c60688038800f01e426c8003000e003c0988d3b0a520eac03b8319005d001e26c836302e6062c65d803b006201840408cf12422001c7f280968077080c07640318106018c098400782e632ec03086d9010200ec00781310186018c0f68046800705cc0c581e30062) (ReplayFast.packedGroup 4 0xd9434b8369001207a447f4011800e004410840138006068c002800b076e0c141df91ff007a4044006803d048500460198321084e1014027400d8002001c2de80b5009635d4685814f1b31002e00181a30016031c23080088017000c18c8010800b001415f800b0582003414e800700261a7406240138d46036c0084005800200140014011800e003c3be400d80f213640038003001e0c6469e400b8846001e0008003000e00161db800501b9001e000800b000e0044132800d0cee00140018319002a006c35081a5003a006408682950382483c094804b00250076225825b00fa01fc1448231003a00a444580c8803b0f2c35c813f0395006e0068015000e004460881e0802b001c24b80108017004400680030016096c04580068023001c1df8010802716f405a86068023000c00686bf070a0044005d133001500360028003001a00241c28013002a27ec61c8299062e0bd40fa832d15de18da00ac013000600140068009070a00742b9863722660d942d5802905362062009c3bf000d003600387d7001a001c1ee8005000e1b740a3400d80060e14006863700230d84189839c801b125c003400b8c6e15cc1b3852c800f0014003845f00120014003845f00ae000c18b82191f5607f40124009823e00040738a66800f000c0d28001000a)) (q (ReplayFast.packedGroup 3 0x68c52f80138026000400181a3000a069400380cb020226f2009c01700050046008921100050046008825b000606940d1809107860a5c0098243002e00c2009c00100f2000c0d28007016e16f4683400f801e0282008c0030346000c45c800f00060c5c0008a5f00160014705400b8002000c0d284b2800b000c0d18001000a002c08d825b0006024423883b701b9002e0d28002800b000c0d280050016000c189800d83460022005c00500160efc00982c10006068c00291ff2022006401e8011001a035c004896908c1004600982c123fe006401e800303460014808801500210066001822d000e22bc9088a80802b) (q (ReplayFast.packedGroup 2 0x2440f180dc801b000400181a30026297c12d80910002000c0d1801314be0694006801119aa001c14b829d00f201dc042400d83a6024400a82650022003400140158002074c04880030346006400a84e501ba02941b2400b8632002a00cc0030346004400bc3c30011005600a80050326025200ac0010006) (ReplayFast.packedGroup 1 0x70002003400740018006068c00880170002000c0d18a5f0026004400282650011001600181a3000a001c03c800b1a2d004e00080030346)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31679 : (runProg 6 (evenMask 217) (s31679,get4 s31679 0) p31679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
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
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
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
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h40 h60 h63 h64 h72 h76 h80 h84 h88 h98 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31679 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1030 84),Z5146,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1871,Z6048,Z1871,Z1871⟩,⟨Z2734,(R Z7227 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4194,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1215,Z5437,Z1215,Z1215⟩,⟨Z2197,Z6414,Z2197,Z2197⟩,⟨(R u113 Z2939 113),(R Z7509 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z472 12),Z4615,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1414,Z5587,Z1414,Z1414⟩,⟨(R u109 Z2317 109),Z6696,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3205 u128 128),(R (R (R Z7746 u40 40) u98 98) u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4847 u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1565 29),Z5733,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),Z6956,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1091,(R (R Z5186 u63 63) u127 127),Z1091,Z1091⟩,⟨Z1960,Z6134,Z1960,Z1960⟩,⟨Z2775,(R (R Z7266 u40 40) u104 104),Z2775,Z2775⟩⟩,⟨⟨Z267,Z4336,Z267,Z267⟩,⟨Z1307,Z5474,Z1307,Z1307⟩,⟨Z2221,(R Z6484 u88 88),Z2221,Z2221⟩,⟨Z2992,(R (R Z7580 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z512,(R (R Z4706 u63 63) u127 127),Z512,Z512⟩,⟨(R u29 Z1470 29),Z5619,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),Z6768,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,(R (R Z7803 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z807 80),(R (R (R Z4875 u63 63) u72 72) u127 127),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5778 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R (R (R Z6993 u40 40) u98 98) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1142 u88 88),Z5247,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6228,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R Z2812 u39 39) u63 63),Z7330,(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨Z308,Z4462,Z308,Z308⟩,⟨Z1353,Z5514,Z1353,Z1353⟩,⟨(R u60 Z2245 60),(R Z6543 u98 98),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3049 u124 124),(R (R Z7648 u88 88) u98 98),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4763 u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1493 93),Z5661,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2381,(R (R (R Z6840 u40 40) u98 98) u104 104),Z2381,Z2381⟩,Z3392⟩,⟨⟨(R Z906 u20 20),Z5091,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1789,Z5838,Z1789,Z1789⟩,⟨(R u49 Z2589 49),Z7046,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4047 u63 63) u72 72) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1190,Z5298,Z1190,Z1190⟩,⟨Z2157,Z6350,Z2157,Z2157⟩,⟨(R u64 Z2858 64),(R (R Z7362 u40 40) u104 104),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z365,Z4546,Z365,Z365⟩,⟨Z1391,(R (R Z5541 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2279,(R (R Z6604 u40 40) u104 104),Z2279,Z2279⟩,⟨(R u60 Z3066 60),Z7698,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4809 u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1527 93),Z5700,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6906,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3460⟩,⟨⟨(R u84 Z967 84),Z5117,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1832,(R Z5984 u88 88),Z1832,Z1832⟩,⟨(R Z2651 u20 20),(R (R Z7146 u40 40) u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z5156 u63 63) u127 127),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6060,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2750,(R Z7238 u98 98),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),Z4216,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1223 u20 20),(R (R Z5442 u63 63) u127 127),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2204,Z6422,Z2204,Z2204⟩,⟨(R u60 Z2958 60),(R (R Z7531 u40 40) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z491,Z4651,Z491,Z491⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5593,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2321 109),Z6724,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3209,(R (R Z7771 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z722,(R Z4852 u72 72),Z722,Z722⟩,⟨(R u93 Z1582 93),(R (R Z5742 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2518 113),(R (R (R Z6974 u40 40) u88 88) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3842,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1111,Z5208,Z1111,Z1111⟩,⟨(R Z1974 u104 104),Z6154,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2779,Z7275,Z2779,Z2779⟩⟩,⟨⟨Z290,Z4362,Z290,Z290⟩,⟨Z1329,(R (R Z5480 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2225,(R (R Z6502 u40 40) u104 104),Z2225,Z2225⟩,⟨(R Z2996 u124 124),(R (R Z7606 u40 40) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u12 Z518 12),Z4716,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1476 29),(R (R Z5624 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2338 45),Z6774,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3328,(R (R Z7808 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4894 u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5788 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z7006,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3990 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1146,Z5256,Z1146,Z1146⟩,⟨(R u45 Z2084 45),(R Z6247 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2820,(R Z7336 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R Z325 u39 39),Z4476,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1358,(R (R Z5520 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u12 Z2251 12),(R Z6560 u98 98),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u60 Z3054 60),(R (R (R Z7662 u40 40) u88 88) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4770 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1497 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),Z6852,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3417⟩,⟨⟨(R u84 Z921 84),Z5098,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u103 Z1798 103),(R (R Z5846 u63 63) u127 127),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2603 113),(R (R Z7087 u40 40) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4138,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1195 u88 88),Z5305,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2165,Z6366,Z2165,Z2165⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7372 u40 40) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4551 u63 63) u127 127),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1395,Z5554,Z1395,Z1395⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z6612 u40 40) u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R (R Z7707 u40 40) u104 104),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4816 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z5707 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2495 49),Z6911,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3465⟩,⟨⟨(R u84 Z971 84),Z5122,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1840 u40 40),(R (R Z5997 u40 40) u104 104),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u84 Z2667 84),(R Z7176 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5161,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1931,Z6078,Z1931,Z1931⟩,⟨Z2764,Z7245,Z2764,Z2764⟩⟩,⟨⟨Z244,(R (R Z4251 u63 63) u127 127),Z244,Z244⟩,⟨(R u29 Z1255 29),(R (R Z5453 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2211,Z6434,Z2211,Z2211⟩,⟨Z2965,(R (R Z7542 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z503,(R (R Z4671 u63 63) u127 127),Z503,Z503⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5601,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2325 109),Z6748,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3278 64),Z7779,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4858 u63 63) u72 72) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1604 u127 127),(R (R Z5752 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2523 49),(R Z6980 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1118,Z5220,Z1118,Z1118⟩,⟨(R u103 Z2016 103),Z6172,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2783,Z7284,Z2783,Z2783⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4368 u63 63) u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1336,(R (R Z5498 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2236,Z6518,Z2236,Z2236⟩,⟨(R u60 Z3008 60),(R Z7634 u88 88),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z531,(R (R Z4730 u63 63) u127 127),Z531,Z531⟩,⟨(R u93 Z1485 93),Z5638,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),(R (R Z6810 u40 40) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3351,Z7821,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4903 u63 63) u72 72) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1733,Z5800,Z1733,Z1733⟩,⟨(R Z2574 u98 98),(R (R Z7012 u40 40) u104 104),(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4006 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1154,(R (R Z5276 u63 63) u127 127),Z1154,Z1154⟩,⟨(R u109 Z2121 109),Z6258,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2835 u127 127),(R (R Z7345 u40 40) u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z343,(R (R Z4510 u63 63) u127 127),Z343,Z343⟩,⟨Z1370,Z5530,Z1370,Z1370⟩,⟨(R u12 Z2257 12),Z6576,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7667 u88 88),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4779 u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1502 29),Z5688,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6859 u40 40) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3437⟩,⟨⟨Z936,Z5106,Z936,Z936⟩,⟨Z1815,(R (R Z5856 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u113 Z2613 113),(R (R Z7108 u88 88) u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3651⟩⟩,⟨⟨⟨Z141,Z4163,Z141,Z141⟩,⟨(R Z1199 u88 88),(R (R Z5312 u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2178,Z6384,Z2178,Z2178⟩,⟨Z2893,Z7385,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z441 65),Z4563,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1406,Z5568,Z1406,Z1406⟩,⟨(R u45 Z2303 45),(R (R Z6622 u40 40) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7716,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4827 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),Z5715,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),(R (R Z6924 u40 40) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3491⟩,⟨⟨Z988,Z5133,Z988,Z988⟩,⟨Z1853,Z6004,Z1853,Z1853⟩,⟨Z2681,Z7181,Z2681,Z2681⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),Z5174,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1945 u40 40),Z6114,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2771,(R Z7255 u98 98),Z2771,Z2771⟩⟩,⟨⟨Z259,Z4326,Z259,Z259⟩,⟨(R u93 Z1292 93),Z5462,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2217,(R Z6460 u88 88),Z2217,Z2217⟩,⟨Z2982,(R Z7567 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4691 u63 63) u127 127),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u84 Z1450 84),Z5610,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2330 45),Z6757,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R (R Z7798 u40 40) u104 104),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4867 u63 63) u72 72) u127 127),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1638 80),Z5772,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2527 49),Z6987,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1128,Z5236,Z1128,Z1128⟩,⟨(R u103 Z2022 103),(R (R Z6202 u40 40) u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2787,(R Z7320 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z298,(R (R Z4420 u63 63) u127 127),Z298,Z298⟩,⟨Z1345,Z5504,Z1345,Z1345⟩,⟨Z2240,(R Z6534 u98 98),Z2240,Z2240⟩,⟨Z3045,(R Z7638 u88 88),Z3045,Z3045⟩⟩,⟨⟨Z555,(R Z4755 u72 72),Z555,Z555⟩,⟨(R u93 Z1489 93),(R (R Z5646 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2362 109),(R Z6829 u98 98),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3382⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5064,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,Z5809,Z1765,Z1765⟩,⟨(R u49 Z2579 49),Z7017,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4041 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,Z5283,Z1167,Z1167⟩,⟨Z2136,Z6278,Z2136,Z2136⟩,⟨Z2847,Z7351,Z2847,Z2847⟩⟩,⟨⟨(R Z347 u72 72),Z4531,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1383,Z5535,Z1383,Z1383⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6588,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 Z3062 60),(R Z7679 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4801 u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1507 29),Z5693,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u64 Z2447 64),Z6867,(R u64 Z2447 64),(R u64 Z2447 64)⟩,Z3454⟩,⟨⟨(R Z958 u20 20),Z5113,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1822,(R (R Z5868 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R (R Z7120 u40 40) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4184,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1205,(R (R Z5430 u63 63) u127 127),Z1205,Z1205⟩,⟨(R Z2186 u98 98),(R Z6404 u88 88),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u113 Z2927 113),(R Z7501 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z455,(R (R Z4588 u63 63) u127 127),Z455,Z455⟩,⟨Z1410,(R (R Z5580 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u109 Z2313 109),Z6664,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,(R (R (R Z7742 u40 40) u98 98) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4837 u63 63) u72 72) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),Z5720,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),Z6948,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3498⟩,⟨⟨(R u84 Z1023 84),Z5139,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1866 u98 98) u104 104),Z6024,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u113 Z2714 113),Z7212,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3758,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1031 84),(R (R Z5147 u63 63) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6050,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2744,(R (R (R Z7230 u40 40) u88 88) u104 104),Z2744,Z2744⟩⟩,⟨⟨(R u1 Z195 1),Z4198,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1216,Z5438,Z1216,Z1216⟩,⟨Z2198,Z6416,Z2198,Z2198⟩,⟨Z2942,(R (R Z7514 u40 40) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z475 12),Z4616,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1416 12),Z5588,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2318 109),Z6704,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3206 u128 128),(R Z7757 u98 98),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 Z710 80),(R (R (R Z4848 u63 63) u72 72) u127 127),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1567 29),Z5734,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R (R Z6963 u40 40) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,Z5188,Z1095,Z1095⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z6138 u40 40) u104 104),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2776,(R (R Z7267 u40 40) u104 104),Z2776,Z2776⟩⟩,⟨⟨Z281,Z4350,Z281,Z281⟩,⟨Z1321,Z5475,Z1321,Z1321⟩,⟨Z2222,(R Z6488 u88 88),Z2222,Z2222⟩,⟨(R Z2993 u124 124),(R (R (R Z7589 u40 40) u98 98) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4707 u63 63) u127 127),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1472 29),Z5620,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2335 45),Z6770,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3318,(R (R Z7804 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z813 80),(R Z4887 u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5782 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6996 u98 98),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3569⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3887,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z1143 u88 88),Z5249,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6238,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2816 103),(R Z7332 u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z321,(R (R Z4466 u63 63) u127 127),Z321,Z321⟩,⟨Z1354,Z5516,Z1354,Z1354⟩,⟨(R u12 Z2246 12),(R Z6544 u98 98),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R (R Z7652 u40 40) u88 88) u104 104),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4766 u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1494 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,(R Z6841 u98 98),Z2382,Z2382⟩,Z3393⟩,⟨⟨(R Z907 u20 20),Z5093,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1791 u39 39),(R (R Z5842 u63 63) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2590 49),(R Z7056 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4048 u63 63) u72 72) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1191,Z5299,Z1191,Z1191⟩,⟨Z2158,(R Z6356 u88 88),Z2158,Z2158⟩,⟨Z2867,Z7368,Z2867,Z2867⟩⟩,⟨⟨(R Z374 u16 16),Z4547,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1392,Z5546,Z1392,Z1392⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z6606 u40 40) u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z3067 60),Z7703,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4811 u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5701 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),(R Z6907 u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3462⟩,⟨⟨(R u84 Z968 84),Z5118,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1833,Z5988,Z1833,Z1833⟩,⟨Z2660,(R (R Z7147 u40 40) u104 104),Z2660,Z2660⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5158,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6062 u98 98),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2754,(R (R Z7240 u40 40) u104 104),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z232 65),Z4238,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1224 u20 20),Z5443,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2206,Z6424,Z2206,Z2206⟩,⟨(R u60 Z2959 60),(R (R Z7539 u40 40) u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z492,Z4666,Z492,Z492⟩,⟨(R u12 Z1425 12),Z5596,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2322 109),Z6726,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R (R Z7772 u40 40) u104 104),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z724,(R Z4854 u72 72),Z724,Z724⟩,⟨(R u93 Z1590 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),(R Z6975 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z5211,Z1114,Z1114⟩,⟨(R Z1975 u98 98),Z6156,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2780,Z7276,Z2780,Z2780⟩⟩,⟨⟨Z291,Z4364,Z291,Z291⟩,⟨Z1330,Z5490,Z1330,Z1330⟩,⟨Z2230,(R (R Z6504 u40 40) u104 104),Z2230,Z2230⟩,⟨(R Z2998 u124 124),(R (R Z7607 u40 40) u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4718 u63 63) u127 127),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1477 29),Z5633,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2339 45),Z6777,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3333,(R (R Z7809 u40 40) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R (R Z4897 u63 63) u72 72) u127 127),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5796,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3992 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1147 u88 88),(R (R Z5257 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2110 109),(R Z6248 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2823 103),(R Z7341 u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z340,Z4494,Z340,Z340⟩,⟨Z1360,Z5526,Z1360,Z1360⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6564 u98 98),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z3055 60),(R (R (R Z7663 u40 40) u88 88) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4772 u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1499 93),Z5674,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),(R (R Z6856 u40 40) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3432⟩,⟨⟨(R u84 Z922 84),(R (R Z5101 u63 63) u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1799,Z5848,Z1799,Z1799⟩,⟨(R u113 Z2604 113),(R Z7095 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4151,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1196 u88 88),(R (R Z5306 u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2166,Z6368,Z2166,Z2166⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R Z7374 u40 40) u104 104),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4552 u63 63) u127 127),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1396,Z5557,Z1396,Z1396⟩,⟨(R u45 Z2297 45),(R (R Z6614 u40 40) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3072 60),(R (R Z7708 u40 40) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4822 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),Z5708,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2497 49),Z6912,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3467⟩,⟨⟨Z979,Z5125,Z979,Z979⟩,⟨Z1842,(R (R Z5998 u40 40) u104 104),Z1842,Z1842⟩,⟨(R u84 Z2670 84),Z7177,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,Z5163,Z1042,Z1042⟩,⟨Z1941,Z6084,Z1941,Z1941⟩,⟨Z2768,(R (R (R Z7249 u40 40) u98 98) u104 104),Z2768,Z2768⟩⟩,⟨⟨Z247,(R (R Z4252 u63 63) u127 127),Z247,Z247⟩,⟨(R u93 Z1281 93),Z5455,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2212,Z6440,Z2212,Z2212⟩,⟨Z2971,(R (R Z7543 u40 40) u104 104),Z2971,Z2971⟩⟩,⟨⟨Z504,(R (R Z4672 u63 63) u127 127),Z504,Z504⟩,⟨Z1440,Z5603,Z1440,Z1440⟩,⟨(R u109 Z2326 109),(R Z6752 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3279 64),Z7780,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4862 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1606,(R (R Z5760 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u49 Z2524 49),Z6983,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1119,(R (R Z5221 u63 63) u127 127),Z1119,Z1119⟩,⟨(R u103 Z2019 103),Z6182,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2784,Z7290,Z2784,Z2784⟩⟩,⟨⟨(R Z295 u72 72),Z4384,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1337,Z5499,Z1337,Z1337⟩,⟨Z2237,Z6520,Z2237,Z2237⟩,⟨(R u60 Z3009 60),(R (R (R Z7635 u40 40) u88 88) u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z550,(R (R Z4731 u63 63) u127 127),Z550,Z550⟩,⟨(R u93 Z1486 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),(R Z6818 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3352,Z7830,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5058,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,(R (R Z5801 u63 63) u127 127),Z1735,Z1735⟩,⟨Z2575,(R (R Z7013 u40 40) u104 104),Z2575,Z2575⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4012 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1155,Z5279,Z1155,Z1155⟩,⟨(R u109 Z2122 109),(R (R Z6262 u40 40) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2840,Z7346,Z2840,Z2840⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4512 u63 63) u127 127),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1374,(R (R Z5531 u63 63) u127 127),Z1374,Z1374⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6578,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7668 u88 88),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R u12 Z575 12),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1503 29),Z5689,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2421 109),(R (R Z6860 u40 40) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3439⟩,⟨⟨Z953,Z5109,Z953,Z953⟩,⟨Z1818,(R (R Z5859 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4167,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1200,Z5420,Z1200,Z1200⟩,⟨(R Z2183 u98 98),Z6386,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u49 Z2895 49),Z7386,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4576,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,Z5570,Z1407,Z1407⟩,⟨(R u45 Z2304 45),(R (R Z6624 u40 40) u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7733 u40 40) u98 98) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z671,(R Z4828 u72 72),Z671,Z671⟩,⟨(R u93 Z1536 93),(R (R Z5716 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2507 113),Z6926,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3493⟩,⟨⟨(R u84 Z1017 84),Z5136,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1854,Z6008,Z1854,Z1854⟩,⟨(R u49 Z2682 49),Z7183,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3800,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),Z5176,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1946 u40 40),Z6118,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2772,(R (R Z7257 u40 40) u104 104),Z2772,Z2772⟩⟩,⟨⟨Z261,Z4331,Z261,Z261⟩,⟨(R u93 Z1293 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2218,(R (R (R Z6462 u40 40) u88 88) u104 104),Z2218,Z2218⟩,⟨Z2989,(R (R Z7568 u88 88) u98 98),Z2989,Z2989⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4692 u63 63) u127 127),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5612,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2331 45),Z6759,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R (R Z7799 u40 40) u104 104),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4871 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1644 80),(R (R Z5773 u63 63) u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2528 49),Z6988,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1131,Z5240,Z1131,Z1131⟩,⟨(R (R u103 Z2024 103) u104 104),Z6206,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R Z2808 u39 39) u63 63),(R Z7322 u98 98),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨(R Z299 u72 72),Z4432,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1347,(R (R Z5505 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2241,(R Z6536 u98 98),Z2241,Z2241⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7640 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z556,(R Z4756 u72 72),Z556,Z556⟩,⟨(R u93 Z1490 93),Z5648,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2363 109),(R (R Z6831 u40 40) u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3384⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5069,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1773,(R (R Z5810 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u49 Z2586 49),Z7018,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4042 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1169,(R (R Z5284 u63 63) u127 127),Z1169,Z1169⟩,⟨Z2150,Z6280,Z2150,Z2150⟩,⟨(R u64 Z2849 64),(R (R (R Z7354 u40 40) u98 98) u104 104),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z354,Z4534,Z354,Z354⟩,⟨Z1388,Z5536,Z1388,Z1388⟩,⟨Z2269,Z6592,Z2269,Z2269⟩,⟨(R u64 (R u60 Z3063 60) 64),(R (R (R Z7689 u40 40) u98 98) u104 104),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4802 u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1508 29),Z5694,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6893 u40 40) u104 104),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3455⟩,⟨⟨(R Z959 u20 20),(R (R Z5114 u63 63) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1826,(R (R Z5871 u63 63) u127 127),Z1826,Z1826⟩,⟨Z2626,(R (R (R Z7129 u40 40) u98 98) u104 104),Z2626,Z2626⟩,Z3672⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4186 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1209,Z5432,Z1209,Z1209⟩,⟨(R Z2187 u98 98),Z6408,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u113 Z2928 113),(R (R Z7502 u88 88) u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,Z4595,Z459,Z459⟩,⟨Z1411,Z5582,Z1411,Z1411⟩,⟨(R u109 Z2314 109),Z6666,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3169 64),(R (R (R Z7743 u40 40) u98 98) u104 104),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4838 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),Z5723,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),(R (R Z6951 u40 40) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3500⟩,⟨⟨(R u84 Z1024 84),Z5141,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1867 u98 98) u104 104),Z6034,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u113 Z2719 113),(R (R Z7219 u40 40) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1035 84),Z5150,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 Z1905 109),(R Z6055 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2748,(R Z7231 u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z221 65),Z4202,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1217,Z5439,Z1217,Z1217⟩,⟨Z2199,(R (R Z6418 u40 40) u104 104),Z2199,Z2199⟩,⟨Z2946,Z7517,Z2946,Z2946⟩⟩,⟨⟨Z478,(R (R Z4619 u63 63) u127 127),Z478,Z478⟩,⟨(R u60 Z1417 60),Z5589,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2319 109),Z6718,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3207 u128 128),(R (R Z7769 u40 40) u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4849 u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1580 93),Z5736,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),(R Z6971 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3527⟩⟩,⟨⟨⟨Z35,Z3825,Z35,Z35⟩,⟨Z1107,(R (R Z5189 u63 63) u127 127),Z1107,Z1107⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z6140 u40 40) u104 104),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2777,(R (R Z7269 u40 40) u104 104),Z2777,Z2777⟩⟩,⟨⟨Z282,Z4354,Z282,Z282⟩,⟨Z1322,Z5476,Z1322,Z1322⟩,⟨Z2223,(R Z6496 u98 98),Z2223,Z2223⟩,⟨(R Z2994 u124 124),(R (R Z7597 u40 40) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4708 u63 63) u127 127),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1473 29),Z5621,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),(R (R Z6771 u40 40) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3321,(R (R Z7805 u40 40) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z819 80),(R (R (R Z4888 u63 63) u72 72) u127 127),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5784,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z7001 u40 40) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3570⟩⟩,⟨⟨⟨Z88,(R Z3980 u72 72),Z88,Z88⟩,⟨(R Z1144 u88 88),Z5253,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2029 103),Z6242,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2817,(R (R Z7333 u88 88) u98 98),Z2817,Z2817⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4467 u63 63) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1355,Z5517,Z1355,Z1355⟩,⟨(R u12 Z2249 12),(R Z6548 u98 98),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3051 u127 127),(R (R (R Z7660 u40 40) u88 88) u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4767 u63 63) u72 72) u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1495 93),Z5667,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),(R Z6846 u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3395⟩,⟨⟨Z908,Z5096,Z908,Z908⟩,⟨(R u103 Z1796 103),Z5843,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2591 49),Z7057,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1192,Z5301,Z1192,Z1192⟩,⟨Z2159,Z6358,Z2159,Z2159⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z7370 u40 40) u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4548,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1393,Z5547,Z1393,Z1393⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z6608 u40 40) u104 104),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R (R Z7705 u40 40) u104 104),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R (R Z4812 u63 63) u72 72) u127 127),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1529 93),Z5703,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2491 49),(R (R Z6909 u40 40) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3463⟩,⟨⟨(R u84 Z969 84),Z5120,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1834,(R Z5992 u98 98),Z1834,Z1834⟩,⟨(R u84 Z2661 84),(R (R Z7148 u40 40) u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1039 84),Z5159,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1917 109),(R (R Z6070 u40 40) u104 104),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2762,Z7241,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z233 65),Z4247,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1226 u20 20),Z5445,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2207,Z6426,Z2207,Z2207⟩,⟨(R u60 Z2961 60),(R (R Z7540 u40 40) u104 104),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z495,Z4667,Z495,Z495⟩,⟨(R u60 Z1426 60),(R (R Z5597 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2323 109),(R (R Z6740 u40 40) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R (R Z7773 u40 40) u104 104),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4855 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1591 93),Z5748,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),(R Z6976 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3855,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1116,Z5213,Z1116,Z1116⟩,⟨(R (R Z1976 u98 98) u104 104),Z6160,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2781,Z7280,Z2781,Z2781⟩⟩,⟨⟨Z292,(R (R Z4366 u63 63) u127 127),Z292,Z292⟩,⟨Z1333,Z5492,Z1333,Z1333⟩,⟨Z2231,Z6506,Z2231,Z2231⟩,⟨Z2999,(R (R Z7608 u40 40) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4719 u63 63) u127 127),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1483 29),Z5636,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2356 109),(R (R Z6798 u40 40) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3337,(R (R Z7813 u40 40) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4899 u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1723,Z5797,Z1723,Z1723⟩,⟨(R u113 Z2555 113),(R (R Z7010 u40 40) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3994 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z5259,Z1148,Z1148⟩,⟨(R u109 Z2115 109),Z6252,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2829 103),(R Z7343 u98 98),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z341 103),Z4496,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1368,Z5527,Z1368,Z1368⟩,⟨(R u60 Z2254 60),(R (R Z6570 u40 40) u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3056 60),(R (R (R Z7664 u40 40) u88 88) u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4773 u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1500,Z5675,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6857 u40 40) u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3433⟩,⟨⟨(R u84 Z923 84),Z5102,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u103 Z1808 103),(R (R Z5849 u63 63) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2605 113),(R (R Z7099 u40 40) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4155,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1197 u88 88),Z5308,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2174,(R (R Z6370 u40 40) u104 104),Z2174,Z2174⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R Z7375 u40 40) u104 104),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4555,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,(R (R Z5558 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u45 Z2298 45),(R (R Z6616 u40 40) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7709 u40 40) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),Z5711,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2501 49),Z6913,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3488⟩,⟨⟨Z980,(R (R Z5126 u63 63) u127 127),Z980,Z980⟩,⟨(R Z1843 u40 40),(R (R Z5999 u40 40) u104 104),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u84 Z2673 84),(R Z7178 u98 98),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),(R (R Z5164 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1942,Z6086,Z1942,Z1942⟩,⟨Z2769,(R Z7250 u98 98),Z2769,Z2769⟩⟩,⟨⟨Z250,Z4314,Z250,Z250⟩,⟨(R u93 Z1286 93),Z5458,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2213,Z6444,Z2213,Z2213⟩,⟨Z2978,(R (R Z7544 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨Z505,Z4679,Z505,Z505⟩,⟨(R u84 Z1441 84),Z5606,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2328 109),Z6753,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3280 64),Z7784,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4863 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u64 Z1624 64),Z5769,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2525 49),(R (R Z6984 u40 40) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1121,Z5224,Z1121,Z1121⟩,⟨(R u103 Z2020 103),Z6190,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2785,Z7307,Z2785,Z2785⟩⟩,⟨⟨(R Z296 u72 72),Z4406,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1342,Z5501,Z1342,Z1342⟩,⟨Z2238,Z6524,Z2238,Z2238⟩,⟨(R Z3025 u63 63),(R Z7636 u88 88),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z551,(R (R Z4732 u63 63) u127 127),Z551,Z551⟩,⟨(R u93 Z1487 93),Z5643,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),(R (R (R Z6821 u40 40) u88 88) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3357,Z7840,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5060,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,(R (R Z5806 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u49 Z2576 49),(R (R Z7014 u40 40) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4030 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1158,Z5280,Z1158,Z1158⟩,⟨(R u109 Z2128 109),(R (R Z6264 u40 40) u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2844,Z7348,Z2844,Z2844⟩⟩,⟨⟨(R u103 Z345 103),Z4515,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1380,Z5532,Z1380,Z1380⟩,⟨(R u12 Z2260 12),Z6580,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u60 Z3060 60),(R Z7671 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4799 u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1505 29),Z5691,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6861 u40 40) u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3451⟩,⟨⟨Z954,Z5110,Z954,Z954⟩,⟨Z1820,(R (R Z5862 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u113 Z2615 113),(R Z7111 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4182,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1203,Z5425,Z1203,Z1203⟩,⟨(R Z2184 u98 98),Z6394,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u49 Z2908 49),Z7395,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4583,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1408,(R (R Z5571 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u45 Z2306 45),Z6638,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7734 u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4831 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1552,Z5718,Z1552,Z1552⟩,⟨(R u113 Z2508 113),Z6927,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3495⟩,⟨⟨(R u84 Z1018 84),(R (R Z5137 u63 63) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1864,Z6016,Z1864,Z1864⟩,⟨(R u113 Z2708 113),Z7186,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3818,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),(R (R Z5177 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1948 u40 40),(R Z6123 u88 88),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2773,Z7258,Z2773,Z2773⟩⟩,⟨⟨Z262,Z4332,Z262,Z262⟩,⟨(R u93 Z1299 93),Z5468,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2219,(R (R (R Z6464 u40 40) u88 88) u104 104),Z2219,Z2219⟩,⟨Z2990,(R (R (R Z7570 u40 40) u88 88) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R Z509 u76 76),Z4704,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z5616 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),Z6766,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3284 64),(R (R Z7800 u40 40) u104 104),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z776,(R Z4872 u72 72),Z776,Z776⟩,⟨(R (R Z1654 u88 88) u128 128),Z5774,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2529 49),Z6989,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1139,Z5245,Z1139,Z1139⟩,⟨(R (R u103 Z2025 103) u104 104),Z6208,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2810 u39 39),Z7323,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z300,Z4442,Z300,Z300⟩,⟨Z1348,(R (R Z5508 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2242,(R (R (R Z6538 u40 40) u98 98) u104 104),Z2242,Z2242⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7641 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z557,(R Z4757 u72 72),Z557,Z557⟩,⟨(R u93 Z1491 93),(R (R Z5649 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),Z6832,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3385⟩,⟨⟨Z883,(R (R Z5072 u63 63) u127 127),Z883,Z883⟩,⟨Z1774,(R (R Z5813 u63 63) u127 127),Z1774,Z1774⟩,⟨(R u49 Z2587 49),Z7025,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4043 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1172,Z5296,Z1172,Z1172⟩,⟨Z2151,Z6284,Z2151,Z2151⟩,⟨Z2853,(R Z7355 u98 98),Z2853,Z2853⟩⟩,⟨⟨Z356,Z4536,Z356,Z356⟩,⟨Z1389,Z5538,Z1389,Z1389⟩,⟨Z2270,Z6596,Z2270,Z2270⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7690 u98 98),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4804 u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5697 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2468 80),Z6894,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3456⟩,⟨⟨(R Z960 u20 20),Z5115,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1827,Z5954,Z1827,Z1827⟩,⟨Z2628,(R (R Z7137 u40 40) u104 104),Z2628,Z2628⟩,Z3674⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4187 u63 63) u127 127),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1210,Z5434,Z1210,Z1210⟩,⟨(R Z2188 u98 98),(R Z6410 u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u113 Z2933 113),(R (R (R Z7504 u40 40) u88 88) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z462 12),Z4599,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1412,(R (R Z5583 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u109 Z2315 109),Z6668,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3183,(R (R (R Z7744 u40 40) u98 98) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z696,(R Z4839 u72 72),Z696,Z696⟩,⟨(R u29 Z1556 29),(R (R Z5724 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),Z6952,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3501⟩,⟨⟨(R u84 Z1025 84),Z5142,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1869 u104 104),Z6036,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2720 113),Z7220,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5153,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u109 Z1906 109),(R Z6056 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2749,(R Z7235 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z226 65),Z4206,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1221,Z5441,Z1221,Z1221⟩,⟨Z2203,(R (R Z6420 u40 40) u104 104),Z2203,Z2203⟩,⟨(R u60 Z2950 60),(R (R (R Z7523 u40 40) u98 98) u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z484,(R (R Z4620 u63 63) u127 127),Z484,Z484⟩,⟨(R u60 Z1420 60),Z5591,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2320 109),(R (R Z6723 u40 40) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3208 u128 128),(R (R Z7770 u40 40) u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4850 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1581 93),(R (R Z5737 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),(R (R Z6972 u88 88) u98 98),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,(R (R Z5192 u63 63) u127 127),Z1108,Z1108⟩,⟨(R (R Z1973 u98 98) u104 104),Z6142,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2778,(R (R Z7270 u40 40) u104 104),Z2778,Z2778⟩⟩,⟨⟨Z283,Z4356,Z283,Z283⟩,⟨Z1327,Z5479,Z1327,Z1327⟩,⟨Z2224,Z6500,Z2224,Z2224⟩,⟨(R Z2995 u124 124),(R (R Z7605 u40 40) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u12 Z517 12),Z4714,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1474 29),Z5623,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),Z6772,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3325,(R (R Z7806 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R (R Z4893 u63 63) u72 72) u127 127),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5785 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z7003,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3982 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1145 u88 88),Z5254,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2083,Z6244,Z2083,Z2083⟩,⟨(R u103 Z2819 103),(R (R (R Z7335 u40 40) u88 88) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z324 u39 39),Z4472,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1356,Z5519,Z1356,Z1356⟩,⟨(R u60 Z2250 60),(R Z6556 u98 98),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R (R (R Z7661 u40 40) u88 88) u104 104),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4769 u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1496 93),Z5668,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),(R (R Z6848 u40 40) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3397⟩,⟨⟨(R u84 Z920 84),Z5097,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u103 Z1797 103),Z5845,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2602 113),(R (R Z7060 u40 40) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,(R (R Z5302 u63 63) u127 127),Z1193,Z1193⟩,⟨Z2162,(R Z6362 u98 98),Z2162,Z2162⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7371 u40 40) u104 104),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4550 u63 63) u127 127),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1394,(R (R Z5550 u63 63) u127 127),Z1394,Z1394⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z6610 u40 40) u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R (R Z7706 u40 40) u104 104),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4815 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1530 93),(R (R Z5704 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2494 49),Z6910,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3464⟩,⟨⟨(R u84 Z970 84),Z5121,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1838,Z5996,Z1838,Z1838⟩,⟨(R u84 Z2664 84),Z7175,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5160,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1924,(R (R Z6072 u40 40) u104 104),Z1924,Z1924⟩,⟨Z2763,Z7243,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4250 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,Z5449,Z1254,Z1254⟩,⟨Z2209,Z6428,Z2209,Z2209⟩,⟨(R u60 Z2962 60),(R (R Z7541 u40 40) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z502,(R (R Z4670 u63 63) u127 127),Z502,Z502⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5599,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2324 109),Z6741,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R (R Z7774 u40 40) u104 104),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4857 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5749 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,(R Z6979 u88 88),Z2522,Z2522⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1117,Z5218,Z1117,Z1117⟩,⟨(R u103 Z2015 103),Z6170,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2782,Z7281,Z2782,Z2782⟩⟩,⟨⟨Z293,(R (R Z4367 u63 63) u127 127),Z293,Z293⟩,⟨Z1335,(R (R Z5493 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2235,Z6512,Z2235,Z2235⟩,⟨(R u60 Z3007 60),(R (R Z7633 u88 88) u98 98),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z524,(R (R Z4720 u63 63) u127 127),Z524,Z524⟩,⟨(R u93 Z1484 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),Z6809,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3339,Z7820,Z3339,Z3339⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R (R Z4900 u63 63) u72 72) u127 127),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1725,Z5798,Z1725,Z1725⟩,⟨(R u113 Z2557 113),(R (R Z7011 u40 40) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3996 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1152,(R (R Z5267 u63 63) u127 127),Z1152,Z1152⟩,⟨(R u109 Z2116 109),(R Z6256 u98 98),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2832 103),Z7344,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z342 103),Z4506,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1369,Z5528,Z1369,Z1369⟩,⟨(R u12 Z2255 12),(R (R Z6572 u40 40) u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R (R (R Z7665 u40 40) u88 88) u104 104),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4775 u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1501 29),(R (R Z5679 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2412 109),(R (R Z6858 u40 40) u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3434⟩,⟨⟨Z934,Z5104,Z934,Z934⟩,⟨(R u103 Z1809 103),(R (R Z5852 u63 63) u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2612 113),(R Z7107 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3649⟩⟩,⟨⟨⟨Z139,Z4162,Z139,Z139⟩,⟨(R Z1198 u88 88),(R (R Z5309 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2175,(R (R Z6372 u40 40) u104 104),Z2175,Z2175⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z7381,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4556,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1402,Z5567,Z1402,Z1402⟩,⟨(R u45 Z2302 45),(R (R Z6620 u40 40) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7710 u40 40) u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4826 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),Z5713,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),Z6914,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3489⟩,⟨⟨Z981,Z5129,Z981,Z981⟩,⟨Z1852,(R (R Z6000 u40 40) u104 104),Z1852,Z1852⟩,⟨(R Z2675 u124 124),(R (R Z7180 u40 40) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),Z5173,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,Z6106,Z1943,Z1943⟩,⟨Z2770,(R Z7254 u98 98),Z2770,Z2770⟩⟩,⟨⟨Z251,Z4318,Z251,Z251⟩,⟨(R u93 Z1287 93),Z5460,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2214,(R Z6452 u88 88),Z2214,Z2214⟩,⟨Z2979,Z7547,Z2979,Z2979⟩⟩,⟨⟨(R Z506 u76 76),Z4687,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u84 Z1444 84),(R (R Z5607 u63 63) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2329,(R (R Z6756 u40 40) u104 104),Z2329,Z2329⟩,⟨(R u64 (R u60 Z3281 60) 64),(R (R Z7797 u40 40) u104 104),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4864 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1627 u16 16),Z5770,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2526 49),Z6986,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1127,(R (R Z5234 u63 63) u127 127),Z1127,Z1127⟩,⟨(R u103 Z2021 103),(R Z6196 u98 98),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2786,(R (R Z7312 u40 40) u104 104),Z2786,Z2786⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4418 u63 63) u127 127),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1343,(R (R Z5502 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2239,Z6528,Z2239,Z2239⟩,⟨Z3041,(R Z7637 u88 88),Z3041,Z3041⟩⟩,⟨⟨Z554,(R Z4751 u72 72),Z554,Z554⟩,⟨(R u93 Z1488 93),Z5645,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2361 109),(R Z6822 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5061,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,Z5807,Z1737,Z1737⟩,⟨(R u49 Z2578 49),Z7016,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4034 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1160,Z5281,Z1160,Z1160⟩,⟨Z2133,Z6270,Z2133,Z2133⟩,⟨(R u64 Z2845 64),Z7350,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u103 Z346 103),Z4527,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1381,Z5533,Z1381,Z1381⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6586,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3061 60),(R Z7676 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4800 u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1506 29),(R (R Z5692 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z6863,Z2435,Z2435⟩,Z3452⟩,⟨⟨(R Z957 u20 20),Z5111,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1821,(R (R Z5865 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2616 113),(R Z7116 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4183,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1204,Z5427,Z1204,Z1204⟩,⟨Z2185,(R Z6402 u88 88),Z2185,Z2185⟩,⟨(R u113 Z2921 113),(R (R Z7493 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4587 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1409,(R (R Z5576 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u45 Z2312 45),Z6644,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7741 u40 40) u98 98) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4836 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1553,Z5719,Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z6930,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3496⟩,⟨⟨(R u84 Z1019 84),Z5138,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1865 u98 98) u104 104),Z6020,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u113 Z2713 113),(R (R Z7207 u40 40) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),(R (R Z5182 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1949,Z6128,Z1949,Z1949⟩,⟨Z2774,(R (R Z7265 u40 40) u104 104),Z2774,Z2774⟩⟩,⟨⟨Z263,Z4334,Z263,Z263⟩,⟨Z1304,(R (R Z5472 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2220,(R Z6476 u88 88),Z2220,Z2220⟩,⟨Z2991,(R Z7576 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4705 u63 63) u127 127),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1469 29),Z5618,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2333 45),(R Z6767 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R Z3288 u63 63) 64),(R (R Z7801 u40 40) u104 104),(R u64 (R Z3288 u63 63) 64),(R u64 (R Z3288 u63 63) 64)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4874 u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5777,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6990,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,(R (R Z5246 u63 63) u127 127),Z1140,Z1140⟩,⟨(R (R u103 Z2026 103) u104 104),Z6210,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R Z2811 u39 39) u63 63),Z7326,(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩,⟨⟨Z305,Z4454,Z305,Z305⟩,⟨Z1349,Z5510,Z1349,Z1349⟩,⟨Z2244,(R (R (R Z6540 u40 40) u98 98) u104 104),Z2244,Z2244⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R (R Z7644 u40 40) u88 88) u98 98) u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4761 u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z5652 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2365 109),Z6834,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3390⟩,⟨⟨Z901,Z5090,Z901,Z901⟩,⟨(R Z1788 u39 39),(R (R Z5816 u63 63) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),(R (R Z7045 u40 40) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4046 u63 63) u72 72) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1186,(R (R Z5297 u63 63) u127 127),Z1186,Z1186⟩,⟨Z2156,Z6288,Z2156,Z2156⟩,⟨(R u64 Z2855 64),(R Z7360 u98 98),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z359,Z4538,Z359,Z359⟩,⟨Z1390,Z5540,Z1390,Z1390⟩,⟨Z2273,(R (R Z6602 u40 40) u104 104),Z2273,Z2273⟩,⟨(R u64 (R u60 Z3065 60) 64),(R (R Z7697 u40 40) u104 104),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4808 u72 72),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1510 29),Z5698,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2474 80),(R Z6905 u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3458⟩,⟨⟨Z962,Z5116,Z962,Z962⟩,⟨Z1828,Z5980,Z1828,Z1828⟩,⟨(R u60 Z2645 60),(R (R Z7145 u40 40) u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3675⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4188 u63 63) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1211,Z5436,Z1211,Z1211⟩,⟨Z2189,(R Z6412 u98 98),Z2189,Z2189⟩,⟨(R u113 Z2934 113),(R Z7505 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z471 12),Z4608,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1413,(R (R Z5586 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z6692,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3202,(R (R (R Z7745 u40 40) u98 98) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u80 Z708 80),(R Z4840 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1564 29),Z5732,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),Z6954,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3503⟩,⟨⟨(R u84 Z1029 84),Z5144,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1870 u98 98) u104 104),Z6046,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2731,Z7225,Z2731,Z2731⟩,Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31679 ok31679)
