import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s33976 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 129755660517446) (lf 57349)) (node (lf 56628540203047) (lf 711654508266242076) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834057990151) (lf 16107143280) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 1130534361507938372) (lf 7047274535) (lf 7047274535))) (node (node (lf 145136138895364) (lf 10939924604) (lf 140749837041720) (lf 145136138895364)) (node (lf 25841409253391) (lf 810734799580200990) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192781) (lf 10403037198) (lf 62128917192781) (lf 62128917192781)) (node (lf 131957436268718) (lf 81372987424776) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 783713206178758790) (lf 954862082686738484) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508519) (lf 116559775957036) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798001593970114710) (lf 1107967979960582166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852597337) (lf 972855590743572494) (lf 7852597337) (lf 7852597337))) (node (node (lf 5972860937) (lf 1080949682140479516) (lf 5972860937) (lf 5972860937)) (node (lf 4094074925) (lf 131953610063926) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 1130531060959739942) (lf 6376054815) (lf 6376054815)) (node (lf 3309861) (lf 7969822184643240591382) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3260771) (lf 135254426697816) (lf 1335443)) (node (lf 12416508041) (lf 8855220867485170778140) (lf 12416508041) (lf 12416508041)) (node (lf 15638143113) (lf 137997836484616) (lf 15638143113) (lf 15638143113)) (node (lf 1908841) (lf 1130537660177088582) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 954870333855924252) (lf 1099005860212703312) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 954849988058923038) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158341) (lf 1107970730014720014) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303419363565) (lf 129751499767816) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7748434236364146507923) (lf 112161125417036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 8265006131814288850990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866687700) (lf 1269840) (lf 123159866687700) (lf 123159866687700)) (node (lf 14020088513050138345532) (lf 108861583835156) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10478020865789331144716) (lf 918828891647868972) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309039) (lf 8855401031261475225664) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668572) (lf 138001997414448) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211569) (lf 11006509092) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 8781397866791225835556) (lf 11074084997)) (node (lf 11611234443) (lf 918820094212669468) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 1130534357481406472) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792478797) (lf 138005219033168) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95118293082253) (lf 783720904101576748) (lf 1153052362060709992) (lf 95118293082253)) (node (lf 16308953267) (lf 10604216350) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771093) (lf 972862741596012564) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 8560262102494514708488) (lf 2007157) (lf 2007157))) (node (node (lf 954848892909928580) (lf 117653516173379) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288719541) (lf 131953073193006) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 2097307) (lf 1827019) (lf 1827019)) (node (lf 3416479) (lf 891794095449096212) (lf 3416479) (lf 3416479))) (node (node (lf 10551960982613777399822) (lf 1080962876280012852) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187618913452080) (lf 1008918475039309900) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892515) (lf 138005219033136) (lf 1892515) (lf 1892515)) (node (lf 3506497) (lf 17181229094) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764852231) (lf 107213927612460) (lf 129749620490288) (lf 4764852231)) (node (lf 103915460010125) (lf 1080949680798302236) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097464460) (lf 882790748511567884) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057627309) (lf 1108013062084804712) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 43433863667727) (lf 13087637548) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322573461) (lf 8855301941074556616748) (lf 134702322573461) (lf 134702322573461)) (node (lf 103366625961301253300994070) (lf 137998776008726) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986798679) (lf 7305586271203111387150) (lf 7986798679) (lf 7986798679))) (node (node (lf 118208171532423) (lf 14362894422) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 116560312827956) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 1130537657895387172) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 118757322850326) (lf 3211535) (lf 3211535))) (node (node (lf 1351717) (lf 131951059927118) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 8855401042256591503444) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 1130537659237564472) (lf 7852564517) (lf 7852564517)) (node (lf 3359055) (lf 129754720993336) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1106053) (lf 3473755) (lf 17181491270) (lf 1106053)) (node (lf 10847144912192639614982) (lf 711654511353249820) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503909063) (lf 129752774959212) (lf 15503909063) (lf 15503909063)) (node (lf 7986798631) (lf 1130538759554515012) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731907717) (lf 1597584) (lf 1153056756886061112) (lf 9731907717)) (node (lf 91277957943850287122169894) (lf 7084369466302363254814) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513271053890756686) (lf 828747553117241358) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856946281) (lf 6124994647185017716744) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724123619464) (lf 12080144436) (lf 79724123619464) (lf 79724123619464)) (node (lf 93694038668630720082395158) (lf 8855446056262632734764) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401685) (lf 11141341222) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338862825528) (lf 972855590743834638) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10330573028832359645192) (lf 783713206245113886) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 8389107757) (lf 918839885421969472) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 1130534359494672422) (lf 14967038111) (lf 14967038111)) (node (lf 3227943) (lf 8560181045397803286550) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3228009) (lf 134155988795496) (lf 872488965)) (node (lf 15637880997) (lf 8264952078723155656732) (lf 15637880997) (lf 15637880997)) (node (lf 1044953874094915720) (lf 1130511267736879112) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1908967) (lf 118757658394704) (lf 1908967) (lf 1908967))) (node (node (lf 42333143932933) (lf 89620667662364) (lf 1099009158747635792) (lf 42333143932933)) (node (lf 62126769446957) (lf 7896161313535881281566) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135043605) (lf 10403086356) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507124990184) (lf 17180983304) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5704491029) (lf 963882476215304259) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651826838) (lf 918829986730311726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 14496784472) (lf 778323) (lf 778323)) (node (lf 17248944320) (lf 129752305074196) (lf 17248944320) (lf 17248944320))) (node (node (lf 85837127663780156267462668) (lf 1080958478233501740) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 1080969472007602240) (lf 12953575599) (lf 12953575599)) (node (lf 876645) (lf 138003205521456) (lf 876645) (lf 876645)) (node (lf 3391797) (lf 134151425392676) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 7969885242734605287460) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 85770229104668) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 140747891343368) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 1130533263338471512) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112710479093893) (lf 864785690750451747) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638579221) (lf 7084360466799689891884) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834406036) (lf 1062934734143586324) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389566517) (lf 9395634188) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087519248516) (lf 639043) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105565532897460) (lf 819754096549871668) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056403) (lf 137999715532836) (lf 2056403) (lf 2056403)) (node (lf 3547567) (lf 8560262109091584475156) (lf 3547567) (lf 3547567))) (node (node (lf 999886538786652302) (lf 100065222443062) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151800) (lf 13691224140) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 891813891691561016) (lf 1990851) (lf 1990851)) (node (lf 3195205) (lf 655408) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9597689991) (lf 105564056191040) (lf 1062977062656868400) (lf 9597689991)) (node (lf 846771849111306380) (lf 7084324430306089467934) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028331806791) (lf 972862741059141644) (lf 61028331806791) (lf 61028331806791)) (node (lf 1080994218401956012) (lf 1130534364192292972) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 87420906365067) (lf 95668451000366) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025317) (lf 7822338316140471222316) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 891797948437413910) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805189939383) (lf 9529851918) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 963857191810515078) (lf 131952335093872) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466539) (lf 1080962874937835572) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 137999849750566) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 134150485868566) (lf 3375389) (lf 3375389))) (node (node (lf 10773348927598900822020) (lf 14228258900) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940561512599404548) (lf 1008922873085821012) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638241477) (lf 140754334187576) (lf 15638241477) (lf 15638241477)) (node (lf 3211601) (lf 108864805060676) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 15972810832) (lf 1597573)) (node (lf 12282290311) (lf 7084324429206577840156) (lf 12282290311) (lf 12282290311)) (node (lf 15637995717) (lf 698139315229851656) (lf 15637995717) (lf 15637995717)) (node (lf 15638257863) (lf 138001997496390) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 878297595318222876) (lf 9076770970644182138950) (lf 1006739467)) (node (lf 105015105872015) (lf 7822284265248361283614) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430150867) (lf 891797947900542990) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913457) (lf 91268592222216) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 13087719478) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 131952938975276) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288981) (lf 12349300792) (lf 6510288981) (lf 6510288981)) (node (lf 1024123) (lf 1153040261392826382) (lf 1024123) (lf 1024123))) (node (node (lf 237595) (lf 86871082909726) (lf 237595) (lf 237595)) (node (lf 12953559197) (lf 1008911876090347584) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457348696) (lf 1130538757541249062) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375405) (lf 8560262110191096102934) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409392645) (lf 3309933) (lf 134156257230956) (lf 1409392645)) (node (lf 127555698213028) (lf 819740902410338332) (lf 127555698213028) (lf 127555698213028)) (node (lf 5167996939) (lf 137997836746760) (lf 5167996939) (lf 5167996939)) (node (lf 1974505) (lf 129749620490267) (lf 1974505) (lf 1974505))) (node (node (lf 86321394720907) (lf 13087506460) (lf 9076843038133824847960) (lf 86321394720907)) (node (lf 1369155863667154990) (lf 8855401012569777553438) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 102762974708232082422267924) (lf 1130494775867523092) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852679251) (lf 972852292208689160) (lf 7852679251) (lf 7852679251))) (node (node (lf 99516339626131) (lf 1080976071694614604) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655861) (lf 95665833754670) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 15973179502) (lf 680011) (lf 680011)) (node (lf 141303352131776) (lf 17181081620) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 990878240020267148) (lf 918829991159496750) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819226783) (lf 112158508171340) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 138004547862576) (lf 1892581) (lf 1892581)) (node (lf 3391803) (lf 107763280150566) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 7969822193439333613606) (lf 7231862348606289805445)) (node (lf 59926672416805) (lf 8855392004271011168284) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871693) (lf 698140415009931276) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 1108004265991782488) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7526974222789667537028) (lf 94568939372588) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64325255864341) (lf 8855247897879028072492) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 1130537656821645332) (lf 1761367) (lf 1761367)) (node (lf 134705544077493) (lf 129751768203276) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5838659591) (lf 1008922877850550356) (lf 5838659591) (lf 5838659591)) (node (lf 499739) (lf 864790092823658548) (lf 499739) (lf 499739)) (node (lf 9224371956932425629850) (lf 1130512369127571492) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227913) (lf 1153055654958497812) (lf 3227913) (lf 3227913))) (node (node (lf 303139) (lf 12886081600) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 14227767374) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 972878684984377400) (lf 7315726437) (lf 7315726437)) (node (lf 3162439) (lf 15972810800) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134610055) (lf 10939924558) (lf 140753326932016) (lf 10134610055)) (node (lf 8707709974640019669132) (lf 94568603549726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028197523471) (lf 1071941932861472780) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 1099009161364930670) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96217938927759) (lf 95668451377198) (lf 96217938927759) (lf 96217938927759)) (node (lf 6936804533563976614036) (lf 112161729380396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 1130522263792844822) (lf 135804116164807) (lf 135804116164807)) (node (lf 1112522164304265398) (lf 118756785979406) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7896026205551422750854) (lf 1335420) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056363) (lf 8265006136212335362102) (lf 2056363) (lf 2056363)) (node (lf 14832803997) (lf 1130511269750145062) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 7305658333195195957270) (lf 3522845) (lf 3522845))) (node (node (lf 12148056197) (lf 15033565280) (lf 12148056197) (lf 12148056197)) (node (lf 13758931077) (lf 14228095060) (lf 13758931077) (lf 13758931077)) (node (lf 15906676901) (lf 138001863278660) (lf 15906676901) (lf 15906676901)) (node (lf 3293523) (lf 129755526299716) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 127557845188696) (lf 1597575)) (node (lf 8486322024707295297670) (lf 94568469331996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15637995657) (lf 738675560167014408) (lf 15637995657) (lf 15637995657)) (node (lf 16040911015) (lf 1062958374113345606) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 918823944650850332) (lf 1108004263508508752) (lf 11476770955)) (node (lf 1071961176664260774) (lf 105563719991326) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 1062934733740933134) (lf 14430134419) (lf 14430134419)) (node (lf 62129722499121) (lf 108860778528776) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161191059) (lf 963875879145463872) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 7896026214343152943150) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509781) (lf 13288128539) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056427) (lf 91269397528596) (lf 2056427) (lf 2056427))) (node (node (lf 1302683) (lf 10604380190) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 8265096213702441074752) (lf 1564735) (lf 1564735)) (node (lf 141302345490649) (lf 138001057775664) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457327) (lf 9076897045045469675542) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 17181818990) (lf 4630683653)) (node (lf 3154485291) (lf 7896071240443822080028) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 1130531058946473992) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 138004682096720) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479093899) (lf 89620801880094) (lf 1153055659521900632) (lf 112710479093899)) (node (lf 12282405043) (lf 1008893186271871006) (lf 12282405043) (lf 12282405043)) (node (lf 134705007239381) (lf 882790749048438804) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880275) (lf 7969885227341442498568) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670533) (lf 13691543628) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543157) (lf 116559910174766) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 16846323828) (lf 1810635) (lf 1810635)) (node (lf 3219847) (lf 1044916484390125588) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 1080959577745129518) (lf 1302559) (lf 1302559)) (node (lf 11806208975238779568176) (lf 954875279510765644) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876131) (lf 134148203610139) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 129753513033766) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 9076770953051996094502) (lf 2617319431)) (node (lf 90673421238059478307651596) (lf 963856090486456348) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960629901) (lf 747682759690207244) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873069) (lf 1071984265065775208) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7527046286980976582788) (lf 94568939749420) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 101716973740197) (lf 819749698503360556) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426781003847) (lf 738675561106538518) (lf 65426781003847) (lf 65426781003847)) (node (lf 1103514964915290292) (lf 9002749775282748817420) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615985488019) (lf 14227767363) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548467) (lf 918833288352202804) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 1130533259848810532) (lf 8389402717) (lf 8389402717)) (node (lf 3178765) (lf 101165136543766) (lf 3178765) (lf 3178765))) (node (node (lf 1351843) (lf 1080976070419546188) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 15033172046) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 1130533261190987832) (lf 7852630117) (lf 7852630117)) (node (lf 3342663) (lf 107764488110136) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355901063) (lf 123158389719136) (lf 140753863868464) (lf 13355901063)) (node (lf 61026184060971) (lf 7822203200455068467230) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644899552838074382) (lf 1107970729880502284) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192058031) (lf 1108019659154571380) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 711647915559436422) (lf 819754099167117364) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002857884217955877012) (lf 94566322126892) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1071941933532561430) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913369) (lf 135249460641806) (lf 7986913369) (lf 7986913369))) (node (node (lf 3825393673) (lf 810733704497758236) (lf 3825393673) (lf 3825393673)) (node (lf 4362575925) (lf 954863184882860086) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 137999850012710) (lf 6510338135) (lf 6510338135)) (node (lf 3490079) (lf 1098960780235505686) (lf 3490079) (lf 3490079))) (node (node (lf 125906229502117) (lf 6346391615862070296604) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 14362312790) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 1130531062973005892) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 17181474884) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 130855172161606) (lf 90117)) (node (lf 10846928735012479320070) (lf 7822131141761518780444) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027664488512300269574) (lf 90170356359204) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449927751) (lf 1098986071620747332) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731907719) (lf 13087408252) (lf 9076770962947600744504) (lf 9731907719)) (node (lf 34637770711055) (lf 7822230222052832739358) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716473473078771788) (lf 738675560569667598) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 131957436235950) (lf 7969660047360073564168) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 79724190736521) (lf 1080962877555081268) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508503) (lf 8855401020266358947884) (lf 65424767508503) (lf 65424767508503)) (node (lf 1777753) (lf 1130538756467507222) (lf 1777753) (lf 1777753)) (node (lf 7852597305) (lf 891790796914212878) (lf 7852597305) (lf 7852597305))) (node (node (lf 5973155861) (lf 85771571658780) (lf 5973155861) (lf 5973155861)) (node (lf 4094074909) (lf 12214829110) (lf 4094074909) (lf 4094074909)) (node (lf 6375989279) (lf 1062940781927301158) (lf 6375989279) (lf 6375989279)) (node (lf 3326245) (lf 9076626829067826954262) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597587) (lf 3309923) (lf 17181638744) (lf 1597587)) (node (lf 15637880999) (lf 783712105391308828) (lf 15637880999) (lf 15637880999)) (node (lf 127557845958852) (lf 828747552714588168) (lf 127557845958852) (lf 127557845958852)) (node (lf 1621357445551800420) (lf 1107994370387132486) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1155085) (lf 963856087936163868) (lf 140753058463824) (lf 1155085)) (node (lf 35737416622125) (lf 963857187447881758) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327403610181) (lf 1130538755930636302) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419363561) (lf 130851011411976) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1220629) (lf 112163272900684) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 8855301942174068244526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 1007696) (lf 778333) (lf 778333)) (node (lf 114852565098911132447113276) (lf 9932767252) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10478164980977407000588) (lf 94567664304172) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228309023) (lf 117660629778496) (lf 4228309023) (lf 4228309023)) (node (lf 140752589668568) (lf 10402529328) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244337) (lf 118758262374436) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 1153012775078117412) (lf 13221568645)) (node (lf 15772000427) (lf 112160655638556) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 1130537656016338952) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478765) (lf 1044953871208480856) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112710479126669) (lf 878297596391964716) (lf 1153055660595642472) (lf 112710479126669)) (node (lf 16308920467) (lf 7084333445201925619756) (lf 16308920467) (lf 16308920467)) (node (lf 134704470204565) (lf 1130522263658627092) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566579) (lf 9076770936559321677832) (lf 8389566579) (lf 8389566579))) (node (node (lf 954862087519248530) (lf 117660831105102) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12416639157) (lf 11677958190) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 2097403) (lf 2056415) (lf 2056415)) (node (lf 3449251) (lf 9002902902068126203924) (lf 3449251) (lf 3449251))) (node (node (lf 105014031999119) (lf 98965711192116) (lf 105014031999119) (lf 105014031999119)) (node (lf 141300197744825) (lf 123158993305676) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990891) (lf 17181925424) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 12348489776) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617434119) (lf 95668451541038) (lf 130849266335792) (lf 2617434119)) (node (lf 130304812884133) (lf 131951865233436) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854107422429315212) (lf 891797947766325260) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994218402152652) (lf 1130538761970434152) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9961448981879698046982) (lf 810743601377476654) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103916265447589) (lf 864785694777147436) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 1130504671606538262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 7969669057857863204878) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782210711) (lf 123156242071648) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 117659824472116) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 1107975678689460260) (lf 8389369933) (lf 8389369933)) (node (lf 3244303) (lf 127553416003606) (lf 3244303) (lf 3244303))) (node (node (lf 10773132750418740527108) (lf 9664692302) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1613893) (lf 963886876812034132) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1107986673805738040) (lf 6778560549) (lf 6778560549)) (node (lf 3408207) (lf 130854232637496) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 14496235600) (lf 1138821)) (node (lf 12282355879) (lf 86871887822876) (lf 12282355879) (lf 12282355879)) (node (lf 14430036103) (lf 130852286586990) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 140750642962500) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731907717) (lf 774708756574732316) (lf 1098986069003206724) (lf 9731907717)) (node (lf 91277957943850287122169870) (lf 7896026205547059920926) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513271053890756684) (lf 1130504671069667342) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129856946257) (lf 7305586267904576503816) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731948684) (lf 13087703092) (lf 9731948684) (lf 9731948684)) (node (lf 93696104730989123407855638) (lf 1008900882853265452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 16845684774) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862694456) (lf 1107963581578215438) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1261056277933637640) (lf 819742003264143390) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8389107741) (lf 112163071557696) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 1098969578946330662) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 9076689879462610255894) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 135255500439656) (lf 1409359877)) (node (lf 15637717129) (lf 98966515908636) (lf 15637717129) (lf 15637717129)) (node (lf 127557845958792) (lf 891797947497889800) (lf 127557845958792) (lf 127557845958792)) (node (lf 16175145189) (lf 138003205521488) (lf 16175145189) (lf 16175145189))) (node (node (lf 42334217805837) (lf 107212853706780) (lf 1108016358136594512) (lf 42334217805837)) (node (lf 1369129474381430828) (lf 8855392005370522796062) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102762974726248130400632900) (lf 16845537300) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140753663541484) (lf 7969732104954111623176) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5704425477) (lf 963882483530252364) (lf 5704425477) (lf 5704425477)) (node (lf 9076653868811560468630) (lf 8855355985369596788782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 16846225512) (lf 778315) (lf 778315)) (node (lf 17248813248) (lf 130851816718356) (lf 17248813248) (lf 17248813248))) (node (node (lf 103914386137229) (lf 94567664681004) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575583) (lf 131954281152576) (lf 12953575583) (lf 12953575583)) (node (lf 876647) (lf 127553751547952) (lf 876647) (lf 876647)) (node (lf 3424565) (lf 135250937036836) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 8560262117887677497380) (lf 11074183301)) (node (lf 1417261) (lf 10469621788) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 140754333794312) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 1071975468972752984) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112711552835717) (lf 864785690951942188) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864371) (lf 7527082324569524437036) (lf 64325255864371) (lf 64325255864371)) (node (lf 9002984002601856041108) (lf 1130533258775068692) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852433461) (lf 107761535320076) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237015) (lf 1597518) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 100067638165556) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 828752501791981604) (lf 1728667) (lf 1728667)) (node (lf 3383707) (lf 9002983966861419020308) (lf 3383707) (lf 3383707))) (node (node (lf 999903581552459926) (lf 12214992950) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922748) (lf 963886874261880910) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990819) (lf 1130512370469748792) (lf 1990819) (lf 1990819)) (node (lf 3227973) (lf 14496235568) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134560903) (lf 112159850332195) (lf 1071984262045827120) (lf 10134560903)) (node (lf 1062952877763674276) (lf 774706002561171486) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523106831) (lf 1044920335097200652) (lf 44535523106831) (lf 44535523106831)) (node (lf 1067481769849749676) (lf 1099008061853302892) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 96216999387275) (lf 107214061289518) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702591025301) (lf 8265060173910305767468) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 1130512368188047382) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805928259798) (lf 101164599672846) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 963870386419851410) (lf 131954482577520) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1466523) (lf 131953475846196) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 828753601303609382) (lf 15101305037) (lf 15101305037)) (node (lf 3391773) (lf 135249997512726) (lf 3391773) (lf 3391773))) (node (node (lf 12148121765) (lf 14362476630) (lf 12148121765) (lf 12148121765)) (node (lf 11953940565910645915652) (lf 123159530176596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241445) (lf 891820488761327684) (lf 15638241445) (lf 15638241445)) (node (lf 3244369) (lf 13153992772) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 16375513168) (lf 1138823)) (node (lf 15503515783) (lf 7527046286976412385308) (lf 15503515783) (lf 15503515783)) (node (lf 13356277897) (lf 1130484879457419272) (lf 13356277897) (lf 13356277897)) (node (lf 15638257831) (lf 1130522267014070342) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033271307) (lf 810737553593761820) (lf 1153040265150922822) (lf 5033271307)) (node (lf 131403384938639) (lf 7896071241543333707806) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 85221681266702) (lf 16309199059) (lf 16309199059)) (node (lf 62129856716849) (lf 9127198728) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675923) (lf 918839882200670272) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 11543740460) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288981) (lf 13153894427) (lf 6510288981) (lf 6510288981)) (node (lf 1007731) (lf 82473304375316) (lf 1007731) (lf 1007731))) (node (node (lf 253979) (lf 954849992085504030) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 1080969471202017344) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348688) (lf 140748629696550) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457325) (lf 9076770944255903072278) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 135255768875116) (lf 2483134469)) (node (lf 127554490237064) (lf 100066027552796) (lf 127554490237064) (lf 127554490237064)) (node (lf 5302214667) (lf 972862740790706184) (lf 5302214667) (lf 5302214667)) (node (lf 7449976939) (lf 129752774836304) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743115) (lf 774708756708950046) (lf 9076870059731589120088) (lf 95117487743115)) (node (lf 1466419) (lf 963857189998084126) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 85222083657748) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896691) (lf 1071931485487235080) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670547) (lf 1080976073842098252) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543159) (lf 11677581358) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608356753915930) (lf 15972917358) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162371) (lf 7969732111551181389844) (lf 3162371) (lf 3162371))) (node (node (lf 990895282651873428) (lf 95667175931950) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 864796144030826654) (lf 13690847308) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925349) (lf 130852286480432) (lf 1925349) (lf 1925349)) (node (lf 3473723) (lf 108862791794726) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 3473789) (lf 9076626837863919976486) (lf 1105927)) (node (lf 59926672416781) (lf 954848891231698972) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 10403020812) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623630630988) (lf 1130538760896692312) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7527046280383705464964) (lf 107213927071788) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64324987297813) (lf 810742499248603180) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254343) (lf 1130538756333289492) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706416615636) (lf 134149814779916) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 5838921751) (lf 116559172304980) (lf 5838921751) (lf 5838921751)) (node (lf 516147) (lf 105565196386356) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 972867689868099620) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 90170020102166) (lf 3293449) (lf 3293449))) (node (node (lf 319523) (lf 112159850348620) (lf 319523) (lf 319523)) (node (lf 565315) (lf 117656066375758) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 1130522266074546232) (lf 7852597349) (lf 7852597349)) (node (lf 3211591) (lf 16375513136) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 13087408206) (lf 1099009158747635760) (lf 11208351879)) (node (lf 1062952877763625100) (lf 7084333437505344225310) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100949364644900102929465414) (lf 1130534357749841932) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 61029808201775) (lf 1130537662861443182) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 96217938911371) (lf 11678277678) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759972) (lf 954857684640317484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 1044920335768289302) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805122822326) (lf 127552879132686) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1543675913) (lf 1015875) (lf 1543675913) (lf 1543675913)) (node (lf 2056347) (lf 105565330604086) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 891803996086911014) (lf 14832738461) (lf 14832738461)) (node (lf 3359007) (lf 747680006884605974) (lf 3359007) (lf 3359007))) (node (node (lf 15369412773) (lf 131951060025456) (lf 15369412773) (lf 15369412773)) (node (lf 15369674949) (lf 123159664394326) (lf 15369674949) (lf 15369674949)) (node (lf 16443547845) (lf 972885282054144068) (lf 16443547845) (lf 16443547845)) (node (lf 3375445) (lf 130855037943876) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 129756868477016) (lf 1204363)) (node (lf 12416508069) (lf 6715398554930970476572) (lf 12416508069) (lf 12416508069)) (node (lf 15638143173) (lf 747682759421771784) (lf 15638143173) (lf 15638143173)) (node (lf 16577781959) (lf 1130533262130511942) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624254603) (lf 918841536836894748) (lf 140751984590928) (lf 13624254603)) (node (lf 1071952929991475342) (lf 918821190637289502) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309182611) (lf 1071941932995690510) (lf 16309182611) (lf 16309182611)) (node (lf 62129454063665) (lf 9127460872) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 105564056027200) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 100067235512366) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384981) (lf 13288824902) (lf 14564384981) (lf 14564384981)) (node (lf 14020088513050675347548) (lf 9932505108) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269907) (lf 783720902826508332) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 8855392024062220468288) (lf 4362592311) (lf 4362592311)) (node (lf 141302345474265) (lf 107762541953072) (lf 141302345474265) (lf 141302345474265)) (node (lf 3506479) (lf 91270471270436) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 135256305746036) (lf 4630814725)) (node (lf 3154468875) (lf 8855301932278463594524) (lf 3154468875) (lf 3154468875)) (node (lf 1053954476615417994) (lf 1062934733338279944) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943819) (lf 134150821412944) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720901) (lf 10940039198) (lf 1153056759033544792) (lf 86321394720901)) (node (lf 12148170899) (lf 123155906297886) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 1130511268542185492) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880243) (lf 972852292208951304) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136348821) (lf 13690830915) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543157) (lf 117659421818926) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 16509747227) (lf 2056413) (lf 2056413)) (node (lf 3260675) (lf 1062930883168043028) (lf 3260675) (lf 3260675))) (node (node (lf 10551816850382935736334) (lf 11678122030) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702584) (lf 116561923440716) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 134150821412912) (lf 1925351) (lf 1925351)) (node (lf 3408193) (lf 130853024677926) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764803079) (lf 112163272884259) (lf 140750642249776) (lf 4764803079)) (node (lf 95119232770189) (lf 117658213859356) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097464516) (lf 85221546786828) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307900154029) (lf 1130534363923857512) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171471) (lf 107213927448620) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 100067101294636) (lf 101716973740181) (lf 101716973740181)) (node (lf 47834326425623) (lf 747682760361295894) (lf 47834326425623) (lf 47834326425623)) (node (lf 134705476960436) (lf 1098955282677366796) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 118208171532435) (lf 14228676692) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 112162266251316) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 1071946881670430756) (lf 6510321693) (lf 6510321693)) (node (lf 3195149) (lf 107762206408726) (lf 3195149) (lf 3195149))) (node (node (lf 1368227) (lf 112159850725452) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 131949717749838) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1071957876786708536) (lf 7315693637) (lf 7315693637)) (node (lf 3391821) (lf 108863999754296) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13356032135) (lf 131951059927075) (lf 140753998102576) (lf 13356032135)) (node (lf 26941189316623) (lf 8855220868584682405918) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 1130538755796418572) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957436268774) (lf 1130538762775740532) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 783705509597364358) (lf 918833290969448500) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424645268) (lf 11543363628) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 1130534358420930582) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913337) (lf 17181032462) (lf 7986913337) (lf 7986913337))) (node (node (lf 5972877321) (lf 864776900026302492) (lf 5972877321) (lf 5972877321)) (node (lf 4362575917) (lf 116560447045686) (lf 4362575917) (lf 4362575917)) (node (lf 6510338127) (lf 972868789379727398) (lf 6510338127) (lf 6510338127)) (node (lf 3178789) (lf 1107967979624464406) (lf 3178789) (lf 3178789))) (node (node (lf 8412526040113556504708) (lf 6715326497336932417564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 1080987064193646688) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 1062957274601717828) (lf 7449944167) (lf 7449944167)) (node (lf 3359063) (lf 13288210502) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 134153707094086) (lf 90119)) (node (lf 10847144912193109418018) (lf 7895918118056491204636) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027736546106338197510) (lf 10402881584) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449927719) (lf 1130537660042870852) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731907719) (lf 1335440) (lf 9003074058645175894072) (lf 9731907719)) (node (lf 61026049777679) (lf 810734802667208734) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513262256791076940) (lf 747682759824424974) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 131407344877742) (lf 1153002877594271752) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 79724123619464) (lf 98966986260532) (lf 79724123619464) (lf 79724123619464)) (node (lf 65425170161703) (lf 963864886579478572) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348821) (lf 11007123492) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852466233) (lf 7969885230639977381902) (lf 7852466233) (lf 7852466233))) (node (node (lf 5973155849) (lf 10470162460) (lf 5973155849) (lf 5973155849)) (node (lf 8389107765) (lf 918839882334961728) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 1130533259983028262) (lf 15101321431) (lf 15101321431)) (node (lf 3162407) (lf 1153022669743390742) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 129757942218856) (lf 7158066364012550996100)) (node (lf 15637733513) (lf 95667980976156) (lf 15637733513) (lf 15637733513)) (node (lf 118760544960648) (lf 1130504670667014152) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175145191) (lf 1130538759688732742) (lf 16175145191) (lf 16175145191))) (node (node (lf 24740957888523) (lf 1080953531236483100) (lf 1071986461069115472) (lf 24740957888523)) (node (lf 62125695688749) (lf 86869740732446) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972254741) (lf 698140415546802196) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419347177) (lf 134149546344456) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1946329107) (lf 954875276826345539) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925142) (lf 864786794288775214) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761939) (lf 2056272) (lf 761939) (lf 761939)) (node (lf 141303419248833) (lf 118757188632596) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10478164998020038606868) (lf 954857688666898476) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 1008911877969543232) (lf 4228243487) (lf 4228243487)) (node (lf 140752589652184) (lf 16844980272) (lf 140752589652184) (lf 140752589652184)) (node (lf 3309873) (lf 127554355527716) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 972867685371478052) (lf 10000375941)) (node (lf 11745452171) (lf 963856087936253980) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 1107970729612066824) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930661) (lf 1130531064315183192) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 112711552868493) (lf 810742501865848876) (lf 1153052362329145452) (lf 112711552868493)) (node (lf 8929043885775664726162) (lf 783720898397323308) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406084) (lf 1044920335634071572) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389566565) (lf 81373255860236) (lf 8389566565) (lf 8389566565))) (node (node (lf 954862087049461892) (lf 131954482479182) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953526455) (lf 7084369478396991160372) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 747687708499165220) (lf 1826971) (lf 1826971)) (node (lf 3482023) (lf 972858889278717972) (lf 3482023) (lf 3482023))) (node (node (lf 122606218043535) (lf 12080775220) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197728441) (lf 1080976069077368908) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925315) (lf 882806692436803640) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 13153894448) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 107214061830190) (lf 17180524592) (lf 4764917767)) (node (lf 130303739076749) (lf 10469998620) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097415308) (lf 85221547048972) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080994218402152620) (lf 140753058881640) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9961593097067773902854) (lf 918829992434565166) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 134702859493557) (lf 105564659515436) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038939215052822) (lf 882790749182656534) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 9076473702282449567758) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145159) (lf 15033172035) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564827) (lf 1008905280899776564) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 140748495478820) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 129752439291926) (lf 3408153) (lf 3408153))) (node (node (lf 10773348927599370608674) (lf 1179726) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11953940565911115702338) (lf 117661971955796) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15906709733) (lf 1130538758749208632) (lf 15906709733) (lf 15906709733)) (node (lf 3539279) (lf 135252279214136) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 15570108496) (lf 1204357)) (node (lf 11745419399) (lf 6420241642551826022428) (lf 11745419399) (lf 11745419399)) (node (lf 1035945575395639430) (lf 698134917183275016) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 140754334285892) (lf 16040927463) (lf 16040927463))) (node (node (lf 1122437) (lf 878296495806578716) (lf 9076770969544670511172) (lf 1122437)) (node (lf 96218744414351) (lf 8855256897381701435422) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167571) (lf 882790748645785614) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946225) (lf 1153003977105915912) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9731948680) (lf 12215148598) (lf 9731948680) (lf 9731948680)) (node (lf 93696104703966975552176150) (lf 123156845821996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288983) (lf 1269808) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338057388088) (lf 8560262105793049591822) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1261056277933621256) (lf 864777999537930270) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12953559221) (lf 954868679756595264) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 1130537658029604902) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326247) (lf 1044917583902015510) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3342697) (lf 17181769832) (lf 2483101701)) (node (lf 15637880969) (lf 7822239228152575868956) (lf 15637880969) (lf 15637880969)) (node (lf 127557845942408) (lf 1130512367248523272) (lf 127557845942408) (lf 127557845942408)) (node (lf 16175145189) (lf 127553751547984) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887652997285959254020) (lf 10940022812) (lf 140753461166160) (lf 9887652997285959254020)) (node (lf 1369155862660497452) (lf 954849990743326750) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 102762089264516544363790356) (lf 738675560972320788) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140753663541480) (lf 7305658325498614562824) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5704687637) (lf 1008918477656555596) (lf 5704687637) (lf 5704687637)) (node (lf 1515577) (lf 918829989817319470) (lf 1515577) (lf 1515577)) (node (lf 1007711) (lf 15838961772) (lf 1007711) (lf 1007711)) (node (lf 141303352131776) (lf 134150351650836) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 121508719730829) (lf 11543904300) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819292335) (lf 12885917760) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 138004279394352) (lf 843843) (lf 843843)) (node (lf 3359031) (lf 17181212708) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 9076770951952484466724) (lf 13221666949)) (node (lf 59926403964941) (lf 7896161312436369653788) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871749) (lf 698136016963354636) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 1130534362850115672) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552966797) (lf 918828892922937388) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638464533) (lf 7822230229749414133804) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 1071941933398343700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 9395896332) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3691241495) (lf 963886874261880899) (lf 3691241495) (lf 3691241495)) (node (lf 499763) (lf 7822284277342989189172) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 882795697320525860) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 9003074038853966594068) (lf 3178761) (lf 3178761))) (node (node (lf 999903581552459918) (lf 954868683783176256) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441922744) (lf 1080980466318344270) (lf 140750441922744) (lf 140750441922744)) (node (lf 8929278100447367282850) (lf 101165472284728) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293509) (lf 15570108464) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208302727) (lf 112161125957708) (lf 140753058463792) (lf 11208302727)) (node (lf 1062944631225090188) (lf 8855211861385427648542) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028331806735) (lf 1062934733606715404) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994217999302828) (lf 1130537662727225452) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 87420906365063) (lf 1008901984982138926) (lf 87420906365063) (lf 87420906365063)) (node (lf 103915996881045) (lf 8855355984270085161004) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 85222218137622) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805928259766) (lf 108861181181966) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 963870385950048390) (lf 16107044931) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056371) (lf 12080611380) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 1130504672680280102) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 17181098006) (lf 3440925) (lf 3440925))) (node (node (lf 11611185285) (lf 1080987065535823968) (lf 11611185285) (lf 11611185285)) (node (lf 14295867589) (lf 1080980467123880020) (lf 14295867589) (lf 14295867589)) (node (lf 16443613413) (lf 1130512371275055172) (lf 16443613413) (lf 16443613413)) (node (lf 3195219) (lf 118760409858116) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 16509747280) (lf 1204359)) (node (lf 100617059360903) (lf 8855211860285916020764) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638143175) (lf 1130485978969063432) (lf 15638143175) (lf 15638143175)) (node (lf 16577847527) (lf 1044943975603830854) (lf 16577847527) (lf 16577847527))) (node (node (lf 80396297311661228071944203) (lf 864780749122306076) (lf 9076843028238220197958) (lf 80396297311661228071944203)) (node (lf 131404458745999) (lf 8855301933377975222302) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 972862741193359374) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695761) (lf 101164197019656) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10134659219) (lf 105558351282211) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 98967723868206) (lf 105015777091735) (lf 105015777091735)) (node (lf 729173) (lf 13154607172) (lf 729173) (lf 729173)) (node (lf 1007723) (lf 1153003977911222292) (lf 1007723) (lf 1007723))) (node (node (lf 221195) (lf 1080950781652107294) (lf 221195) (lf 221195)) (node (lf 12685058205) (lf 105561438404672) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457315920) (lf 140754334040102) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359023) (lf 9076843001849941131286) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630618117) (lf 3244399) (lf 17181802604) (lf 4630618117)) (node (lf 127555698213000) (lf 864776895597117468) (lf 127555698213000) (lf 127555698213000)) (node (lf 15772262603) (lf 1130522262853320712) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 138004547862608) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787531) (lf 878296495940796446) (lf 1153052360986968152) (lf 112709673787531)) (node (lf 3691421747) (lf 117658348077086) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400518164) (lf 137998641790996) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662547) (lf 140746615554056) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283283) (lf 112161125793868) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543159) (lf 8855392014166615818286) (lf 4362543159) (lf 4362543159)) (node (lf 1827037) (lf 16846274670) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 882786895388868628) (lf 3187075) (lf 3187075))) (node (node (lf 990895282651873420) (lf 954858788178526254) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581121) (lf 7896161338824648720460) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 130850138996784) (lf 1990885) (lf 1990885)) (node (lf 3506491) (lf 11140726822) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1006706695) (lf 3506557) (lf 972868784883367974) (lf 1006706695)) (node (lf 59926403915789) (lf 116558702215196) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 738675560435449868) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016382146554406048989228) (lf 1062977065811017832) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7527046286980976582794) (lf 1080958479508570156) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93091568025198314593337364) (lf 98967589650476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 10403102742) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706416615604) (lf 135249326424076) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 30238650327059) (lf 116561319788628) (lf 30238650327059) (lf 30238650327059)) (node (lf 94905178124558540946620442) (lf 8265060178308352278580) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 1044925283906158628) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 91269531746326) (lf 3326217) (lf 3326217))) (node (node (lf 352291) (lf 954875280852942924) (lf 352291) (lf 352291)) (node (lf 581699) (lf 14362001486) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 1044936279022436408) (lf 7047258181) (lf 7047258181)) (node (lf 3227975) (lf 16509747248) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355835527) (lf 116557896908867) (lf 1108016358136594480) (lf 13355835527)) (node (lf 1433647) (lf 7527055295275178770462) (lf 1433647) (lf 1433647)) (node (lf 100948774286038799349235726) (lf 1098963530625744908) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110620845065368920025317422) (lf 1108016360619688046) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 96217938911367) (lf 11677491246) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 963864884029276204) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 1130531059885998102) (lf 135804653068487) (lf 135804653068487)) (node (lf 1112522164304265398) (lf 129751902421006) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3825393685) (lf 1597564) (lf 3825393685) (lf 3825393685)) (node (lf 9224227824150015983770) (lf 112162400469046) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1008927826794610844) (lf 1130512369261789222) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3408159) (lf 891795194289455126) (lf 3408159) (lf 3408159))) (node (node (lf 15369281669) (lf 16107307120) (lf 15369281669) (lf 15369281669)) (node (lf 14295801989) (lf 1080981566635507798) (lf 14295801989) (lf 14295801989)) (node (lf 16443547813) (lf 1130522266879852612) (lf 16443547813) (lf 16443547813)) (node (lf 3391829) (lf 134153572876356) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 130856380121176) (lf 1335435)) (node (lf 11208532105) (lf 7084333436405832597532) (lf 11208532105) (lf 11208532105)) (node (lf 14564237449) (lf 1130494775062216712) (lf 14564237449) (lf 14564237449)) (node (lf 16577781927) (lf 1071965573368102982) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 107212853329948) (lf 1062977062656868432) (lf 11476787339)) (node (lf 1071961176664260750) (lf 918821193724297246) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929188018558074372242) (lf 1130534357884059662) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577312605488510795824) (lf 118756383326216) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161207443) (lf 12886237248) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 7527136368864564609070) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272279) (lf 16845946950) (lf 15101272279) (lf 15101272279)) (node (lf 14020088513050675347516) (lf 101165002326036) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1269899) (lf 810742500590780460) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 954868682440998976) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095064) (lf 138001863180336) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522863) (lf 11006246948) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 17181868148) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 864776898684125212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 1130533257969762312) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 138005084799056) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743109) (lf 10603749406) (lf 8781713156148537688168) (lf 95117487743109)) (node (lf 16308936883) (lf 1080950780309930014) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771141) (lf 891797948303196180) (lf 134704738771141) (lf 134704738771141)) (node (lf 16309182643) (lf 1071931485487497224) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136283269) (lf 13691805772) (lf 117110136283269) (lf 117110136283269)) (node (lf 466997) (lf 1008901982364893230) (lf 466997) (lf 466997)) (node (lf 1810587) (lf 16510050422) (lf 1810587) (lf 1810587)) (node (lf 3293443) (lf 1153022669609173012) (lf 3293443) (lf 3293443))) (node (node (lf 10551960965571011592206) (lf 918833289694380084) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702576) (lf 117661435084876) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990887) (lf 138005084799024) (lf 1990887) (lf 1990887)) (node (lf 3440961) (lf 134151559610406) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1543626759) (lf 94568939913260) (lf 140750776483888) (lf 1543626759)) (node (lf 130303739125925) (lf 8855446047466539712540) (lf 130303739125925) (lf 130303739125925)) (node (lf 990904631520952460) (lf 137998104920076) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057823949) (lf 1099005862830047336) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 25840603750411) (lf 11544059948) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702591025331) (lf 7527136367765052981292) (lf 134702591025331) (lf 134702591025331)) (node (lf 52232641372183) (lf 1130494776001740822) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 9076770938758344933388) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 14362001443) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548443) (lf 12080234548) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 1130534359360454692) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 108861718052886) (lf 3244301) (lf 3244301))) (node (node (lf 1400995) (lf 13691387980) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 16107044942) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 1130534360702631992) (lf 7315693605) (lf 7315693605)) (node (lf 3457357) (lf 12348686392) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7305658333200028598407) (lf 131952335257712) (lf 7969885253729721565240) (lf 7305658333200028598407)) (node (lf 61026184060967) (lf 783713204902936606) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843434573) (lf 698140415144149006) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080995317913796782) (lf 140754334695542) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 783713206245908618) (lf 918841538447507508) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1499191) (lf 8855392013067104190508) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 1130537656955863062) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986815065) (lf 6125057700878335901710) (lf 7986815065) (lf 7986815065))) (node (node (lf 5973155863) (lf 918820095554846748) (lf 5973155863) (lf 5973155863)) (node (lf 4362575901) (lf 117659958689846) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 1130522264866586662) (lf 6510338079) (lf 6510338079)) (node (lf 3195173) (lf 7305739397988488773654) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 7084261378811794538524) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 131956428636256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 1130533261996294212) (lf 7986815079) (lf 7986815079)) (node (lf 3408215) (lf 118760544075846) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 135253218738246) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 8855148809891132719132) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736550504384708614) (lf 10402881616) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798663) (lf 1107993270875504708) (lf 7986798663) (lf 7986798663))) (node (node (lf 1122439) (lf 1179715) (lf 1153055657374416952) (lf 1122439)) (node (lf 91276186993368266130636814) (lf 98966650126366) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1513271052884099148) (lf 85221681004558) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 1974385) (lf 82472499068936) (lf 1974385) (lf 1974385))) (node (node (lf 79724123619464) (lf 12080930868) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424633159703) (lf 117659287601196) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401685) (lf 16845668388) (lf 5973401685) (lf 5973401685)) (node (lf 7047159865) (lf 9076689875064563744782) (lf 7047159865) (lf 7047159865))) (node (node (lf 1261056277933637652) (lf 774706006990356510) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4094009373) (lf 8855355995265201438784) (lf 4094009373) (lf 4094009373)) (node (lf 15101321375) (lf 1071947981182058534) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 891795194960723990) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3211625) (lf 130857453863016) (lf 1089541)) (node (lf 12416491657) (lf 7084360458003596869660) (lf 12416491657) (lf 12416491657)) (node (lf 127556637982856) (lf 882790748243132424) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175145191) (lf 140750777180230) (lf 16175145191) (lf 16175145191))) (node (node (lf 42333143932939) (lf 1080971123422527516) (lf 140753326932048) (lf 42333143932939)) (node (lf 62126769446959) (lf 10603839518) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327403610133) (lf 1130485979774369812) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153054011731837160) (lf 135249057988616) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3557007381) (lf 954875284275494988) (lf 3557007381) (lf 3557007381)) (node (lf 9076626847213796245654) (lf 105564793733166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 14496235547) (lf 761931) (lf 761931)) (node (lf 17248944352) (lf 127553281785876) (lf 17248944352) (lf 17248944352))) (node (node (lf 10478164998020038606860) (lf 1008900884195442732) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575607) (lf 123158187999296) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 118757658394672) (lf 843877) (lf 843877)) (node (lf 3309875) (lf 129753378816036) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 1098968476816900132) (lf 11074117765)) (node (lf 15772016811) (lf 1080949679992717340) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 1130538755527983112) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722662989) (lf 1062968269717995608) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 95118293049477) (lf 819749701120606252) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 95669054717996) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 1130531059751780372) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566549) (lf 90169349013516) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822230220957683957892) (lf 13087244366) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 8264961099116549947444) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 90170355744804) (lf 1728715) (lf 1728715)) (node (lf 3514795) (lf 1098959680724140052) (lf 3514795) (lf 3514795))) (node (node (lf 855771350710796430) (lf 918834389206007862) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115624304824) (lf 131955086458956) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925283) (lf 1130511270958104632) (lf 1925283) (lf 1925283)) (node (lf 3178821) (lf 13288128560) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 98966986424372) (lf 1108004263508508720) (lf 4765048839)) (node (lf 130304812884109) (lf 6420241643651337650206) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232238784583) (lf 137998105182220) (lf 52232238784583) (lf 52232238784583)) (node (lf 8855504637150434525356) (lf 1071986464089030764) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961593105863866925062) (lf 918841538044854318) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101716973625493) (lf 918828887218683948) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 1130511268676403222) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805995245751) (lf 91268994875406) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 819742003734659206) (lf 15033983072) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056383) (lf 123157382692916) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 91269867372582) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 130851950936086) (lf 3424537) (lf 3424537))) (node (node (lf 10773348923200854310916) (lf 116557897236564) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953868503918561476612) (lf 8855446078252865290324) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16443580645) (lf 140749837656120) (lf 16443580645) (lf 16443580645)) (node (lf 3178833) (lf 17181376568) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 15838576720) (lf 1335429)) (node (lf 15503581351) (lf 6715389547731715719196) (lf 15503581351) (lf 15503581351)) (node (lf 14564253893) (lf 698136016694919176) (lf 14564253893) (lf 14564253893)) (node (lf 16577798375) (lf 108862053679174) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187977) (lf 783715955829489692) (lf 8560262136579375169606) (lf 1187977)) (node (lf 131403384971407) (lf 100066161770526) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438002440724053245970) (lf 1130511268139532302) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856913489) (lf 90169080578056) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731932296) (lf 12214362166) (lf 9731932296) (lf 9731932296)) (node (lf 93696104730989123407757334) (lf 1080958476891324460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729175) (lf 2056240) (lf 729175) (lf 729175)) (node (lf 1693417238545760312) (lf 9076770939857856561166) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1269787) (lf 918821195066474526) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 963875879145553984) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 1107976778201088038) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309867) (lf 1107967979624726550) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 130857722298476) (lf 4630585349)) (node (lf 101166211170440) (lf 7896026204447548293148) (lf 101166211170440) (lf 101166211170440)) (node (lf 5302231115) (lf 85221278613512) (lf 5302231115) (lf 5302231115)) (node (lf 1908965) (lf 138004279394384) (lf 1908965) (lf 1908965))) (node (node (lf 9887797121270128132100) (lf 10469531676) (lf 140753863868496) (lf 9887797121270128132100)) (node (lf 11216124835161333678124) (lf 116558836432926) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 102762974726248130400632852) (lf 747682760227078164) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753663525096) (lf 74772159791112) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 46732801187861) (lf 1008918479804039244) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655861) (lf 112161863598126) (lf 3825655861) (lf 3825655861)) (node (lf 778267) (lf 16846258284) (lf 778267) (lf 778267)) (node (lf 141303352131776) (lf 135249863294996) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 846763051944411276) (lf 864786795630952494) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292319) (lf 1080976068271784012) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 129752774836272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359035) (lf 11140464678) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 1153055656032239652) (lf 13221798021)) (node (lf 26941055082509) (lf 8265096193911231774748) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 698139315498287116) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792429645) (lf 1130537661385048152) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 6346382602072256233604) (lf 918841537910636588) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64325255864357) (lf 8264952087519248678956) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834291348) (lf 1130534358286712852) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 134706483601589) (lf 127552744914956) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5838725143) (lf 963886881576763476) (lf 5838725143) (lf 5838725143)) (node (lf 499755) (lf 8265006135112823734324) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 891802896575283236) (lf 1663131) (lf 1663131)) (node (lf 3211529) (lf 9076897043945958047764) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140077751713934) (lf 1080969473349779520) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441906360) (lf 116556554731598) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876069) (lf 138001057972280) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 15838576688) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355786375) (lf 112163273441356) (lf 1071986461069115440) (lf 13355786375)) (node (lf 1062952877763674252) (lf 774706005648179230) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61029271330887) (lf 1130533258238197772) (lf 61029271330887) (lf 61029271330887)) (node (lf 1957999) (lf 1108015261108060268) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387271) (lf 1080971124630487086) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322458773) (lf 918828890305691692) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 137998776270870) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805928128694) (lf 9530114062) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 963870386419851398) (lf 16107724912) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1400987) (lf 7896071254737473241142) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 882796796832153638) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 747680004737122326) (lf 3490077) (lf 3490077))) (node (node (lf 15369347237) (lf 123154967003232) (lf 15369347237) (lf 15369347237)) (node (lf 15369609413) (lf 131955623329876) (lf 15369609413) (lf 15369609413)) (node (lf 15906676933) (lf 107762542051396) (lf 15906676933) (lf 15906676933)) (node (lf 3277139) (lf 127556503011396) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 2097232) (lf 1335431)) (node (lf 127005875364007) (lf 774704906136551452) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564253833) (lf 10402988040) (lf 14564253833) (lf 14564253833)) (node (lf 16040911047) (lf 1130531063107223622) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 864776894858919964) (lf 1044953867785797712) (lf 9597722763)) (node (lf 855780147877691534) (lf 864777998195752990) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 1044920335231418382) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695729) (lf 107761266884616) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013707411) (lf 954868679756505152) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 7084369475098456277038) (lf 135802505339063) (lf 135802505339063)) (node (lf 794713) (lf 16845930564) (lf 794713) (lf 794713)) (node (lf 2056435) (lf 90169885884436) (lf 2056435) (lf 2056435))) (node (node (lf 1286299) (lf 86871083286558) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 12885540928) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401323098192) (lf 101165472088112) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408175) (lf 8781713111068560949270) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 135255903092846) (lf 2483200005)) (node (lf 127555698196616) (lf 7822284264148849655836) (lf 127555698196616) (lf 127555698196616)) (node (lf 13758980235) (lf 1044920334828765192) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 130852286480464) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049483) (lf 107212987547678) (lf 9076897081329353392216) (lf 95118293049483)) (node (lf 92487031301390908245950482) (lf 8855446048566051340318) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311307530389) (lf 828747553519894548) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662515) (lf 1153022668803866632) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626117) (lf 112163273277516) (lf 99516339626117) (lf 99516339626117)) (node (lf 466999) (lf 954858786836348974) (lf 466999) (lf 466999)) (node (lf 1810643) (lf 16375832692) (lf 1810643) (lf 1810643)) (node (lf 3195139) (lf 81369229557780) (lf 3195139) (lf 3195139))) (node (node (lf 8117414155484147122316) (lf 963865987433283630) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11806208975238779568176) (lf 8855392030659290234956) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 138004682096688) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 118758396592166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3539325) (lf 1107976775717748774) (lf 1543577607)) (node (lf 90671650296583557193433100) (lf 8855401011470265925660) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886822541) (lf 1130493675819008012) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873101) (lf 1130533264412213352) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7527046286980775231620) (lf 1080971124496269356) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568007182266614972436) (lf 819749695416352812) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 65426915254295) (lf 10067337238) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706416484532) (lf 17181016076) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 47832447049751) (lf 14228414548) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 8855355988668131672116) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 1062939682415673380) (lf 6510321741) (lf 6510321741)) (node (lf 3522827) (lf 10066722838) (lf 3522827) (lf 3522827))) (node (node (lf 417827) (lf 1008918476381487180) (lf 417827) (lf 417827)) (node (lf 614467) (lf 123153624596558) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 1130531062167699512) (lf 7047258149) (lf 7047258149)) (node (lf 3293511) (lf 2097200) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208417415) (lf 117657408553027) (lf 140753461166128) (lf 11208417415)) (node (lf 26941189349415) (lf 783713201815928862) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465358) (lf 1130537656284774412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090799) (lf 1130538762373087342) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6420178585566483398790) (lf 13087653934) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002839869819446395028) (lf 1080958476085739564) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 1130533258909286422) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986913385) (lf 130851414065166) (lf 7986913385) (lf 7986913385))) (node (node (lf 5972877333) (lf 774704907478728732) (lf 5972877333) (lf 5972877333)) (node (lf 1548349) (lf 12214452278) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 91269867634726) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 1062931982679670806) (lf 3440927) (lf 3440927))) (node (node (lf 99517413499013) (lf 1179772) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369543813) (lf 131955757547606) (lf 15369543813) (lf 15369543813)) (node (lf 15369543845) (lf 1044942876092203076) (lf 15369543845) (lf 15369543845)) (node (lf 3424597) (lf 135253084520516) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 134154915053656) (lf 1597579)) (node (lf 15637733541) (lf 783712102304301084) (lf 15637733541) (lf 15637733541)) (node (lf 15637979273) (lf 85221278351368) (lf 15637979273) (lf 15637979273)) (node (lf 15503777959) (lf 1130534361642156102) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 954848888547205148) (lf 1071984262045827152) (lf 13624270987)) (node (lf 1071961176664227982) (lf 112160789856286) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 1098963530759962638) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 127552476479496) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161436819) (lf 12885450816) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 7822284274044454305838) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272277) (lf 655387) (lf 15101272277) (lf 15101272277)) (node (lf 14020088513050675216444) (lf 107762072190996) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1286173) (lf 864785696119324716) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 116561118134336) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942040) (lf 108862053597232) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178801) (lf 107763145932836) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 17181884534) (lf 10000343173)) (node (lf 11745468587) (lf 105563585773596) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710789) (lf 1071941932593037320) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 135250333057104) (lf 1941613) (lf 1941613))) (node (node (lf 112709673787525) (lf 13087522846) (lf 1153051262549065832) (lf 112709673787525)) (node (lf 12282388627) (lf 131951999451166) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 85222083919892) (lf 119311307415701) (lf 119311307415701)) (node (lf 9224480056519836713138) (lf 140746615816200) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810733704834072708) (lf 116561319460942) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532537) (lf 123156980039726) (lf 532537) (lf 532537)) (node (lf 1827027) (lf 16509788278) (lf 1827027) (lf 1827027)) (node (lf 3350935) (lf 9002893894868871446548) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777399830) (lf 954862086713409588) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047669808) (lf 8855446073854818779212) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892547) (lf 135250333057072) (lf 1892547) (lf 1892547)) (node (lf 3473729) (lf 135251071254566) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617368583) (lf 94567664214060) (lf 127550328799280) (lf 2617368583)) (node (lf 130303739125901) (lf 123155772080156) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062962225558880396) (lf 828747552983023628) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057823917) (lf 1130537662458789992) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 43433863536647) (lf 11543273516) (lf 43433863536647) (lf 43433863536647)) (node (lf 99517816152213) (lf 8265006130714777223212) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 85222217875478) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896951) (lf 82472901722126) (lf 7986896951) (lf 7986896951))) (node (node (lf 100615985488007) (lf 14362001475) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 8265096207105371308084) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 1098968479434702884) (lf 8389369941) (lf 8389369941)) (node (lf 3162383) (lf 10066984982) (lf 3162383) (lf 3162383))) (node (node (lf 1466531) (lf 116557896908878) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 1015886) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1098979474550980664) (lf 7852564549) (lf 7852564549)) (node (lf 3490125) (lf 118759604551736) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122313) (lf 131954482741360) (lf 9076689898154307928120) (lf 1122313)) (node (lf 61026184060943) (lf 95668115193886) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192783) (lf 1130485979371716622) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913796782) (lf 78074452492296) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 783713206245908614) (lf 954862087988478004) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339772698647) (lf 954857687324721196) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 1107970730551590934) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986815033) (lf 7969732108252646506510) (lf 7986815033) (lf 7986815033))) (node (node (lf 3825377289) (lf 954848892573876252) (lf 3825377289) (lf 3825377289)) (node (lf 8389140541) (lf 123157516910646) (lf 8389140541) (lf 8389140541)) (node (lf 6376054863) (lf 1044926383417786406) (lf 6376054863) (lf 6376054863)) (node (lf 3227941) (lf 828744800177422358) (lf 3227941) (lf 3227941))) (node (node (lf 30239724199943) (lf 7526983236581629083676) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 15033401440) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1071964473856475204) (lf 7047274567) (lf 7047274567)) (node (lf 3424599) (lf 127556637229126) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p33976 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc1c17d52258c0e137c2034329901e1d4a193c32706c20ca2911c03d02061bca8c8c1d123210bee0e982fa8ec720fc3b15221801a00240b3521f801205a217dc60100c6082217bc2fb06b20bda90ec569243716142ce4ac9a4322d441c48ac8a4330dfc1bc837b15a505be0b78f1d03023f7a0b7c17f030a3c920b5c16f002a05aa90bd03d1f5a0b4c7984ea59d023a941698e8ea42b0e7c2be8738a427045409f52118ad21b6e28f859c8daf1b6c2da86d68cdb006c05c881e8cd319b42d98668a41f214c3c9c83d0f25483636486cb1739482e0d88115103d482639485a2a40f08e4145484d8bee07ea3cbc28b109a213c3cb52058c6a19f2901c097019d480635986d4a3ff0c5c189837484330ebc1d88218a3fb0eb419051fb8b9600928fcc11502d1418e2f784570cd920b63db882ca0c304540a246f3812e034a377c6ef0b7a1bca82fd06120c61a2482f50f9833243e42a851ed826647b28fbc1db23eb187410c51f3875245228f8c36304d516961ed85690ad60ff22d1c5a50a6a168a8f7c3db0be60ff42b884c3036547b62b881b2a3d716c433e51e98dda1bac18f84fc836b065c0da51e7875219f28f2c5870b39478e04b80d0a3c306740cb80d0a3bf124c35f51dd812e03e28edc2db027d47660ee8241004946de02d91b6a3af434c09f51d5860208228e9c3a9078d474600b85cca39f182c202c3d50809473630b867aa3970f540338406a3930ae41ba51c786ba0dbc13451c583b618642e651c38d021d324e1d1c313861b1c4df51c38d921b2c4f351c181021df63be91bf90921d3a3d1c83f0f4546f6311820723771a0441251b5908e1e7a8d4d1a9236a02028dcd19f0fcd46de1ea84050fa302043e891b5908e1d328d9c015003603e28d8c6f71c8146be11f8296a35b12ac8d5c8510fef21143fb48398e2220e235cc5cd0e2e1ae42a851a987aa074c3c287d104121b9420351a78a3e1cc28d2c39d07711d0642687412347204c2c8484390a21c2c3a1c743108546862ac871a87d30f4c1f4519f908e1f428cec53d0a9e11720f3c1d103cd1c76388871ca3370a5c33f471b8e221c6a8ccc20d0cfd465e38883850e39464e8c986a10bda1c9c88991968d6b1c5c35a51978a3e1b4a8c9c6a10bda199433187290e4e0e3c2b591930b3a097c2a1854501fe444c871910b0daa0b741ba519587a617541f451938e520e3c07f911321c6442c11f86d505d209a235ac6b50aa1464616685d7006e07a206cc1150281035606a800b01b11ce639c8590a31f15bc1f6845ca31b064c1d1814d037d462e0c983a501c207028bcc39d22f146261c486510e41461e2c98739877a0f3e40c881b0f81072e0cc81ca8293138c89587768287050c0068148879b0f3c1ab83cc8e6f001c39c8736881b01e42064767908a1d9a206c3dd09f2186c20651858bae079a8c1c31f22c94606359831d0de145fe1608374a0a715bc2305051a0a21bf4829517d8e0e1bfc82c517b85720c8a8bcc37f077945de00d8168a25b065c8965175822a05b28b9c3db03b2013c0125171892215428b7c5ef08a60ff28b6c23f04d120ce4238832a2d7327464d8550a2d3459c41347cd901e1f328b3c8490ef9459635986f0a2c70b1c1a45161822e0dd28afc1150f07012c17781448e7f1cfc3c140a1833a02828aec09f01f144b62a8835f036d1dce8968772a2b7185c30f8298a2b307b4012514fa29e1dca8abc6350cf545560ed8218a2a7046c0b35151822a059a865c56d2195453e42c8810a29b04e40998024a297170c36a5149847e0a728a3c56f098d451630d914387ba10328a0d12f0b2544fe1ee861f081944a60cb9128a27b076c30f8218a2770e441e551398cc2117a3aec83f0eb9449e0cb91268fc321643f0482f907e20ba89bc6b30da544d62b5845ca26721243e447fb90b21fea898c76b102544be86e8812a25b2164425480190362002895c7430ffd44a62b99127872206d2892c7cd101e1e02891c38f203143362b990cca2431eac422876ca23f1f244248826a23b06640ce80f8a2371b241c2871ea23318d433251178f5621144285115847e0a62889c5bd0b8619ea888c5b10b6619ea887c74710a94436051863f203120ee30a86ec8e8b1d1441d50ed870e43b2885c38f078d440e1c19102a2130cac1b482a0a20f07740ef8374a03308fc13747c38e221f0a37cc6f90dee4062882c07101f11d2e3a587ad0615440e38885670d921c7a880d0e5077543fe3dd876b909e1daa87ed0e5077143ee0f5839304d143e608e81ca8f53213c3d450f787be0f842a850f5856a0b52879c507091a12ba878c1230d821322877c64b04b143b62b3864b0e4143ae15c90e9847e0e4c1ba50e78322159c0d250e5a1ba1eea40fc1b503620e540a247c38ace1c7a341c77b0d03211c3c240ff8d0216ec34140fd81fa004c07f47498e921f0a3cec7490f391cd639a881f0b5d1e6641e8798a1c70ea4394479590b21e52870c115004907360cc81cca1bf124426448398d3a1c8441c90dd909e213286dc06901f143663dc90d790b21dca3bcc81b0ef14356051826ea1a70d1c868c38d078d433e1c9826aa19b065c06690cb872e06d23a3c7470edd0f0623f857b0b2506ce0cb81b2877f0f041a583bea19306442ad837d0349431e0c9857d073e06fa2cbc43508b516562cb85230b29) (ReplayFast.packedGroup 6 0xf2a98cd2db23514c5e2b492110a7e131a98ac4c502894c4e2219194a623473c8dc8484a61f12941f3530d86b606d2985c06b23f14c26188816ca4e7018c939530785d61312982c61722854c0e2b484c6a327017c8c951bba4561a6c8dd53018ad6116a97fc635101d4bf617e816ca5f704d409051a9806a46a297cc6b325794bde2ef83eaa473082491c8406a5eb054c20352f386ae0caa978c5410b414bbe1c881b2a5db0eac0e352eb85760482974c60f249d4b9e15f8120a5cb169c1f452e3806a17fc8d487d38fa6101a970c4c725bf151c22e52dd8a82167296dc7eb0f954b662c381c8a5af10dc0504d519a9e35442a85109875a4422952c44507d14a361f485a70809499e88f920aa37746ec9055247a416175401c882722660faa921c5ff080948ae02f92a4a44b1804103520b8baa188a8f4c5ff0d3610148edd1b9091146f691c924ca35311148ca50eda1da473a8d3c0b10049464e969860b04f643b28c4d1132579461639283cca2fb161c0e6511b8c1a455a877c56d036143b63ec878d040d414617e816a90b3019c92346098c1246a2427c5ed234d212630e91e8908f065c905481f832e207a422c601237913d62e884f4907f180c921483d8c6a464a41bd17d20a1208e1c490ee90430154952481b8d1a4a3240cc0592491203e1ed922a901b019c933480b87aa4892267c067099d202608b91da900f07448c248058e2246220d2c191034906ee0c981ba8383064c0e047238e221c8a0f2c1d103c9078e0e881e283d307440f441a78322069a0d4c191035106860c881a0834706440d143e587a60f921f3c3d307cd06fe0c981be837b064c0de420383a6080a203c3d5080d081e0e98206840b074c10248038e2243b23e2c71122351c7e388871e88070f5420147218e221c8204ac7c501291dc63e287708f63206c3d847df903620623dbc81b0fbd1d563db87548f1f203c3c7473d901e1cf23ebc80f0fad1f7641e87dc8f5721143d547a7909e1e9a39dc84f0e751f6e42787da8f6721643d947ad90b21eb23abc8370ead1fae41f87ea891f2124247475b90921d6a399c8470e6516be41185ae8fe320842d74533901a14ca3f7c8070a651fb640485328f67200c29947b1901614ca3d3c8050a65123e3f6848e8f1f1fc424747578fde123a1aac7b306a91cee3d88354856f1e9c15b423d8f1e08f204ac7570129001e39d80068e671ccc003473d8e7a001a918c5ed24614b562e18664a5a7182c033846b080949ee0cb927aa503018494052d18ada479290ec51924394936033924c8433076c10c484d83b221328efc71723bd473e03391cea317160c8c552cf8752442a8b7c3db22dd432e0cb90ca8243066c09046bf8e2e1afa124c1dd049110ee1ef843a835f065c0d741b1832e06c20dbc197036d07ee0ec81fa87fb0f6c1fe42c583be0b1224ec3e1093907260cc81c8839f06640e741c78332071a3e1c38b0f8544f603d913c9dfb01840338efca59b0da41b18322a597082c0b552c98d0e19ea963c0e9004909ce2d4867484db09b41ad8272a58b01bc8a1522984ce0dd2875c03924511ed61d690ea8edf1dbc1aa881b0f694b0e16381448f1b1edc3c652c1886e118295fc61509d220ea95ec6150dd546f60e9827d0d2246f295dd1bb0c454ae600d80faa56f48d4311466d8ae619b23fac84f0fe948a61e985d524514ad687f83b6a54f0f5495352b38c3a0c6c8b252b180f244fa957c07b227d0fae1e983ea8413074c104527383a61804939524383a64a041429242a3eb01dc0ed831f23e94ab62f69136a557013401252a98a06188421552a789aa101a919c1d324651ffe29987ff108a201a952c60124914a8e04d8550a54301d48a1529f8baa17ec3488622a53b00ac040529b8c3a1baa94cc02f252f20ac3a9c80f0ea6020294ac6350cc520b63aa882d0c454a4e416875489eb1a5c31144f189ea13c2948c753055a203c3d244b7896e1542947c56f09911d7e423875e906b20fc41a528d84a6176c22486328f0b1e14156528b820209d415651b583a646d2944c245052d1ebe42c87af06a94a1e1c982f8a493074c924528586361bba941c5e50c6a1a7c33352818c0611c420244cf85fe4932265c4cb0a6e133a91fc067247d49fe1c78268a4fb10143b1c0e70ec61f5293dc571036146d610382b10f0b46d43c2527986b60a5a93bc5b50dd549d61d3832106b20f1a939c2ff041149c618e816aa47f48fc91c91d4a4df099c33251d583a64752319c6330ca949b62df85c1004949ae1888374a4d309d407d526787aa0c1c912924d247348e43eb445588aa113c2a844f189e21542932c05b247d498e34f9204a34f469c369526183a601648eac60923a9497e1e9802f07d5497634f860d0cfd496e34f9156a4b3028c08752578d3e19fa92ad22f0cc5494e3b58774a37f091c1ba47c9a37e1f22916c02f245949460e98609060e0822927c6b30dd549360e9860b0411492e3068684a49309ec103524787aa074c3058209080e0bf426886f0a48b09d408052438fae48e41035241808a036291fc3d50c0e134c203523d89a21bba91dc4bf02811f4e89987d2a473203c3c552378c2a1bd4274c5c30d09139e27484e70aa148d68cf8824a46709f410352318cca48be2e186d2a45b0f4c2ef84a307d548ae35985f30b9948a625283eaa44f)) (q (ReplayFast.packedGroup 6 0x20ac95b8e32a8bb153c0cd853d033a076c30c802507b60f742e2846328ba31b46fd8e19006a51a46ab821d043e30ec72a805b0bfe1754040832910564b24311546987b637ec12788cf28cf1114719546587b637ec2f1803507ba3864112945f1875518e43083dd1c32201c3c0808f065230eca30c05b0101517629e854f07b6118ca2d853d0a9e0f6c2318251119e5174630844318c951761ed945ca8bf016c9cc545b87ba0f6ca2d8253119e517622484471bdd516e0cd819718c2318c62a85db0436087410f8c5f181a31ac01786970bfe188c413913307d6127c0bf8141189d51666388c6d0ba20d741b7826f18b6066c1b2819d18b20a6413e945704a231540ec802507ba318c0338844a8af066c0ce88c311820092a2ac25118a9514e0a781bca8a302ac0d3465d8c6208cc0ec802503ea173232bc6570cba1732a27c3e107ba13f2a26c55922021c82a25c55b278151260ad816100490a7e177829ea88f091414e544587b60f7c22d54438aae500aa20c3af0b12058c0e5543f8af22e8aa1ec5bd0b621b62a1dc42d084a18448a15439875e057c0e35437a29e1652a1ac6250812108aa19c0c9036d50c60e0942fa29e1642a16c57d153150ae2d885bb285319ac35447b18e221ec2a04c55f0d9a1c8c8d590f2a74b158c9d29408a84f0d6c1ab93d7841a4f5a14fc5f503f50a6e14f8363053520162ab8804a797155c9e58804a84b12343d9432784160c9a3d8c7b10e41508e2f581faa843030c0d8541f8ab21f12a0ec49902414fee9fd8850a83703843cec28b0f3a11da9e7c123279d50662b18720a82f0bac36a5413863201dc8a8479b8146504a3bcc77905150c261a683088ef31de43cd5415a812443c0d453ab8ad24eaaa09c123035d50461058298a81f185433e540d8aaa14442c65129818644a2a05c511095d502632885630e45501e2b18804a80b048c2565403885e112aa00c48d0a0e138a9ffc5850b414ff629484aea7f71fdc257473d8e7a16ba9fcc65f0cb217329fbc5ed0cc54fd642b93b8a7bf1b249ef53f3868a0f1a9f8c56b0b394fb605e93eca7df07ac17853ed816600929f5c1eb045d1ec63d88854a1fb43f438f53e984220c829f3c2b50d9a0b529d4c55f0e164ea438f53e587724f8e8728720a7c3031408753df856a0b561c282d4a7bb15b40d947ab872e1eaa9edc49502414f6610a93d781de0a5a3fcc7710ff11eae2b693a285ab0b543d588510e3d4f561c585670c7e1c829e9c1eb05e54f461c793b4a79f1b0417a53cd885e11da9e5c8550fbe16329e4c661018a09ba9e3c55f0f894f16363871aa7870bac36b53ad87624eb29e0c1270349445e88b82d4a77f43743e251f1a3e20f1a9dec0a303514eee2af86c70e3d4ee636387c2a76f04ec0d953b587520f2a9d9c56d25dd0c2e0a9830aa76314fc26253af856a1eba9d5c58527554eb6078917c8b3f15a42cf53ab8a32167a3cec79d0fc94ea63a188508f6f1edc42a53a790a21d0c38753a590a61f7422553a3818206d29d0c2690486198a9cfc3a7068243429cec20b052d3ab62b69126975f2bdc5d780ab148d3a2e2b681b49d133dc4745806700ca3a22745cf711d5a018c7454f7180ae016402d8f70a737178c9a550e180e243823f9c60b040d12ce3d987f309654e668e0934aa72f07ec0668142a72b01cc963478389821e0a9c9d173084d4e4601691c126e94e3e2c481ca8f33180402c922504120ad41d0835585161e641aa538d8c02175c95b538b808e043a97bc4a925ed1e4634380fe85070e441e3428182aa1cda12cc5d7005a180402a874f0e9a459c340880703d220849128209056a0e0414082830f5e1e4412c538980564ce29c3c2cd03c54e162769142a70701549c0d22b0ea71d4c3c5537f8efa07a28ddc5e323754df62c481cca6f7043406a53798d6e0b129bbc4f722854dd62eb934aa6e717dc02783fca6e31e8c156536f8bfe00b49b6c5d710594dae31e8248a6d3175c2fd869126864d2a9b3c02926cb0154040536380520202416c82d01014d8621e83e889cf17ec347846909cd4d7e2f183e903ce10f412586f2a6bb0fac1f4855d091a1fb622587dd0fd948ce3029232a6af0b3c9ab535b887a4d662f183e8a6af17840f452a58bc64a929aac603005211a48db535385720c929a8c60500b20a149a7c0812386081a3acc7330eb202ba95bc69b0c45139e95b8404897312e4273534d87d2447c311533180d2040c04b9330a69700cc12781e6a693018c17f8208a68f0e4c80c5345818a117a9a1d167104e188a8f4c46b23d14d0629f859ca67f00ec2f19339059a4cf63e7873f03d14cee033860b24654ce625283eaa66f0d8c1375335872a15cc0d952c38076175c31188272266459c1f481e7087a092c91151bb80760fac0f4849f2585119630091ba88bf117c29c8464a5fb1a04998924d00364bf2999c60b00ce09f423490eca61f00e498753318c16019c3409269040d4cbe33086a8a58f0a4c30c9154a4cf045496391f88d77499c8d444bb89361aec09044b7897612da996c065254d460e30e918284bf097c31c8098a6570e9c1e4528d806a111494653298b221e9c409528d890e1fa43f39133233e4a323b1c061250209fc3b1532785720bc2992c2470b994c8e26183fca64309fc4d9531f8b76198a98ec63d01330264124531b8756) (ReplayFast.packedGroup 6 0x363c6a58ca0a55b4ab426186b3033a066c8b985ef06ba0dac36a82f1033606640bd8181194a0c740b3526d8a7a152c6e28e031c0e17b495686b3282e131a8fdd1fb0c3218546c751fb9cea18746c34e6f87c61884735c5030859399e73391571ce1399e2f692ad252a39d272ac6352389391e0cd81970a7a152c0a09307027d38ce0cd819909da05a270cc5d50bae366c0278d469bf7066c0ce85c923f536be20e82329b070bf49264d57833606749364cc985320402636c5bb0cd530ee0c08cb291871174333485f83da199a36cc19b033205a2019c0331a1911062208780806700cc1ae836f04de153c29e885f18da1b642318dfb118630ec0209455011638cc64cc4451341230e42f80330db237ec63680271cd6355c02588c31caa32646c18cc91ccd360ea3982931b5e360a664c6910bf61aec7194c9990be00cc36c8dfb004e31b47358d570096230c72a8c9926ce1d3c89991a91c65230e6fd8e6b1aae3324737874f0e9a44cc34094631c8e3864a2e819d0332182c40c88c29c8f10546648dfb1c8e519c987546380b2517610f8d829cdf06040408e4700b6105470c4e6ba7361e043e692a51c651b66636804f28aa010c61d804f1aae0134664802707ee0fd4a2e874f0e9a459c8cf81e703c64dd42f082c71caa39ac208841b1c32391c93286d90d6639baa2ec0810302016c723840f1c312bb60cb947715d1217e019835d06de09bc2a7853d10be518c1298aed0086118c045945d134151de0948a12a8cb02440574aed8066217c1ae836f04de518c129835d06de09bc2a7853d08c230bc2238aeca8c7009c2a7853d181a010c020803f08c63184a2a8c5528c631aca2e8421189e318429e854b18d2131c2528ae8a8c7201c3c087cd2626319242fc85f18a5517e02d819d033204041498c5912ef182ca36485f92ee094c03f803306ba0dbc137854f0a7a1184a2f844728ba38b402786971f4207449ba877b0efe1e8c156827528e60424649805510bd517e2a7853d08c2094c03f835d06de09bc5764daf80b21804a364aed821e26824bbc033004e2bb42ee945f004e36ba42fc027032e26844bb885f088e5174053804d0e66049465f4daf8bba4d2c3bf875d04a64e6400280af088e51742088e0e95db094c019835d06de09bc2a7819b0a7a06745769173009607c4114846328ba2b2c6d7833d196d36be0cb812714252bb6129835d06de09bc2a7853d1b5e11847d086990c622bb2a2dc3e928b31f240404daf888e3e826a5c19d03320a4c0804cd98632488260fc19b033205fc0b98d4b19b20c640b348ef8afa50c245ac0592465224613f82ac906304048b5481b88920fa2323c81b106211063e683e880670d741b7826f0a9e066c1b2853d033a110401981d903c245cc60f802508c6191c448825328b631c462c945905321a3413e8c6b0c6223ba448c3dd0a7a153c231836f032e0d946368e671bf6386445a82991b0609f447380ab112122d63018035043a087c61d8e5500b6020434892932415191e696835d06de09bc29e854f033a066c019917308c607640128c1f03c211041b2945b053222d2019c44106ba0dbc137819b06ca06746d7864728aa2334019829903b600941ed945d07b631b4a338dfa806751540cd819d28ae51dc45a8e671aae09f40198d8303b60094a3194651ca922d6a2b819d033204040cd819d28ea076c01283db116951dea2b819d033231c413f810118995156a3b945518d9191e6d7844106ba0dbc137854f03360d9429e819d08c60f6c01281db053251cca3a945728ee191c6365477849e094c6ab5475a8ea09fc13d8d86a8eb153c2a2853d0a96321413e916aa8e706740cc81009b5f11041ae836f04de153c0cd83650a7a06740cc8daf18b636cc6a3947304aa118c1ed802503b60a646b39457050a0404643444186ba0dbc137854f0a7a11046d78c5b183e1184a39cd4704aa23342238da2983f316c6d7854f033614f40ce81d922e600942318d9b07ba11242ed80351b3e21bc1f4808f0f9e307c3aa9460a8e335bc13d8c8c8c8f31646268c5504f60944a2b44418882153c0cd853d033a191c128825318aa07648b9802508c60f74631945d18ca248c34c846b1266313488e946f811e18c4213546d833a06640808275269d191e220835d06de09bc2a7853d0c8e118ca2e88cca8d70e7c1dd48cd8336067446688cf00495176a2e844708863182a2ecc65089237ba45ac19911a6233c45a80e1191a1124626464788820d741b7826f28ba153c0cd853d033a0f6c8b9802511a2118446694690c8e1976047885c8c8f065c44585c70b82172c0cd819d0cba2354323847d18ca30bc7d08e0f0152517a220c35d06de09bca2e819b033a31b4220802503b2355c12788d106ba0dbc137854f0a7a51ac23088cca8d7171c2e085cb0336067442e808f0cba235423e8e32a8d3104c20882329813023c119444186ba0dbc137945d1b0631b4337819d03320f6c1ee8dfb1c3200d430580670882355c12785e303ce30243bd44419b060f7470c80670c160f6c6fd8035033a06642208e55045630ec040874d18131a0492488c3840e491464c44419b060f7470c80670c160f6c6fd803518120dbc0c7819706ca1754a3487cd0fae0fac1f491a9080a101c2ae8441091a15fc3d387e308ee036c13d8297112202ac46154698c16))) (q (q (ReplayFast.packedGroup 6 0x67441886350d3e1834941867f03da07ac13a802511fa0cec1554c4980523122418c54f06de15141b2853d0a9606740cc8299106134a63498469090d312602d821f045235ac969860b28da322261bc05b1c51308e61b874d233e1a043a78d0d049e092c01480331866012c42f8c2318924d546948d5b250646746f38e299a8a4b4c305946d1905379e1ed819b033a076c7374d29a6aa44cc12580290a9e066c2a2853d0a9606748b9845d250637fc1f485a7236e11ac8b5946d043e361a624c24f0496153c0cd853d033a353c8b9845d25063874919821f1ae5308e6868c330096308c42f4c379a1a093c619804b10be4d8c611c05b00b235cc10f8d4e90bf066c0ce8c6b10be093c611485f98d630dc7168e150336067442f8c23a726355242fc85f00b600a40ce819926aa02049cc8e590e9e169c3ad9465192e51b408082931afd217e02d8029033606740cc84451bee45cc6aa824f01024e643a885a70f4646dc235847d2516325a025cc33033606741ee885f03b600946118c3700960134662840f0302390a025cd0d1866217c6118c6b186e38b46fb819d03360f740ed8025004e44946aa804b198a10b489f84ed02e633ca611c85f044600cc20a8c4918461a946f381851a51308e2a7853d0822117442f803306de0d746114c498a9e14f4208845d0066217c1b7835d1186308e10f82690cd1306e6608185196d2cae608835d06d6088c61182f1059a2b44461c6a51891217e71480330bca0f742a7819b0a7a067459586350d3e230c0ec9173004a117442f48c3806638a4595869f0c6a17942a7836f06ba14f4134841111852cae9878c1b185e38a4686836f06ca0a6461f827d0d2610446178c0d0a9e14f422e8c27088a18c4595530f9a1a38a401985e507ba153c1b7819b06ba14f40ce930f18b20164a33845d135e02043a68681246651f4638547f809a32fa987cd0d1c5200cc2f283dd0a9e0dbc0cd835d0a7a0674a33845d261e51f631a869f0cce09a40ec9158a61f00a41ee819b033a4a940ec8025009651f402c80810e9e1d348998681246638dc6ff8ccd088a4c3c20a8e4aa8fb4a940ce819b07ba0764012804b28ef32bc0c084151af54a9601494771aee35bc6a29125a7364494952547780520164040874f0e9a459c34092331ab64e6c6ff5467882238a66198d0d033606746358c371c5a35fc7148df722e608ca714c05900521114040874f0e9a44cc34083e90b4e20641038e29192d518e02c8753246551760cd819700960b9c09f545598b2361c6b98c45190926e614c9472935f00a40178c60933f26bc4dc899f054a273a4dcc2a3054e26a24d7c99b135e26e28a5d14b0cc926be15489aea82f180c8db536f8bc64e62983c02d00523152932c04b053d382e3408819192d377e02d87d124c93596725929f1be532563408820986734346198ddf192a31a4632869b26de517462a85d7005a5154194882b0c4617e42fe9417260d325664a947f0a9e14f40ce819b192a45cc22e80330be207646b283dd004a382c31a885e9c5309d4a394e0b833a066c64a91730c4210b46868ddf18663254705869b28f9382e0ce819b22e638a471b8def0d22382a64acd0d1866377ca31948b29064dd49b48c950f02519c194869b28ee38daa41cd0d1866518ca458ddf1aa63e8434d9483290a356aa41cd0d1f42377c6a98c3328c6522ca3b874f226646a4a415463805206740cc85ff00b646dc9c88fa126aa52326b2cd0d1866377c0ce81990d0e518c0148d6528fe522c2ff805b255a46dc7d08469291b11ac6ad8c8328da04041498d44a91718842a785450a7a152c6a8939126d2016402a80571c3a35cc6488ce9258e522618c8236a90f37ac9568d4ca8ff18840cd819d272535966198d0d1bbe518c310819b033a359464a8d5322e610b264ad39126d2016402a8e4b1af6352c64a4d65806634346ef8c3328c61a1ca338d6528fe356c7d094858bf61aeca41c40f1a9952060528732a8ff00cc6868c331bbe518c6b2868728fb0f740cd819d03b245cc012804b1c1632e4a3dce3302e63392a3cc5c30cd5382e1ee8e0b104e44cca3c91a902e638cc6764e0ba53e482c2fc85fd282e39d26b2c68728ce0f74014819b033a18d4350861728ee1d3c1949133105635940ec85f122e651e42e68e0b2352482c97b85fd1c761acc71f5479833606740ec9173004a012c65f91a9197151de01493670102016402b8e3319b6352c63e5467849e4dd49c8877f00aa015c3d182ad04ea38cca398c7ca8c71a1c634936f28ba31542eb802d28aa1d3c899916703d2518c2078c60a8c70b1c62a802d0bae0fac24f86cb0dae31d2a2ac08100ae5152a2ed36f07ba066c0ce81d9004a012c627817328ab38cc628536f83360674631936f0bfe016c8b98c61005e4a5c905536f98aa318c956c05b26dd3116048876388e21d8a619d2ad184e377c6198c0d1a1a30bc34d86bb0bf217f42ff8c451856505e2759142a55b3034686803306de066c1ae819d25594ace27592b29cdf0fc40124ddf9a1a00cc1b7819b06ba06747378ddf181a309c956c5ef22e609a460c9369187e18d462486a10cc949b630b91569bbf343428180330336067438387010dfa49b48b99307255a31d46ef8d5f27224da402c80551ce2362c64f831b258d4c1e63c8d6327224da402c80551cea) (ReplayFast.packedGroup 6 0x87413488e911d600cc42e808911a2268a475c1db0336067442fc3dd10bd23a66328e371c5a4da47d048e7a6ea4dc43bf48d191a223ac466cdeb08d237fa42ec19b033a00942db85c50cd51f3612784451aaa356c98c8d288f4b0014112804a8cbb31941278fa085570aac63041e3825a5022025c1e3009502b62a785450a7a152c631824f1aa1012e1ae836f0f4a09a402580051a1a00cc1b2829710ba02b4a3a82731182093c46193750f021f3432e91a928e1197632e80429187325c13d8d7e9183351413d8c8284e718d492e40ad9a1a21741b2836f052e09cc1ae87a504d200140cb80ad1182223c12780ab1a9e2394209919c8087066c0ce83db00860092056c273000a066c0ce80ad10bf0234012485d86ca0dbc14b8273000a34346318c59189a09ec1ee819b033a023442f802484e7012c0028d0d06de066c1b2819d04e6078c14b885d18b23134235827b11d226cc044802490bb0d941b781e3052e153c139835d0f4a09a402580051a1a14f4473845d10ba111446188cd049e23ae0458c98919b351477e8c830c1611ac048827b24f9230e0cd819d004a2334461892091cf0d941b78297033606740218d57004a171c42f868528e9230e127889188d6320a42fc08f10c521766a68c8d1ade093c235827b15891d6e1b78365137109ce0f182728557093c6a642738b8a0d741b787a504d200cc2db854f0a7a0f6c22e86670d0e012c6868365052e09cc155947525061d6a3d2c04b000a3434019854f06de066c1b2853d033a07648b9804108ba355c01280ad03c60a5c13982ab28ea4814343869f0eb71d6c6428d6f08d60184946475b8c1609ec64686bb192d0aae47388eb088a11ac646427398b23134235827b11d5078e002808f223902b61ee8d1a8097012c0478004809744746bb8c65000a34341b7819b06ba0d940ce8297192609ec4328863004a01041348fa1049e266a002cd0d06de0d940ce81990096001470780ad1c6e078c14c8d77020209f40848c9308e226ca0f1c005185e012c707805b118634346328c3310be066c0ce81db03c63e841118dcd04e600941ed936f1bdd09ce02d824f01024e643a785e322ce37bc9c3947e83c73434619804b043e217a056c0330c6a3434619804b10be1a7c306867f000a30bc707805b11860dbc1b280ad052e25dc6bb40ad80663434619804b10be0dbc1ae80ad043e09a2056d2831bce4672002c2ab118609cc6868c330096217c0198891000a02b42228c6315da2342056cdeb00b611a42358dff191a18d434f860d0cfe0a4c4bb8d6e800b09cc15588c3112211f4686843d1866012c42f80330a9e0dbc0cd835d0a8a0d9429e854b033a06641ed917304d24a0c4688a131aa23874127885d08da1e843d28c910eb6459c194810103c6020414c800503b602b40128127009a32f2509c54f0a8a14f42a5819d0332016c234846b1ab645ac1278101010209d494848d19846318a461c19b033a4c1c8b989ae91230aac025889118c634340198c3310be46dc2fc860324b631c2448c2ab04e610f46868c330096217c0198445112237ac5748d0d1866012c42f8273088a224446182ab1bd600cc468869f142523461ae836f04d207640cd819d128a4562461c0331a1a1a1c349911b1bfd224615580291a1a09cc21e8c330096217c019836f03360d740cb819d22e609a49418631175e1a4c6ad8e1d00b646dc2d39398855709cc21e8d0d1866012c42f803306de066c1ae819d181a30ac2228c2722e609a460c9283049e30fc349846911862bda139c0331a1a30cc025885f033606741558c0d112230648b98c2704e620ce306925a84e730ac01a819d033230fc34984690c0631146948c0f0fd21f9c0809133106609d413983e891230d741b781e104d20aac6068d0d049e00cc619804b10be153c0cd8197112230444689283233a01348c7814091a330ac0cd819d187e11a457388d111a64aac8ce489186ba0dbc0f08269181a3434127804b185630cc42f803306ca06740cc8123112230fc349846913462cac664810891230d741b781e104d234340198c330096217c2f286350d3e199242ec19d03321a4c44882ad248a3242155cd0d1866012c42f82ab10ba318a611c46918e1217602d8d0d0336067442e8c5522e626bc63080810e9e1d4489987eb07d234a42d38c71236e2bb6235945f1899217602d80331a1a0dbc1ae81e1005a09a4040874f0e9a1d44899919f0fd64d646308d2918e24a0c6f38c5925a6182ca368c4c85573434619804b10be00cc2a7836f06ba14f401482ab03c24494134885d08ba37ac574d28314274d546ff485d98463434155835d06de0784134804b032e217450989a1119a042402683f515d22bb461b8cbc90bb0f6c1ae836f03c209a40cd819d07e20094087885c986f00a40ce819900b64d549cc80810b4e1d3c8b381e3020251b40978caf199a082c96342ab9a1a30cc025885f0066153c1b7835d0a8a14f42a582ab04d2354402d802926aa02046ad874d2506467c8ce8de7186d0aae61180291a1a00cc619804b10be153c0cd853d033a45cc22e8c49043e08a46b98dc900b202043a7874d0ea21d6c34087a328ca48cc1554c498052016c3e8805b0a9e14f40ce819b22e6117461180291a1a30cc025885f0066312404093550e9e1d443ad87a328ca0aae10f81d90336)) (q (ReplayFast.packedGroup 6 0x35142f88265008e08d40fd82e91b1635dc2e984e6808701f402180ac81cf24848db40ad800a0dbc1b28073053202b2021c75f1a5a18d4002807d00e201cc4618793008638546bf8cf3101a503c7304043918601f4002807100a60024073878b06521f5c04089af005200ac6318c51189e010c2ff932d18d1039e461807d0ebe1e4c6968635000a01c40399205281e039c6b98ce9244e388a073c00500fa01c4039805301ce084c01480810e9a467c3df869b1aee33b44068e3e8f7f337c4058dbe8f270014038807300a609d407787931c2a35cc3df92248f27001402983d50f2631ac6bf80290c164d3a3c9c00500a601fc0cb87930f7e48946b38c5919b64e4434d80291a8a21ec4c08081046a1d343a8945d0f4632bc156811329011efe00280530f160ca4040802918a51e4e6328d7700521d4c912475f9a5a1a846a046098ba6188a109c0e70052084c6bf8cf3101a3982109c5f9255a02043a68329233e20ac311920b0ba6084c66d860919fd084e2fc880b265a358c7288e071cf205e425e8de305d250f2073cc5118b2203463c40ad80fe1efa03ec8c3000a014c03e8e151b3e3244631809126ce1d34340875f245635cc05680e704fe084c70e40ad9922367c63193670e9a1a049158d73015a084e0028d2d0c32083490286a11c4d02b664887931c1d01f605688c3000a014c10985ff00fa30fc0148081236e1d3c3a683292266467c4158c450096014c03b8c7d1016328464385ff1a5a17c400c866f0c6a203c8e28cbf256d3116002807708d611c4676880f8bfe014c20384d1002e202c62281fd23f634b46f78e371c7e18d44078e3b0e064a146e64c4583fa47ec2ff8d2d0baa482c1f483eb0d0e10f424f8c6104363112630d1fb1a5a1c0c7334c458d0e455c6ed4c3f8bfe3134630874d233e10142358c6480fb01f40148c5b189a31648c98c6480fb01fc002807d0bfe014c0cc80810e9a1a048cf840709a230fc6429051249930fe2ff800500a602043a68681236e11ac6d185ff236e11ac9158d76842700140298dab18d6325c01480810e9a1a041098cf300ee35fc3058818842734b46d58c9718d600146228e59118601fc0a5807d0c32084c13a8e65112318d4350867c8427014c01480810e9a1d7c0488c3f01cd02b6461800500a60dbc1b2930701021d3c8b380ad0426083414b40ad9c2a367c05688071a9d084e002807f0466084c0299307118602043a6919f199217fc8db8891192a4ab462a93910d2231c2448cd2d0c6a19fc34392ad11223e82664c00500fe08cc109807700a64c1c69680810e9a467c3a79167002e36ac6aa8c6b192e33cc9cd9399188a202c6fb85e11cb2398464cd2ff1cb9325664192811ab531566cf8c871b5636cc2fd8c2388e246da461c00500fe01ec4618232936f35fc6c3929f1add230e03f800500f60d9403a836f052e042462a807500f201ec02989b718d633cc64b8d7f1186308a4dbc05300f601e403a80e303323264a3a89891366102c4db8c95029e31f264acc6108da1d3464a8d8681c7324c6768c651aee3184014809104f6038a64cc0171a5a18d42f880190c2e173403a807900f6014c34d8c99190a31f46268601005202043a683290d0220ac9138623194232fe2e986b3193d326603d8c610e9a1a049158d0898c34d9c6294c5586ca001403a836f00f60a5c03c80171a5a359c6438dab18b6337c6d1860100524d449b38db30e9e1d3419486350c2e44cc340882b2352489c6cd8dbf101e36ec2e986230d0e19f2624d1410e4130fe2358e2c986f51546b34c3389861c046af4c2f82060012615c009007a0012613c19b033a17142e38024984700a49b3809101c7038c3a64c19a386080a608c36f06ba065c0ce80d101aa011c1354c0f833606740ed807b004930362f1803b175f47040f345ad8a9e065c29e819d01aa033c024845a82ab137c4a140e383a61d7c34082070406038c2d681550e652cae300936c936309ec4d84aed80ea51ca574c00902012b9e96d83e89427174431149b980e604024cdcda31c6e48cc6bb49778ace0e2c39049219b4611a46cf485fa316217686c83ba8f7f066408780fc8f4b012c3c9c46d08d638723c2c5670e4119763c987be855711b4638404b8a9e151429e854b192645ac2348c908087066c0cb923a806709f43c29232800b001402587a5006608947164033800a012c0ed80430f4a37bc2ea8c6500660aac31a854f0a7a1174686836f03360d740ce8221043a09a432e8fa12696459c413885d004a0f742db8e0f0cce17fc343920a90bb3e846e6835d06d600fc0448cbf05e20b344ce47a5800a012c0ed80431a1a066c0ce87a5044a087442f885d1bee3554475c44511d300d412788d18bc6110622081e690bb153c2a2853d0a961a6c42e91a90d761f3c2ff873f26ea354242ecdeb1a9a17fc3e6d3750bae4d0a3d2c0050096076c0218c611a1a0894110821d18d6317c62a808d007617540cd8197033a00941ee8c630bfe4adc413913322ce0fac0f49191093e0b1c0a38c4e8557001402581db008634340cd81970f4a088410e82ab18aa31ac6388c6118be00ec2eb929f104e44cc8b383eb03d2464424f82c7189e00fc0a342ab9a1a001402581db00861e9410e88e911d6217415587cd015921762a78d0d000a012c29e81db008611743d2835d06de) (q (ReplayFast.packedGroup 6 0x1b5a14fc0d51199096606a8df70bc600bc0cb819d010230343a7824b22664d8406b40d59a5a066c0cb819d07b617bc024845707fa035c12582651aaa00b406a8d7f03b6303c0128e1500a601cc03b8081192e33cc3a7874d22ce467c0f392811016178472c8e6123f6326206ac02d00fe0164040874f0e9a459c34081e70b4e178440c82071cba325c13a84bd15da10aa001c0431a5a065c0ce80d50006009c017802d053d000e06a80030086096415885a907ba303c0248dee8563014c03d82b084b3035400182590e26014c158c0751b460ac46bb471384b203542d4cd7700b2368c300946d05634e04649425980060f746078043008a011c2ea871500f6035403f8d2d032e09643a7913322ce30fc1588d4b1f42201c125937a84b30f746078045008e175438a807b010209646a582b19c6e4a7c686425980aa324a06ac003008616a438980090092011402382591a1a1a6c06a8d4b0ec6175438a929f2416356c66685fd02fe39d46ed831b23ee09d43cc87cb0f9e1e8c39f82b103d20ed48b14799a53e4bdc8758e712566359238ac0090332209c415913322ce0ca41f5808100ae1c546528cd91c66306a38ac715183d1d8e0cc8d4d1972175c6ff85fb0c46209c8b3919102e6371466c8ce481ab1a6c0248047008a0f7469680d51a9a32e464685d700aa02043a7832922ce20ac0f4862305a617f42fd8e031c0e1d8c6ff40d58d36011c02283dd00fe34b40cb880f232a10f408680d5049620843a7832922ce20ac403929f241632b42fe92f70f31208604080551901203e0cc87cf22661d5441380812416015402b85fd18fa328418f92208f33356c6b18d5f0ec718d435985ed238909660218713008a00242d4800304b2020402c8057195e336c71981811af509660218713008e0114024800f0b52000c051832910561d8c3cc805904b11e66194882b0e9e44cc1ee8d2d1ace35bc4db8caf0d3618d430b92f72416362c2fe85ed1b1e1acc2e642598bae1d3c8b381e9100e0e04194882b0e9a1a040c7938d16564894602868f047209643cc47639a9a351c6a285d50d36180431147138b52000c1ee80431a5a066c0ce8c0f0e2610f422b8763101e02043a7874d22661a0441891951a9a35bc0ec8821004a01d441a480f833606740298059004a07646a2476380060f74607807f03c208ca389c00307ba303c021807f1a5a065c0ce80d704ca08ca2d4c00307ba010c03f8d2d032e0674013802f005a00ac60785a90bde115c1fe80d7081e09946a98c33195916a66a68cb90be209940fd82e70469000e021807f1a5a000c4078713004e00bc016802b0b52065c0ce80d704ca353465685ef07fa12fc215429f853e1d8a389cc0310f6028c6968197033a383c02d80810e9e44cc8b38c3f01ae092c13288070e26230a61fc43d232a0a7a601c87b18061d3c040805b1a35300e8b388cd00fe34b42a781970a8a14f42a5819d0bde115c1fe80d7085612f41258265100e35446af805b0bfe174c0409293256d233603f842690f734b431a80090092011c601887b087a02fc4669133232a37ac14f8d4d18171a6c9564c03808e012400480a30a9e151429e854b049602f4466913322ce201c6a887131a992336466874f010123360ce819900b6016402a8d7319220a4c07b487b808e011402480a3033221ec3a7808100b6016402b8cbd1ae633a40bf8cd91b9121ee696916710f632e4a438d4d0d0e175c0f4866705a617b4701487ba2ce44cc2ea83eb0e2632f46a78715825a07a2389c5d507a6063c02d85ff010246dc3a68329233e20ac2038c3f0e261c5460181d10e69203e6968197033a367c02d85ff0f2602043a783292266459c415880f1062035c70c86230d0e19a2418c43d08ae46546cd480f9a5a092c13288071a8d1e4e0cb819d101d01f6004911c8007010c0cd8197033201f40ed8831000621ec70e85fb0d221e4c94f85d5104e20ac899832907d6020424f805300ae33a40b383191b9205fc9208cbc8f2734b40cd819d1bd60f6c02480250f26014c9b6487b814634b40c78197033a016c2ff91b701021d3c3a683292266459c8cf882b080e23346058c45187e37fc43d8457100e314e12580d6987f15fc2ff85d5256e30fc1f44c45981615fc2ff80a3031e01240238dff1ab617549ac92b7187f10bc9ae48cd9a5a1a44234929f255a230c0248047290d230e14f8197033a1d8e06b82651f410a7e22b8dee8007076c696819b033a00040138003005e00b4015887b0d221e4c3b1883500e600941ed94871972099414f8e030ba6139c6f747938a9e065c2a2853d0a9606746a887931bd521ee0cb819d1bfe1e4c6ad4835832e06746468793190520c603e80431a5a065c0ce8d9f1b6617fc1098c55101f009c40742139b3e076c03980e703360674013802f004a0f6c6cd407d808634b40cb819d00fa016430082131b3e36cc41f8c870cea24848db880f805e00b46cd8d470f27115c3afc26501ad19d602c8009004e51b2109c07d00b2010c051818f0426302c33a8009004e011c0408d5b04b220c233ac2131c3a01fc6968197033a38dc34d92ad1ab6099406b85a988ae109a109c60100b234b40cb819d04fa1a44919884500661e243c585a90baa092c41a83290cea020401380d708ae23346f7407d808601fc6968d671ae6361c02d8691255a) (ReplayFast.packedGroup 6 0x92c3a780d722664d6a019c197033a1a4c019824b01ae10f40b892330f121e2c3f58329090e0204236802f191905c66a28d6f01c700b4a2c9358806700cc6a28c0d1add035605680e7008634b4001807f06de0d94002801901c603540c78c0f00ea10440b882970212471c9419475254a26cc1558c4c831f010c07380ad000a038c0298d2d000601fc631802901021d34340818f00e635cc91988331c39063e1b78365192204242a58e1d0f4a0a7499041718086039c056800501c603540298019000601fc1b78365181e01e403a8411052e04244d780810e9e08a40b88c5102f2317a0b8c36b06ca0c840cc81711ade336c64283d3088a0244435898f0502271a0b8c18f02f233940b88c7c831f37146448171888a26c2071c0530032383c607807900ea038a06ad19d087a001402980ad01ce000c696841118c600a4040874d0ea21a043f5883300a638743499233090e35cc03987a4815b010c001819b032e02b4014802b01aa26bc9838c4f083608a46348c5f031e051c1778170831f000c06a80ad005200ac62789af083631a4983822918be130c0b8c70518e90356056802d1a0a34b402180ad005e065c0ce826501ae115c68a40ad81aa02b402d83ff01ce010c0018607043e05c4040874d233e32540c7804b0f4a4a0471b418f80b602043a791331a5a065c0ce91b70e26180c12580d7087a115c9ac8dfe82e3087c0ed80a300b6066c0ce819900e637ec012810107b602043a6919f031e1b648db84030c0613440b8418f80b602043a6919f0e9e44cc0c78e37180e37bc7d0860326b2178c8db8407085e11bc9ae46d988d234c20b8c19b03321b6473a880b19f2082c0b846d98c261baa303c05b01021d34340860681ab000c30680d48cff00648e840ad9a5a000c41980ac8a97183431a869f06de0d948cd860d0d3e18d48cc8004815b016c040874d233e1a040738003015a19fc2a585a70c0631c49cc821f1929152e2a785450a7a152c8db86d922d611ac71b46d988d211c4649467f87fe30dca3a87f28c0f34c49198d08842734b40cb819d01a2033c21e824b04ca23446a340e79b46010c39f8d9f00061d8c20d8d9b005e039c30787931aad039e00187630836366c017873f1b3e084c3038c8700e6359c30580d501cd181e0178da31a5a1cfc6cf800308d646dc301925b1b65084e00187630c0e106c6cd802f1b4634b4021873f1b3e016c1b783651bf6309c040874d0d02467c42c8d670426321c940846b1b66100c34f867f09a24e7437842138e7e367c6a58db30c06084a303c0030ec6106c6cd802f0e7e367c6df86070db2039e0738db28db31cfc6cf805b1a5a1d8c6d180030836366c01787930db236fc30386350d3e46dc235867f0526321a36ccdbf0c0e066c0cc8d67101a337c36c84d1080e059c3ec82fd0f1a49323c9cdbf0c0e016c04091b70e9a11ac8cf8c8700e21efa3b1cda31a5a1cfc6cf800300fe369c212876318b64d544198db28ec70f6c69680430e7e367c02d80030bca01fc0cb819d0f26115c06b824b04ca351c0408ddf0e9e1d346df9167233e183c0f385a70bc24a9c8db84071b76337c49084d10d6636cc8c08635238a08ba39fc0030ec61cfc03c87988e7f0f740218c0f0006066c0ce80250822105439f479982f6337a3adc43d18a51cfe0ec807f045e369c7238c3a808700240028045008632cc0238d470092366c001873f1b3e1d6c1118d97267e1d8e20a8da68eb7010c39f8d9f001200140248d9b008e351c2f180451966009c0018d6700b202043a79133082a4e246d3473f801200140228043196634b4001805b02fe365c11188331ace36cc3ad883f190d1c4e3a7874d22ce467c20285a70c06079c6ad40438006010c0048005008a1c4a38ac469282d1c4e1118ca902fe344206ad25b1a59010e06a80431a5a000c41980091ae6009c6c3875b0c06308c64240d5808634b4001883301a90ac630590ec81ab07f401380090eb603546488c932666326a06ac05903fa02043a68681233e48cc4cd92d31c39010e00480050006035420a80590c22011c0228049004e00246968043056232b40408c0d0e9e1d3412591330d024d64919843d25063332158c059008e009c69680810e9e1d34899868124660ac49c483e91aa6392c21e8c0d04964a0a158c0471a5a169c2f182071ab6096613a92628087010c65c40d58006035420a82590446060415846758d4a48c2158c17f1ba10a7e096812912f109660018009000a03540228415198206141118cb681ab000c0048005008a51da021c18128f637ca001c043000636ac06a8df7005e0a7c6bf82b11c2a09643058059010219d4705874c84b3000c14f8d7f00b2010c6d580d51bee00bc03f8d2d04b202046aa874f0be209940fd9133046a0b9c1748cc525ee3972158c003053e35fc02c80431b5603546fb802f1a5a065c0ce82b1001201d412c8c97010235543a7874d04ca44cc34080d7249210f497242b187ba000c021819b033a0ac46aa85a983b2011c01242b180860a7c0018d7f1b56016406a8df7005e02043a791672266178c12c83eb03d201140968cc4853f000c0218dab03320a7c1ee8c0f008a33140bf82b11baa015c66c8cf28563000c0218dab01aa37dc14f83dd181e011c6aa85e3008a331401780810e9e44cc8b383eb25ee07a424f8e5d058e))))) (q (q (q (ReplayFast.packedGroup 6 0x366e0e580710399365e1c98137018e06ba142cfaf1dd20a147e84d9384fa40da6c7c36904d130de2b88c369b0f183c3764d7f8716439c3b893f4893b12742a84d7b8ce22f6216fc2df06e935de3a387629ae701ac0b64d6f8752434a6b5c3ab21a5359e0af93e89acb0ec48744c1f8cbe307a6b1c0c704d1357e0a581ca9ab703346a24c5f8ae2317a6abc563088e1c826aac39b06660eea64ad0e70f86048c64a4d5386fe1c7a6a7c72b1fcd35363958d429a971cbc7eb4d47814635160f5826c9a5319841364d1b83e20bc2688c66104d506ee3ba81ba9a13077c64c4cff842e445267cc721221e1d8a679c71904860dd264bc0cd192d33b631f871c99d343743904ce583360aec8744cd98ace0e2c66c81a4994b03d46524cdf8d8e14549d44cdb826e50ca66cd10f0f8531e60e6809718f1333609881370049332636982f6998b43640dd4cc1a1fe0ef2631c56f18c532fe1cf833f10ba1e8a65ec3ed08bd32e686c81c0996f51240e54cb38c6a09aa657c0a30ec5324e1b4835b06de324a656c36906b60bca652c0f3004932860e590f902d9326e15e86be95d7192c5754c998576009261dc56f07da30ec2624779a3160e943bc4c978ae606da64ac6c105f116b621a84370491153e29e854f0b5a1182649d107264a0dd2648c0472405323686e8788991301140694c8783d608ca642c2bd06e9320e7798ef90dfa3bc2613cc2705f132061ba910704861732630c39318c107e60fc826c98fb21748c64c798396073403880fa876f43641db4c7580920ff2638c01b02d907968b381e498d71a0c0f44c698da640f2632c42d258a108a631c3ed08b5318613582d985b20dd262fc13b036d316e173826c90cb15c44324c598e920eea62ac7c302461b042654c538c621aa2628d0d7189f0e7c0e04c4d872e03341374c458e920ef261fc3af06e923461ca88d09877151c22d4c37872604ec06681b698671924a0c4c2f83e608da615c23f219d309e1b4827098470e540d94c1f872607e460dc23f04d5303e33b86790b99301e0229396942718045094c0586fe5132601c55528152cae2ff92b68cdb002c33646f180f61bc2158c5e10561078e1c281e295db11eca2149c78b02514a4dbc383278126c61c993d28f1f00e499c475782364c22247c05f24910ade1ec878e847b0f643ab41d787b2123a0cac1d7056d02560ca809483ab075411e487b870e21ea3b1c38b0ec526be01d93589123185444847f380ce1fca4cdc03925ed263e30b937692430e5c9d148d18ae24eda461c4ef2305202e032880a8e270eac8be465b8be21c4a170c2e10cb516a62f985a8909b0f74607404f809e2132460c5570902164a43dc56528a121c62b283bb21fe5142435c55b0706145c2c89131289521960d981b5012e453242cc139036d20fe1c585670ed643740d293cf0f8520d62af812907160692418c20b23f9208622d845f0a8e028c26681230341083e1078679222920661c9819701821ed429d81b6901f053486347d38af2156c2c847bf867e0efa0a4c149037d1e961b1835704d51e8e2c0814f037d1e662c387250b411e4e1d6939c8a6710bc2ae85328f1b0da41ac81eb04d51e261bf93ba8ec7159c0d3475b89a63b8a3a8c57303691cfe31f86aa8e27011c13281fa88a711342298550861f17fc01785d50a2a143c3e983ea861b0c3c1a9830c8de3187c8a185890db308640e5465b822e4de2303c059244916a602693228a9700ec2f183ea88df01ac8ba4441833606742d443e789d61bba1b2c5ed24a90ac616981e884274aec103418f80e2040206ac4df16f900ce024842c8007000c0198c16808701a46174033811e30ac696819b033a021c00291e108ae010c0ed802507ba08940194043810e00140cc91dd010e00146158d2d0426478422b8043033a0dbc0cd8365052e0354460886310ca009206acd2d1856021c002821323c210f422b819d032e033c125804301aa066c0c7804b07ba10646fb8def004a1a6c43e418f833a065c067824b23c210f469682130086012c0c74033a3c234b40ce8197019e196c125843d0426035402180331aaa37dc025c5e300950aae06286628503053466a4213832e067413280ce831f37ac6f78d6f23263232019c197033a034421e80cf0496066c6ab8033004a084c2ea804b031e3e82109cdef031f1a6c43f4033a23a00ca0b8c0670561012e01d84408087351c6cd803b042500ce0ed803310e21e9402580431c1e38dc033883e81cf00ec2f181e681ab065c0ce80cf015b198406840439aee32142368d86800702b40018d1a80670dbc1b2919a80070354021800307ba303c208818f0066039c68a83dd181e06740cd802503b205c40cb802f01021d3c899946d0b4e0fa421e80d704963034682417182e235ba073c0591a1100ce1ee8043181e00cc02c8055190900ce1b283dd0086303c1b7829701ce06740cd818f004a076461380d5000634b4208861124ae00ca0b8c197033a35140b8875b1819063e06a80031a5a10441ee8043181e039c1b7819706ca0674029807900ea0a5c0c794750066099411480d7087a0aac01780810e9e1d34899868107ce0fa4140849f0b4e19d41038d92855733940bc8dc4850300bc1f485a70bbe081c6c5418f8c22498a019c18f006637bc4cd802f0ea5063e0cb819d1ab637fc0168c0d0102) (ReplayFast.packedGroup 6 0xfd497d8024a8630df4a18520583364812a29cd7f155d510ea2180d6a8a30e741cd8b1aa89b0e2438f544380360502a1ec387034d0c961ab8324a7530e1c9d44ce986fe33a2a19c0130012035aa18cdd1034d50be45086c7115550662be85791569505e2f983fca81f15f44cc540ba21e501aa04c39f0f454fd603b91f8a7d31dac3b180a3072609bc1b4883ea1ab20fc3b1836921a94f4e0098009019d453e8a78592a79f187c2e64c7588ae31d21b0c36106ae0bca9e0c595079e0efa9dbc01b001a034a9d7c11902814e660ec9398a7530e2c5715367a27a08d262fc39518bd4bee24a92fa857b0af49b3477983321de2438c38710e14e961f085c90b7e1bb427d53a3999a06ca8dac27d23694e761f085c90b7e1bb4280539b86fa069a9ccc1dd04d54e5e31f800293ab155c2aa89d4a45f17b4917866aa36b18148da5393868e1caa9c4c5590aaa2e729c3d0d91c293e4e3728f92a70326b44dd82a313a1127615d849ca6f716d4a3c449d86da0af424e5377872a342417a82f303b233329b8c57308b54d6e0ec935aa6df29a443d89fca6db02fc01252fb85764bea9b5c5b90b8e19aa636c5b118d906f62be942f03794da62ac855b0aae29029b3c6cf23bd4d862ac855713b532061c98c8094a715642ad855514a54b1e36392c6a6bb023c086535b83b608ba9acc0d7021d31d62f78c74a6ab0d841ab82f8a6a30aec17c534f865a0eea9a5c37d06f60dfc50b514fa29e06fa65cc57d285e06fa171c39f19710b6617182d8a6870da41ad82f8a67f15642ab8a9c971315642ab8b889933441c64c837484ff09fc13d8fbaa67343941df53258b7a16c43694df786fe37dc6a9475181861d424c4c78906fe44024c3c98705462622991c57d073e4c862c9914f03814c6642e81c08a5f0e94477452d8f7214b429787aea61f0e748bc8e1514dd4c262ac85570aaa2ee2983c0bb021d4bfe2be839f28614bde28b870ca5cb0dec1bf89aaa5a72b0c1c48b2498e3004c63852c78ca20e249d252c58ae2248295bc0150012051a959c39f157549261d287a28f0b0e2c3b590dd0ec61e140519248a517143c0a78e0f0f4545962fa86d48d671acc36a85b122c92fa69458be916c94a2e364928aa55715c40da52a7868a0d1c16240f7a4aa03dc2e652a580e205a2948c04f03f617c422d4d6383da358a70ec00b1c394a36005800901f103de33f801f01ed469687291a4996f162465b4c97872e325a42cc571072e031c42c4a4f824e293a945c6c716bd498e3259262a22f0dfc3904723a22e1c8a35cc61b0d714a161d18b7ea4fb0e4498d52638d921c72626c661189947ae03f818a8e470e1439144e98b7a13a25e0c00b003605125dfd1190c6a47aa584d11125292bae5758bc1161619345fd4aeb961219245754b09977e2c2292ec11d0aa1496e0f7826ca4af09a431a85f10cc5495600e801701ed03ee00d801501f52fa63658be8a49318fc136524587424eba35bc6b70da9448689089b68edf26dc1d082b50edd2dc6022813e969f1af424c82c4968f2dc45a38b4e96e30cec1988b70a4830b04191523b841648c61d69114a44b126c35f52058e2e0b0c1ba51fb8b82171c33d51f78036003406851e1803603428e8c6cd0abe04b416a51c78e4e4f428e0c3a727e5293e0968a4ea37f0e1461950ffa1fe443c9e351b7867237444db519d83b2076c1184d7b9af62cfa8cdc03d01a1466615f8324a3230eac8c1c38f0795439e2b390e6a3030e6c5bf51718c621aba8b5c3a927e5458e1d383450791452e30885cc9af735ec5fe4b47866a2d1a6f3c3af1bcd451e3c983691061382e705876c851f0cec1dd409d851e02728a0c345079944fe2f6914aa24b1dc442b87c4a23b0fb4886c63f08bd439e8739102a1ff0e0c2b0812f034943ce1cd83baa1db0e2c2b3876b21ba1d8c8868720a1d71dac0d245e78bce1b52874c3a90791439e42a8747136d436e2a0845ca1a32dfc77ec6e517e53b8e31882369cf3477473ac07500d2109a738c29d053201cc8ee4e6f802600240694e67803e00440674e658ade118c2a384cc9cc3398419f8b709cc30ccc5d34e5d871a474a5dfc651177d1026204842a9cb3091405c92d69ca30a6414d824521b5392e28d84911c8f0fb48a34e438bda199271fc1dd03b60a6271dc06923b938de2f886649c671c648df4e2d8922146c2b783ed098906ee39d81ba9c5316ec3324e2782be05640124c858e2e3212711c56f22e1387600480fa813b02749b54cdb8ae60e5466d430b8dca0c2a70cc4990aa1346e1ca81371a3538561bd83bc9c1f1ddc705c767030d381e2d986d29c071b0409190f2925b24b449780249acf1b742804c3f875e359a3bcc2b9187d1cf611c87788b5b0e249dd406d846208dc0369154840316b41ba41ff840207fc39e4dff80e2059a12bc23904ad184e30991549bf716240e74df7a1ca0ef26f7c5611bdd37ce22189ae9bdf04a428a84b49bd70eac0e64d7f825235fa6f3c58902c6073a6f1c3ab21a11de633887789bb71b94246850702ae138a6eac14b030d374687f83ba829316040a44dc58ac237126e6c6250d5137262b0837d1b8b04a40d24dbf80d201b414b4db3825243ca6d5c5bf0b8a19ea6d3c38b21cd368e11886a50799367e15c8320992b0e2c64a4cf98716159c67c4d77814635da056c0ad04d1)) (q (ReplayFast.packedGroup 6 0x35b46718dcb1bba0c1c26f840c8cfb07641b6836706420bfc11a85eb0c0a1c6438b85cd046a0f741b68367064218c433e880b1b2a39f4406c3011221202e1af83670deb0f1c394467d9ada338c6e5880d1bc9181638b8d86891f372c3818e20881b09f458c42ff8456103417f8e17082e181217fc40d0456529c34082271bae08746c08dad05fe33d48cf80670c161fcc92691cb2466123c13a82fd1916134491b8e5a8c0b08ac10e8227081a36b420983dd294e1a046eb8d810e320dc42a683730a860d9c29d81d9295e0a6472d860504fa081433e83010d72398a33ece5b1bf239146d6853b0a9217c42fa8e571cbe1314251868d0d522cd217fc71900c64d2417f92330bf2080c7068e5a881b529c8cf8681044e087438c836706da360c33e882722661034190880b0c0248ac44888370e2e150c2a48ce318fe33c40348cb11a0633bc67584fd00ce1bd4919861519f533be38c854d06e6150c29d81d907ba186c35c92c90be217d46738cf719fa47346774cb199e2150c2a486dd060248fc27f820519d609f49828cfa912322446718cb11a060c04926841719d532c620b8ceb00ce1fcc8e5923304ea134491b8cfa9123180438c883780c64d249138207246637746f282752935202e10e836d06ce089c2068321294e467c38b8cdd106e22446ba80651016101c2028d9109a21bd430a8d78881b087411394a71b0619f44139133081a17e43008cb11121103610e8227294e360c3408717081a35c4915820905fa322c6be861b09f21bd26bed19f0d0248cc10482fd040e09d4377871909a2101ca584c8ba94e1a04919919f044e36146458ddd295e35f46e54d85a94e1a0491991d5194639dca578e25233e35f68e584d1011e4bf26b8c40d043a529c8cf88371aea101c20284d11afa52946b84d7d9aea35e66c484691af135c610e8227293d20de10e82271ada529c6c1867d104e44cc41b949c99630db41b3821d044e20dc19183dd00821c6438b853b0a92076496485cd1ae217d40f98d8d133632c4237811509da4c5241bc3dd0e3215341b985430a76076430d84170d724b246be85f10bea35c46bc8d85239a3632206c837081a49caa58d49b1c3d49ce10e94b0906f0874113883724e6527403394b38dfe3892a58cd1d00ce342a939cdcb00ce35b241bc21d044e20dc93954ad8d8218fc38d4837882e52b441b54af86ce089c20b83dd04561c6438b835f0a8614ec0ec86170cf617342f886af078e167439554ad882e52b46e98de4a95b105c18087071ca549ce10e94a70d0249cc1028d0aa4e7087411394a71b061c6413a92731b2209f473b94ab8c2e1a12939c227082e374e37f86fd1ba5360e3408d691b3249cc67086ff1b821c1c6d4841709de36846c186eea94f089c11587c7294e36b46cc87031b7a17d437f8dc10e0e36a420e8d9d226e175424f83eb098200e465a54a98d1e368430b8db6a94f2094113821d045619f469554a58c2a1c5c37554a18b621baaa4dc6150d094b2638c871703b20f6c2fb85cca39b1764251844307c9383613a86848cfb1c642a683730a8614ec0ec867d07ba38342fb86b92935383638c8e0d1ada371c300929f2416377434391cc9c1b0f7438c854d0e2e0dcc2a1853b03b2383435c85cd0c2e4b2437f8e08a5934a7c37f8e769c5739a494f8dfc9c1b17c42fa84f50c021c0c6c644f589ea1e463818e6c8cfb1c6471594a1112219f413a87911c1a35c4a4e920b0c2a4b22706ce0d1bda482c34d8e109c1b1c5c3f9878b0fae472c2688e0d0dfe4af47044e0d8baa482c59586ff0d0e462472047919b96371c2ea8b2b1b9d19f6448867d1b8e1e4490548918bfe18046ba467d8e3213d4a5286150cfa1a1c9058dfd11223832a52c6ff1c1238942ea94a396563902a50c7190e2e07641ed85f70b9a1854a4d549f9ada527637f8d90a937526c38386fd1bc9526ea4d841d1ba5526e20e86ff1ca538ae7158dcb1c3e4a7c3838ded083a384a715ce2b1bba526c700841d0e0e3932a4dc5d5165638e2715d29f1c5635c49998df09c57526c9998dcf0e0e1074715549b9ada1c1c20e8d7ca93317542e98e04a92f110c2ed8ae70915525612881e6a927017c13d82128db30c6436c4c49890219246245491a92227cc32889d8a923193432589daa91f0e440d7548d8c1a186411952df8ade4b7c26642138c02084aa45c1291c163712a43c6610d551cf6070873ca90b0e243258c48a90715f42ac9320a8ef04a46d3913128ed52062c383ab039551fe01785db07d551f6061845ea8f700b4040547980b202028e5c60b2395191e22480350c8d330666090c8a8ef14143e954758ad21312955c39125552ede2a3853909892bf657e8651176d51ce2b784c4a8e3145c2ca4cb7875632daa36c14d074632e286fc5690a32437a613c39303d6309aa33c5670b1a44bc3e1540d85523852421c8431aa510fe28886c70ac61c442468579281a204440987f521ba12ac38f871b06a210fc3d9546587760f3c2ca544b8ab62612147c379051d142e2bc850b0b214fee9e386cd27f5376e2c08dda861f016c18751e980c247a2336c1970cd94ea61be93a8856300dc15852258706512a161c2c32449263e03c898ea8bf0dbc001863f06ba09baa2ec02d1f414bf603892fca6bf00ec9af47b186fe1ec2933c07124cd31262ac8c48a8ab) (q (ReplayFast.packedGroup 6 0xc0617d80d50436087c17f87190e2e076461c8c25185a0f7430f830f0b990bee17d82ff060230a406a821f187217fc10d8c250e2e0dcc3818c431896459436982ef1016127c6098687248d0dce06a821f05fe0bec61c821b184a0c3e2fa88f68603035410f82ff05f630e410d8c252592187444842fb81aa087c10d82fb1bae0ffc38b85430a920c0472f86fb1cc60c0c42484ef02f233d2180c0d5043e086c6eb871722ca0bbc0bf8cc685f7035417d92c90c3a0c0438187070dfe394c59a8e7a8603035417d92c90c3a086c25e8de485f717fc02d80d504360c046e3929905f6482a180c30101aa0dcc18783e71c9e05e467e86ff1cf613bc18143e781aa0f9c177830f02fe05e46618ca711861bfc66943e78e2e45921b9c3011c0a06140bf81791bea32ec67384c122bd0c86177865a8603035410d83010e06371a180c0d50436016c017929706010c0e38b929a860317fc905870305f71a1c41b40d581aa342a174c65b021d035618088250d020bfc06a82e918420c0c2738c430dee1c046238c3506420bf418e82fb18290c8638b83e7107630b499d8c4086030bfc06a82e918420c0c300830109ce182462143018d3630c2174c0d509ce0c0c1748681104a0c8406a8373081a17ac3c5832900b24d8c30087192932188c34383010dee31dc3028e6c86030c0c1748681104a0c8430086230d0e016406a8373081a21142f5878b06524d8c3eb91cb09a20c0433e86ef0c2a0d0c715865b18e519f638c903318f618161328e3686031c6433d83011ced103602c84e71b7a1bdc20683011b810dce181832100b2035496484e706e610346de437381aa0c0c174878b06521a04412832109ce1f5c8e584d100b24d8c2f5830306e60c0c06a834319161bbc2e986f729450dce1b98b2b0ba631dc32d8e6c86e738d432d8c6686430ba434088250f0e44cc181860101aa1c5c1908a130cfa4b242fb83db0e3215341b985430a76076430285d31c42393c35c86fd1cf5284e2738a131b3a36a49168dbc942752643008a13005e0fac905929f0bd614543438e4d1c2649b47244a139c0a1c046fa480d8baa497a190c2e90d022094181860101aa0764273832107b617dc96486050ba6103c71046058c0a188c34d94a88c0b1c642a683730a8614ec7088e3d0d7246c2190c0d509ce0ba434088250f160ca418194990c02188c1908d9d0d3637c2174c0d50e2e19f406a830305d21814406882b06520c8402c80d506060ba4302882b065220948cf92332456180410482fd0c0e09d47008c8f1426489c6738071183a37b48e584d122ea02040158cba983b1c64a554a139c021c64a4d8e08901b526402c92330c02082417e860704ea188c3438a130dee30740178607054e51e43a79133101a497a60ec7171c1220ec7004a1381fe39ca406c6cb0d8e2eb41a38b6c8c0b180402c820905fa1c5c2738dbd0dee1c046e08da90dda0f9c2068da089cf1c5c33e42e98606035438c854d0e2e0dcc2a1853b03b20f6c2fb82e90c0a1ae46e086f709cd181696480590e2e368420684e78cfa36f2206c5d30dee370430a8db709ce3692174c0590606180406a9233081a38e434d860505d20b9c7398ccf0ba600ac37ac623252651e2302c059246648ac64e85f707b6180410482fd0e3215341b985430a7607643028e770d72387c406936318e6196c7348a13104a467c8e5815319f601c437a480d8e9a467c91e91ca8c0b016491987170dee181237ac0590cb6025c7349173142604544158ccf06524a72206c30324564b2430382750c02016410480d50e2e185437a880d26c6307420685eb0dee322c651865b22ca31da651c71722ca39b2645c5f70e320ba40f58e6d18ee115c335440d860603543008059041248ac96486150dea181c13a880d183a20948cf840c983b01649b182fd1946390463d869b010200ac66982e70cb640cc5098825233e472c26881531a0601c48ba480d8c021c5c3a68329233e20ac8e580ff0d0e188c37285d30cfa39ea37ad2c90c2a185c38b8e250dee388433ec2e922c918168b28e728bd71a5c509440d8dca472a190c02f28f10c0e06a82291a550c0638b86eb0dda134417e830281ab035417f823481ab18a40ec85eb19160c0430280d50e321c5c96485cd064237b40178717081a1bac27781851c2510366ba80591c4a1d4c9304321864210341b6836706462034318880b1b2910361b883671b8236443188dab053219f473b43218e2e0d7c1b386eb0dda134417e83030c621bd46ca4303a37a472a180c3210c0a0bfc0ec8c390bd60c0c60e8c2106e20d9c1b6860f0c1a0c8c623829906023102181c7190e2e17346108c1d0e321034318830299171c6438b83dd229531fe3818e3c966b17dc38b830691ef1c0c62148918dfe311a25ec6f71ba6378425e9324906f202c6f4460585fe08d40ec85eb0c5236646b6871906e21c5c1b385cd0c0a0a646ee867d84fa23da302cdab0d4637a2206c37106ce19bc13e829911ed0c8617f862104690c1e25e86d2860719ec62040d586da0d9c19082ff0a86152411a86050cfa189c30686110a0203544058e7c81ab0d9c1b68321060e03541b88367053236846ba8e1f06030c0413e8b1a81ab0dc41b38299081a337418180d4881b0c042068cfb163609f4670440d86020352183c37106ce0a641b683211b32) (ReplayFast.packedGroup 6 0x22721e8c08f08490bee1d881cc82ab11fc44e4093807217142db82fb012615ac2b686631136229c324900f08fa2272049c0390dfe0bec0aa85b7004600442e4809309ca147c1b6835f01aa1b4c3948d39285e06cc0a2834705e5024e17d803907a217142df859d23ca19ec2c283e701261d743999036812717142df867b07ba400c3c8846d01263bb23c8c3dd128a1db63498fc68ebb0f741ed84250b8a16dc3ae8945113a250c26984df203a3d84345930b203606c493781b28ebb11ac23480931ded0f461ee83d120163fec2ce858507ce405426989608127006400f809301f1055680b85a307ba40246a186ff0b8a16fc2db802300320f7c2e483e10a3e1474369903d285e15b42a886eb0b0e40fc33d816920723db4234815485f700e42db85c90eba0bec2b4856d285e31a217dc75d0b460f7480482fb00721bfc2df85b7004600641ef85c907c215442c285870a3e1bac3698169207e40f47b684df0d8e253a3aec0390dfe0bec272873587ba0f6c31884228e6711a44a542fb8b6e0f742e483db0a86035468b8d431a3a341c69282fb1a6a11a4908893f0da61b1c69c42fb80761a8c3508d2b05f634ba37fc1970a8a16dc2e49211285e1b4c69b46fb8b32166c2a846e18a06164235cc6ff1b4d19f6a05887a88030a9c8bc4039807220ea1e8cd211a4a139480b40398072147c35c40398072259a057c38d05720d0441f409380320f6c047943a8073024ca3880af00720f6c409876b21ba1d8c4bb80a3221902be20080af10261dac86e8763089225da057c09328e100e6049947110b610042b383d107b6204440987fb0ed6437437d8da70ec61f0c4bb8927024600e405181f50d82177c31f87910f8e140c28d87c50d8624ac47e81250af2248c0578c27119d10060498400895b0f741ed946e88030f6c7f543e78b7e1724375409381260f9c40d83db080212b44a88d171ff23454272c59b0b3243da256c81b07ce147c4b344018b6e172424f86d30801121e3b687f7095910061ed86c71fe90f9e40d85030ace0f9c23d880b1026212428d8d7f127d0f9e40d856707ce204c6bf887887cf0f6c3b58763014643744bb863f08be24f20a8c38d0795024e40d856707b61c0c6bf88450cfa21e4409876b21ba1d8c4bb80a30c7e117c3e4881b0a061c0c6bf88450cfa159c43c8811102643744bb87c30bbe0f6c3b58763014618fc22f81f50f9620bc493851b106e24ac3618da7024a216c3f5875d0f8e00e440a87430ece1fec1e88687090e02bc1f38092815f029432187330e6a054420086e109c9024e1ed876b0ec6028c86e89770c7e117c91288fd0fc2206c281856703221c441ee88cf015e024404993e908f21ecc19684d909b64bdc0c58621119921e62818591109215ec28d893e908b206c28f8845124d19f64a8892f0ade19f2424c8370b2120ee6bf895a90370f6c1ee84230c62206c1ed83dd08461094116808f045621e40cf85c50b6e008c00885c9003e1ae40a086d305ee211433180d11076249c87f88fc908b15ac33e483b8e060f6c41d84471fe120ee1ed8eca90370f6c41d881b10261dac86e879110161d8c3e18977014618fc22f86c7124d20ee2bb857d106e513c1ee93a502c622fa41bc57b0af2250a40dc567101b145c2c8480b87161dac86e8d570ec51f263e48923090225123e4c47b08fe24ca3c8c76b21ba31546d34703888a110c67c46ffa21e25da37dc76b21ba369c25487c28d730f6c1f085690d72131c37ac6c10246336235cc3db07c251d233ec3df07b6511422e863f0ca7028c67c4033807a00ca319c6350c720a72104d2f50411187602d802d175d18262eb86228c0b0e449da45f58712192c2ac87208bd70e4443241f58bb607d2253c4a71eba135c80344a789aa134c7b544a3894e3c7c2518f2c894f129c2528ff489eb1774a4a44eb8ad21672273c5d7165512f61c5910112ed123e2c58726881b01c48ee430386060fa21ffc6010d361bd21f3c68b0c650dce13e860686071f24a3c4301888a248a17fc06108d6490a17dd313223e17fc34a920a83eb00d440d40d585f603540fa8e1081ab076406a83730bea07d410d821f1c5e31fc6e741f585f6035410d821f03b207d42fa83731b96385c17f8ded25921874a5942ff83b203540fa85f506e6087c17f83e3084d07d618080d50436087c17f81d9060607d41f3861f06e64b242e783ff081a1a54311882722660c3c6e3817919cd10366fc8cf5005e110c02b945a87ff01ec30f938508590f9e17d8d1c861f00bc98941f585f6035410d81d9061e07d42fb83e683eb0c3c181830101aa086c1ff85f103ea07cc6ec8dfd1b6239b427a8827226620344cd8179093e332c8308cf687ff0c3c17d80d5043607641f3c48f06e71c6438b83dd279d0c3e17d80d5043e1c6438b81d91c2e395c1ee861f06e50c0e18082fb01aa086c10f82ff0e321c5c0ec85f925920c0c1878e171cae0f741b9c5f10b990c3e06a821f04360bec18085f925920bfc0ec83030e321c5c18785f106e50c3e3c88dd886070c0c34c86951b590c0e2fc87190e2e0c3c1818c2f06e717341ee8426861f371c6fc87031c090c0e2a6853b0c7e116c2fc85a70b5600bc22183e90f9620bc329830f0bfa0dcc7108de11cf60c0c38384eb1c9d0dce3648b5a861f375c70b807b030a05e4722938519e9)))) (q (q (ReplayFast.packedGroup 6 0x2b42458c6510c962d5a455cb5915a619345b448a78bca229a437c0d510de352462e82551b61229e3528664911b0164a3d48898af621aa441c0d51a910c1e38b85f3060d21fe9ba9169271921ce4698e3490df0354439886f1ab121ce128824f18dd21be1298c5690c32f5459d867117ed206e08c90f906ae06ca3e5c339129d1f26008826f04d6025c8ac4765871602aca0a474186d20d6c1784735849e239a370c011016a4db2323c0110176469a2e4cf591d2a05cc78e44418022110400245c5801a487a2dfc4df1ff916de1be8d5488e340442388ffa89cb15644a8401180222222256c0f107624522231c37b28d50f761bf921487b7162417d4011811e004213fc1791fb9055629d85430b41004600884ad0e5212b461c903907ba0f6c13f906520ba416c0aa8eb484ff0f7480b90090d2611a44a24155805e1c52049cf6d1d5205ec81140398a2e408a00cc0db04fd0046008888900320e3c2e285b7007203048948663266e118a01cc8b102aa22fc01c84e50126259c0aa88b70b26204c3b5881121ae46349128911273e242a272c8890022024c4b385530ab2156c49088aa88c7004444480190b8a16dc06091290506235ca47866318b50f9e26f8fc68073222400c809312ce1f24894803882ab0064049896708c6139401cc15500720f9c23f896a89cb1394231c889003217142db912908c513961d58011071e0f1c04989671162156c1a3886f1255118e3318011111203046a288d68893145c41b43e18752445213fc27f05090f7e06082688047053427240199112024c4b38011187216fc1ee85c907b6309c060912711ee235c9cf85350dda145c00c93a512c242cc8469067216e42ec76e85df0c8e40cc35284228033024c4b38011184e235c9cf80c1224e14d428b948f02464b14231838f18720f7401180190a424e74087814b02ce01fc21083ab0d520f1c31f832d125e06243b290dd12b64f144ba43d18ed6204ca384301870e37120d1c6c72899007e393927c80232384224809312ce0f7c1ed801108ba117c8c788610aa615cc31f8c35103614442c888130ed643743e581a3115500461f083d112de1cd4049896708920f7c1ed8011003e033c9b8863f0602249c2bb85030e810f8605183d10892024c4b383dd07b644a425688a7128a156c2bd943d0ed6204c43983e10dc210921f0c10307c121ce04989670a2e163a238c4711ddd0f8661c8c7318f50f4622486870126259c1f083d111b621ca1e8c3e108921a1c430899b01460f741ed83d10a06024c4b3868702aa156c1c381a70ed6204c61a859087c31124343830110fe249c1f0899a90ff112434385c50b6e0f7c1ed85350cca116a1f0c4490d0e218421e8c390b6e0f7400c801107b6007c7f58ffb202221fc7d081fb011e0d1c8698e5d07c2043243fc9af00761f1c3e7919f0eaa4a04777810328c23a6a437c51712cd21861ed8c1d08bd1f2e3908977071222323a0c86111060e242ac87410e41112622487cb01261c9a3e5c5c50b6e112433387cb1829112631884488f97024c49e8966889330e42e285b728510f861d5810086030f8406a8fa10b8a16dc29d83db07be0c0422d84490cc90f862e285b70a760f6c1ef830108b619944a583e108930f6c1ef853b08b610f4343835f06ce0f2c35283dd07b634ac68b8d1d0bfe30a2180cc3907ba024c4b385c50b6e00441ed801f0cd61f2c06984491c3639a46fe8e3518de11a418044498022007c06980d507b621fc4378fa11be21124633486f88f621ba3e5c09312ce12b43e543e181aa150c29d8c3907ba0f7c1f08d5d08d23542469c0d51f4209446d2487f928e248c32888d28f9717142db866b0a7621fc3e58e3498f730e41ee8ffb1dda11b48014c7388d611a477b4c69818a117262ac55f091a04b49fd4c4b8ffe5002623c0d504d1310e19f9430988303c46f343b7876e502261ccc411b5524f661c893c988312b44444c3988f6252a61ac57b129522461c68890906f20dc912492b929622c4485857b125530b6128804a9853175401d934c984f309c45842fb81e20bea613c03912e930961cf940c983b17142db8664982b1f2c8534c1383f608ca4b0c9110dca25825d7c38704a6069a59ac0d506e20d7c1354a139ff6402c26a8f5e933717142db83db1cce199422f495586fe30ca4a8c37f0e71253ea0490d928d5250e0a78f6c90ff0f7c1ed845b0f9121ce43f847f10e524fe1e783ba926f11ec2c94933a77e204a497c5590aae24da45bc57b0afa22da495c58f22624892493c1970ae643da47ec56f099923de2db85c90daa2344369446387be0f6c330846285ab0cec364837f0f8a0b5442b835318b1235e0118011072e235a46dc3df07b615cc061845c91af03049628145035d233e23e9402919b030c62f48c389463c92450d0e528d522761a383cc913715cc06181b691230d0499542f5871a0bd243cc5732841216e363884986fe43f23c6c78d13610bd615c834105e921161bf8d54907711ec9e54837a262165240dc955007222820aac155114d118e2b980cd08c514ce3b885328127024c4ba47fb8b0a13ea3e5c9750f9624cc32888d68f97192432588ce8f23129c7b0475d8b0a13f2399c3ab26f91bfe1d491ae8893095422488ce89cb15f41d1914e834704a41ef83db1b8a068c1c380a32272236a1f3c9470072) (ReplayFast.packedGroup 6 0xea46844c359dce3bdc13e8ee898530df46604b57873a23ca4d4c3ad0655258e138896292a716e400780210b9607640a08cc8927307740ef8d311a6a0dd2481c39312051e5e11c86710f2e200a45bc46b116d24c61549339100524161a189a89207077c0ec82f385e61bd417848bb8b0e072a138c8ad12e20cfc2b381dd03b2240c46e88bb0ed643743b189770f8a028c31f8271120d22ee1be87bb28d60eec45d839d11e64eb4442490386fa221448187bb28d60eec45d839d275a23ca481c76b21ba369c3b1887b2772048c0518939194e255a138c39304e122861bf833b11421f1247fd12f0a1523ee28e85a291c713ac2b493b091b333747688cd319d63b1a1a9ccfb06a6474246ac2b523a1231e2ac8d52918b143c372870a91670df45ab48a98afa145c452c5590b2122662878c34911f1454a45488b83b607741d8889290cf489444746db9132489447d42818a2625d212ac425045a108a0ddc1bb050222120ddc255075622ec12a83a911e6237411c890707020e9c48682b503260eac1cc80170042059c0a686db10ce036c66b81ba90cf0ea447983a7121a053401080170756059c0ed8f5504f63b7a36dc3a7121a053401080170756059c7ab425592e2095486985b90b961b5446e835f07961b6c393868710ce21ce364890690cf171c0ed81d91ac236346de824f04a231dc736936b114e10f422b8e5f1c0a180461446db84aa0d7c1e588dd21a616e42e582550daa153429d85c70e4a199436d893110ce25a422d887307da1a644718dbc8db716e42e586d50a8614ec73686db11c5219e2dc85cb0daa076432589031ac209446de4281868e023c9ad42558b72172c43388c504aa0a04459838d07220f1436a88ff115208b431f86af1ea2339c093888b114922a647f863f11c622a432589030d5e107c21084ca91670a0443381dd03be0dd40ec8d0504a23432140c1dd002e00840ef88d5273e0e344638375033222cc0b3828091ab095446288670b72076c00781dd002e172c0ef88d506ea001468a86d502060a5ca2b88d91b76362c13d8c9e91ab18fc1e288d5045a1aba47fc00f004204fa46ac3c511aa16e42e586d511b241e434b822d2185095646e8255078d22a60ec890511fe22a2498c93112d2193449a49318ca2192c4984255918a219c1c6839112e2192c2e5919d0bce333400781d9003a240c12a808f019d23fe0938ce284ab23fc12a8253208d23fe76c82511db5231643388c512a60e441c685b9001e00842e581d923ae1b5447f88d91fae09447d648ff83b241e482788ff1ea1338e78d82511e2d254e46283ca91ff094467148c590ce07740ef88c506ea07640cb85b9001e00842e58d051a1a094486991d711b21b546718f2c91c7254c36488fe90cf000c4339106918b0f149ad489381e20a5a433c89307220e3443385c703b6003c0ee85cb03b200748ce83cd118a179c45380cf02063f3c7f08fa71f7240c414b8ef5059e09ec471486787220e340078021078a475c68b808f10cd345e2dc85cb0daa076490b489387220e341da85b903b6003c01085cb03b208bc11983c523ae1b544498d1d24b2345c433489383b2224a68ec3b519f2241468bc5c70b72076c0ec8ea5024e3c6c78c8f2900b2199434f8687236a3caa462c5c7079a229c2e581d91da23f847d38cdd0bce231416790309a2b003c00b801d032e033c0024d0983ba077c1c79399272e0dd2481c9030d9225a2683c8810d92219a056c38f001e07740ec801d015a4e6267ac2cd19e9340e2e385b9219a0e5c3319398911722a4325888a99fb0e7c45d4cfba78e43941474cf5859e336261ac581029e30d2678c1930b0610bc3f64cef870646da675c2511d91339e482864b12050f3e1e783be91b3231436488d899c72314093888a99c315f42c18bd89127485c44942e385c60efa66eccd31f4e093c7e74cd384aa094c7ce4ccf920a0ce448d4ccd8c6246724a9c9050d96254a47fc6c711fd332e23e93cc998f184495049a9841645ea4d0d491134226a432489aa99870a74488829693db27b423d89e099770a7471f8926996f004c00480d0996321740df4ca78ad20fb489a851f0a8e131a652c7110abe1e9a651c58712cd32761d8917c85ab048c16a4c99829e143465c4c93876203c40e34c8f876230e2645d0d92315320619f946a98ff0e442b68e8b18de06ca63dc1cd1b362192639c57912e91f4e28687d2879f0f3c2c84c6fa9022b4c3894c6786fe4f8c1de4c5d8a2a0cfca454c5b86f2315e2b391b69873161c8be8011039530d61cf8c279c1e06fa60ec33f06fe253a60ac76b21ba369c878871e981f435c8c54b6986fa0cfc5abcdd11b89097612e826306e90c0e017830295a7025c022801095a30734565c3570369266e31a866a92eb15542c840c987e2032422e496f86fe4eec4b5d0e51089259e2b585a0813718dc04d843a8023004487045eb802217aa4b0c011196d256e008945492a300449d1494b80224dda4a3c011190125160088d08927b004464c492f80223332495c0111c4d249e0088ca492470044649486580222192488c0111ca9242e00893f891ef004460748e78022512232bc0110cad2386008914c91b700449f648d78022499a469c01123b122fe00891c48b9b00442e640258022009245bd1db05fd22c62af93fa915722ac4588acb0c92)) (q (ReplayFast.packedGroup 6 0xdcc0268115004a113481084bf12364dca226c07f25510866226840f2042187c0ed8373009a06140bd8fe51ed60454a098319004a08648aa8927288d1136207902106e6113426185d2889b103c81085d30e0e3f947ea901506e6013469e85f30b5210f42d590331222115c8b7844d0d6a3b544c78f6b00ae4e449368fab0cc249922d5c5d10d2a086c7d5802d04a216ac27a4655897e20f22d5c77f22ce20bc41386550b56188a48dc66d01b120f63809020883324b47df43739faa0dcc20e893f06e610647d58227123640aa2e9c70120750dce49f8f2f1d4e00ac49185d3200e3a9c7df8059205640541ff85d1010240cc3a6868106e6181c81b82750c2e2b2a2e9cea712463efc49f902b1e5e00ac80a933307fe40dc2e985d1207640cc41e903e924710647d58f2f0436201e0bf8fe48ef740fc41e903a8e0f1c1c207902088331dec77c893f20563cbc01b82590bae3efc20c8ea712a240cc2f78969104e459c9ba88071daa092c22b899b202a248c81b4969a05625a480384e7202925a612c8fbf205625a430f8293159718d434249519d4e09647df902b006e078434b84f522ce209c30481730bf63dac81b948927291066815895122ce209c2eb9015165610624a8d375100e13d476a824b2066115c911477b927e40ac4a88fab0bae1dec7538413200e405417f923516551dee4a88fab127e40ac797803700aa4d949c8877b0e9e0ca476a903322ce20ac2f78457100e092c4cd8969a06e17ec34886088ef725447d58f2f006e1dec27a4951927e40ac797896900563a9c10e895092d325a4753821d12d23a9c49f902b12a33efc915878b0fae104c4a8900692d324fc8158f2f02fe3f9410d93831f7d246e48d902092a30bfc80a493f927e106c810493f9e5e107c0c08ea6925b09647ea44198826401a12cc92d1d4e0964803841908263fda20cd015127e3be44968ea704b2401c20c88eb20563b54300869b258524fe4968ea704b2401c80a8465083240aa496c93f205625447fb85e300b240544968303181a40dc21e844304964a0c819493f92a23fdc2f1893e92a300b44a8902b0bae24d24a8c2590822401a3bdc78106524d9212cc2590ef63a9a12cd015005a25443058067266640dc446860d0e9e1d348b3868109ea081c12c903292a340ac2eb877b1d4e24fe016893587fe40523bdc77b20291f1e340933124563be23bdc60b23263be43bd902b0bae2cac3e6882526623b523bdd1931df224fc76a803d2662040c3bd87c726be24d249fc8eb126b107c7fb47cd8d361f32496c88d238622d2491c6910bf6076c38a882d200e015c7b58ad31e5e060495884ed2041246e3838fe492071c443248cf091e707240e38535159523b625f8c7491cb0034004816c91bb0e2415493390e4122e60cd88db28bd225691291310fa5220611f879290fb0eb411f829722921c5c38c8b35117e197c888486d86fa1ce212ec0d504b903262b980c88f970de43e547658aca1d92433c1991ac91cf6152873c90c701649b14451871e43a21a7c363069d026e228809a904303546ac41ff83a607fa3cecd9b19411b6e2b78820893b0e544a8436b86d61272293c38124c50c2e19b830a85b3035416c434f86e2248a166c2c10d7d0b2e11f8c4c85930e74291852708ee1e743f2834f188909ee49f859084f3303c4084277818a34a2056c8dd015a09dc1c7939903ba07641348279018203342e385b90cc623cc0ed88b90756495413d86a10032334a13dcfc104f63bea13cc38f273218fc0ee81d904d2028c4b88cf9115909de05688dd03ba076413c939904da433c1bb83970146241c13b8895123509de48380a3115a09c4164839d059a031466b8ccf0322028c0ed81d90e221d8c3b4877110ae1f0c16582cf0f5e09dc7cd42cd915a22042b3833b28610b264568ce311e109e605688dd0c7e247413c835707320b240ee81d904d2028c31f8661059a339c43642cd83ba07641ef86db115a0cfc66442798c7e07740ec82c90cc209e41ef86db115a09c42b282cd11e223b467c89770146215413487470726219c48342cd83ba07641ef88ad06fa0e7445c8393236e241a13cc63f0592198416688b911020e5c13c42cd99d22392164c2c910c60a9c43e42c983b207741ef82ab115a0ddc1c9890705920e741538c5712d10b260ec81dd07be09c445688f111da25dc42a874710cd09e61ce88ad06fa064431f81db03b21c444bb84bd1096215419687471206369c48382c9059a1ebc13b827920861a8482046db83b207741ef8271115a003c00b8021003a24d44968cf912ee028c42a874721f61b6a674cb5719cf22041bf85630c621c848ce885712730cb462c48b98c7e000c88381db1a16350c13e86a1127102b645c80ad1239225644a8ce38ace44943b140ad91ba076c1f08c77166a338c8fd8c77166a076c1f080ad0d421812671c38f19c60aaa45cc8b911b9338e3508d42917322e44424cdd99d21eea45cc1dd03b20f7c45681d903ba0f7c1be833f117251ac3dc87bb0f82435c3b587850fbe258c2ad857d218e43240bb859091730df40ec888b11721e143dd8cfd0775335e007801700420074a188cc90ab624b21efc39707bd0aae2e385b903ba076413482ab273130d600c8c3499a73bdc13e8ee6999b178c1814cc98aca50c2660c67120ed327e68481ba98ef) (q (ReplayFast.packedGroup 6 0x3c45c45b9801e2b4a2d5c00f191d16a60078c388b4f003c637454b801e31ea276c00f18fd12fe00787c88943003c323449d801e1b82008c00f0021119600785ea88b3003c4b0444d801e256a20cc00f09390f0e007892e86e7003c4954305801e249a155c00f10c90a16007890a84e3003c47b424f801e239a0eec00f0cad076e00788e083b3003c46d41bb801e235a07bc00f0b9900960078024815b152c2f1933c80c7018c92840218a6a072a00ec6311811005e3188232801f003c00e802111a225c400b8343123a24344b789568043003c2dc85cb0daa25c4439801d0b8e16e40ec8fd3207a3ea4056824f04a2092c1c48ed320621c7433588a710ae0084061919d0e924d3c434401d8b7206ec2e58d0301ee0d1c36a81dd03b20f7c12580ad003a341c83c401d8b72172c36a81dd03b206ec1ef83c3003a341c6de40f783760e3c9cc81db03b2368a007c5c70b8216e40ed85cb03b2003c0dd8373071e092c05193990c7e02b46878fd7193e31dc1d583c304621a9415591e701ee22b41428cf911e1003e456891d001e09c439581d91fae3eb4056824f04a233e44b1855b188509c6138891c83bf1b9401e400f801e06ec010c91d19fa2d5c4458884801f077c48e824b073217042dc81db001e00842e58c9f21a60e3c1e3834523ae1b5405686ed196a36f44418d691b820b4c18288f883bf0e6412580ad12e2343c456824b0b8216e42e581df03b202b43c28f9d1a1a1eec4a383bf19ea241a1b9c1dd03b249fc0dd43218a2e1ce2187c0e11df50bfe1ca875085df322c8bc42dd8c960b72164c47f0ce20384164932285bb11fc2ac8838803b065c1cb9106802f16e400780170b960074369894b12a509662ac8c66843307bc60d421382fa05e474e42078a3a486a0a3c1f71289010611a8041046100f67ea82131f7e00f475381471fee00bc10c882b06524d9477c8073040e109c216861f05b90866103902b05fe0bbc81982192042084c7df82072056051c7fb929f206e186401e8ea7005e175431185ff200e01ec80a825901021d3c89991a91daa0c3c08682072056051c7fb9015007a3a9c017825901021d3c8999195228614744f686a1207d0c3e03d861905264e5404b914328820402177c2192042084c7df82072056051c7fb929f206e186401e8ea7005e175434b86230bfe401c03d9015061e1f3c3aa82dd8102096602b914309da3daa10cc207028e00f47354213840e40ac01e8ea7028e3fdc01785d5126907d616e86b6807b40540fa90331faa00f47df82591f5601040ec8207205618040a38ff70d361aec10c84651daa401c77c8103012e196c132806f2446480c22c849c83eb081c815803d1f7e18047ea81471fee175434b86232926209c77c913300d207d476a8103012e4054989800124d2084a01ecfd5028e3fdc80a803d2066110c61682ee807b081c815803d0bfe401c20b90210bf640dc103902b0e021dea01ecfd5040e40ac01e82ff8d36405201ec373028e3fdc103902b0baa188c9a68825087a467c80a84430d7640cc76a803d082e401c17f8ef92586488c1328faa807b051c7fb820720560dcc2ea8623202a1aec76a934d104e44cc8b3843d20421c043c7903b1e5e0c847d580e7049600f48dd808f276d0dce0a38ff700760bbe10e8faa844b0afca0e4219840e40ac30081471fee1754595869b104a1aec3e38ed4840f081c753821905de3efa103c2191f7e1ad410382291fc9081e10c8fbf028e3fdc0178d3b1a7e08947d582070f0e1e2c89987d7030a40840bf81791e5e3dac08a84150f06401c81d91cb239e177c2bf83e924be10bc2ae84a11895081e10c8fbf00b2051c7fb802f28b208947d582191f7e01640a38ff7005e10648038415204248b480a903b0642169c2ed820706e640ca190c1471fee0fa43c78443088a3cbc81983211da9106610c8fbf00b2051c7fb802f0fa208647df87f304ea133c8e591cf083240cc1399037116a3f5220cc57f028e3fdc0178d3b1a7e176ca3f83e9091a157421787ef22560614271437384ea08647df82731b263f52112c4190433051c7fb82251d4e00bc1118fe51faa087c7d583730e9e44cc8b3854b09ea039c9ab849f2066092c10c903a86e70dcc79781471fee0894753802f04463f947ea821f1f56076c9b281791df23dac569901511d63b521b9c2251d4e088c40342198cea40fa0a3c2192056051c20f8ea685df08ac35a421985de3eac0a38ea7202a10748108219200e17fc1b9844d104a467c99682ff1ed63be44968fbf03b62b4c7ea87cd1da911361778fab202a086480384e71fa90bbe1b9844d2076130c2d4926505de43340a1444d828e3a9c20e883c8433051c2098ea6828f051c815841b204208647d58229030a3f9210cc419028e40ac20d9021030a088c7f24147828e3efc80a82191f56113410d80770b563f9210cc1471f7e08648038c0b1fa9051e25f83ed0caa1d34340860704ea174c03f8373009a24b47d582e7009e3f5486693e12456051c95b92b91df112fe1b985a920761c0481084bf26e61ad232ac6550d6b24b47d546558ba60dcc2fb82e710c63b5432a83ed180d19561b985a926e6195481d45d38ba61ad210cc07b04311ad6310807f0469174e7f285d3089a01dc2d545d38c4201fc11b444d8432076c10d8fe5089a16ae0bc8f6a889b) (ReplayFast.packedGroup 6 0x4684428885310aa1fdc3ee87df0b1a14ac294844b0f36300a205c40b084925364ee894988f627924a2c0b7014214e42e548d5865e23524a0c0150012051249fc1731e7924ee12281da926b144c5f249338a2e2fca497c2710d5524b610b89a892570fb428f842490e721cc14b49298a2e222a493c0c700490f5e24a83d6924b0ccca1849238752247e393913a923b16d496a491b996e477248cc3f108bd208e401920f1045245e2ac8593225e501a489c76b21a9243e1c48876921b0cdc7c1490b8f0a1eea484c39b16f9241e38b917e91af0e7c55a45ab873e235a1e9c56d0b5507fe1e981fe800f0f4c00345af87a616ba3f8c3d30fe11cde1e9873692070d148b18359106124061d4838f047e49ac967445188a2088c1f040cb876206643308393047e307c9a38c85166a032c1388ce5197512c61f184b08847108c30d8c6491470e5445148ff8ace26da47cc661197923de1ce8b3a91eb33943da816c91e70e7467748f19dfa00f216ec38905b9239e31f83ed1cc923861c28c4891bf15ec5ea48dd8ab6296246dc33318f9235e1cd8a8a8ddb1bb438f48cba4a6489245ec51728d922e64318b62916b145c47748b18ab224cc45448af8a2e15643c348ad8a2a1b1c9d393b8914715b474581b3008a0ebc056809722f9227e1428654912f0e9c1a2828285e70e4c0f582b905e5222e2909022910f0cfc40d48858ad61e62335c33f0cd521ce08d887291070cfc13d4877a77644bc1404875854e0e748c3487380ee05b2434c47f29090b2615382c882271dac86e811290cb462c3fed0d70e091d661d2847f01c2520a382c7b91022212c1dd88a50e0a231a380c33504f518161cf82a3270e462a089c3d30716159c6d381a71866044c018875887b31c9430243d78266391a1e9c7010a2e1c041e9855b07b20f5c4b9871103221ff4994462b8c561aba431c3411cb920f63eb81cc9077125c64d4839824e0cf487a44ab873e26221e9c4ab07a625923c1c3ab0b121e0c39941cf8b12093c0e7482f99ba0a3a415c3791aa90f4e28b83d29037192c46e4807809247ba3f1c589092215c40cb81c9039a2b44127836725451e1e499859087a71e1c45783d312e51e0e2dc81ca87a70f4c4af46b78af620ea1eac39b04f50f4e38083d5117a15644439441121e162417d88f507420f4c48f86b7066a256496288d111be242415186c910910f4e89483d312750f562ac871107b20f5c0c9857d26510f4e255896507a60f642c483ab0e66152c0e58d9b1292036c4ac815b094211ec1ea948f0f061f8a400d407054646923fec57b129111d624c815b02624baa1eac3d507ae15ec23a47ef91e61f5e07680e900491f461d88305038d1f3e3e683af0ae2071c0e681590a8212842ef87b08f9b03b4a1c47878e0215e44b983d907ae1c442ac878726511f262ac88ff0f891f1e237810c8f63076c93d46d381da1b4a2a5c3910756152a3c3c3d307aa349c68c840f1a251e0e3fa94048e0312ac4b246d381d2076c43c45ab872e432c05b81b3018e16aa329c8010f8112ce19988b2895712cc2c39211095625cc4ac85150d6d121e2b08129090e3722323c6ef03bd18661f686190d8230ec5db863f0ca6463a255c6d30a2a25cc36386470ac20f4c1ec84ab0fee21449dc46478c8e247a376c6c10e4218fc61d46d38966161c9088958896712cc45e46478966191c45e46b58b0e15b42d0464789da22ba270c59701ed12ce37689730da613840c983d90d6a191c39287830ada449c051896d129212cc4ac87011276158c23e89028f071e1c45746478f0e247c32387b10abe1e0c44f47b18e22064c1ec83d70f661ee43c5478386fe15a41038cbf1145191e48f837f0e2213840c983d907ae15b43c18ca50c8e158c3d887c7029e1f2410389288f934fc43d383ed0a8221dc06191348f6315b443a89250ea2081c1ca894d0f9624023c1c39f09c21dd43dd81bf0f1e05f40bc83d307aa1e0a3d3c56d040d1e2e19f878e8d6b1e1c38884e103260f641eb81230f621ad43c5877521ba329432385630f4e0dfc3e3c39f067e32c23d3c897122e1e9c48983ed1c8e0334265854711961b04631838919d91ad609187870d691ec627083d307aa05dc0b987839ffa1e0c7f647a7922e329c489478f86fe51aa3c3c71103260f641eb856707161ecc3d387690f72212c3ba8da71b8a26dc38f918d02461b043c3878b029e05d4a35891721be24623c5c1bf073e247a3c3c12312120bd4487478388263a723bfc56d0b391dee19f89888e0f1b1c6fb44b38e220f4c1ec83d70abe1b1c2594701a19a4fc42a088d107da318c89f88e28ddb13842d146e18c921ec2369c58312911aee32489768d6f0f4c1ec86c70abe46b43c446b5a76622ba270c51d0a3e13844af858112b2064c1ec83d7194a25ca270c51d09c2160c2c0894089c31ff4281895f07b20f540a784e0896b0e348e444b18962149425a467584b60b62335c5172781195e15c83431a3630fc0124655847e0d6415f826b2032011c012435386760d4a323c3d707b21e9a0d0cdd1034118662b78cd90f86048c42a8d7725c117fe28993c71162215429487df050117ae1cb80c12031177e250930d014102b62c38373039500ee01d80ac8ba7065c40d85508b9b135c2698f7c8b970e5c0da45c7a006134c80e45c19efa3e0c2698f80801f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e5c5c58b2709a21f8c28b842f0af62e242c7881110261f843b590dd100206449d4887b1b8a069c0d28ae3119202a405381250e221c84994871f0c82193c361823d0fe2001c33980df1889200651e880514211f8e2bd8b89126e204c3b590dd12b628fc5d689770ec618fc6a3469d82522d322a4c64d0a91196612781ca8aeb0dfc40042cb8ae216243f180bb15a104de2c48475026e02ec05887d7049e072209bc58908ea04dc3f7824f0fae0b2a09bc395026e06ba2a4c2a50d39123e588864916250b66036894d13a24e0433542cb839a0d8c4a88ad080db014403682cb27a1085611f8214859701440368d6f00da123c16c82cb0bfd0b66028806d05b251044318c4c85b301440368d6f00a201b4967805100da123c16c8c4d01e622fc4d4865908761a841f08589071e244c11f83a90a92162c295820f04360034142857522d922fe35f852a85b3244c1d4823f071e47cc37f86770d42448c13588bf05b2397245fc8bf0bfd244e0018c0d28bd227e4dd899901c2279230ec89f0d0903ee4fb8785130901b6028806d01f64e7c28b89f70ab2187207dc06d01f60142469d0dd122503ee1d580fb0b1206641c787331b360f1c63c8e1d11a63022036c06d189b2664625c9f71162271230ec99928da272a036c05100da16242a585ff93ee2714873898480db01b4028889d0bfd01b6028861d071e17fc1a381eb21a64e7c1b1836104d64c94352806c92274f54489461d80a20e3c2478c4b00a20e3c247916304960f34626913d0442086c1118ea91f5a40b480485d70c39315e1c791c0989b03fc61a89ba924f1b9c920420d841e08fc10d820d22da306c49392050509312e98d80fc927f24fc7c24c458af64f3261fc8d304d118b631680f6987717b417c489f848632ca220c34b0381085610a889f08820dd261cc23f071e47cc37f86a1043609aa2bac7170f0601242a883750aea4de428d84ca985b2f7c5bb851718231564a3648bf847e083410c8927240a22fa4d4c23f071e26a2607c07122a5303631f8c10913f0b0410b889e98171b2c55642d798162a14556833d025a1b2c16b4c0b8f8a46843638a8298130b641344c07953e51b45ba46918d22404225dc143097513f68fa84fc9807105420b9366976f09bc2f8866292e71094215804912e52d5e119948d22a92d469108cb716a126a689189a904d503ee00d800d01f6073a5a8d1e102cd2d3e0398069046905be0b78e811d2a060c74e48c38b624c7a254c8c3203e12a47f64b45a0be2b4c84e869121492b4e3468697213d2b2e0cd916095174e8413649e183d632b487d496598ea10b22f8c26f0be209a224cc4910931238654f8abf15822a1c553857b11c115262a48b4f06e925862ac85571659251612089448e031d9c6ea405180a22742368c0e112c918961409131106909e613c83c080a32a2c4f080511a8635043da89610a3600e20f2c6250d5906f634382c7049607ac31882ad1f5a40b43d085d703c9014654581bd0a0601444f087010da20cfc1a18fe68da3503ca2586d08e03145c028944128a21c02368c6d10b210c3e4cc89e5061e26ea4c9c993202d1c06a25898513ca272c1be857b0e011b4640e8749130a16dc4e543f98da20fe2545c58b0e5527b61cd8a8e93cf0e7459949e193c2271444489e493c301444c249db8246392a37ace2d0dea392a4eac81321ba256a4e9c5590ab628f24dfc55b14c926a602391e2933751044cbc34902ca3f9a344d0a30d12429a4bfc19b1c310a7e14f897f024e26fa4c9c99308fe11ec4ec499393c212044e9498d885610944b9c5e907f925c61cf828e92db278c23d89da92d30e5c0d949658afa4c82421c16506923f7231dc63b013e10ea0b2c33f066e210a0aec16502ba00924b1ca790f1229f2446c1eb219d210e19e8b448fb348345a886c716991d56469826e836f0e5c0cb837519e608fc34240c7924e172a028c0510a3606f2028c051219a4d844b08de70a2e503c2c8881321ba27444fb878913d101460638075072e0aac28b858b0e56408c2ff80c7219a4d8406d85170eaa01d423a892700a20ebc4b04051818e105c20781b703ee04dc02841b7a19a4d8406d85170eaa11d40638075072e234c3ec81b70a761de44b047d9a19a4d8406d85170eaa11d4063807511a60e5c0cb82df04d11d56a078591102643743aa92ff13a11d564c9898d0f12265a063c0c7037b162c3958038818f162c395851b018e1b5c4b240c781b6140c866851b13aa258c06380b70b161cac1cb84d10eaa06cc42185370a6a359a063c14b018e06f23aac5b9078640247b6806900e63aa47e091cb02f21f647f3875505ce22347d645ff93d2271409685fe92cb270c81e45ff93ee27a42ff89c492c7433428d89d50a06036c2e585370a6a258c42186dd0a02052c0dec1bd1331258ea208960908727444fb89e90d8e0cfc421496193a227dc4f4896f13951ba62ac855513cd19fe37486e70cfd0d461a88ca492bf1b1c25742df81aa0b7a063c0b7018d256e5a9941f175925661bf8b6c92af0ccc19c8b4a8f371e6c5ae4953825a17fa1fcc3f928e5031e063824e92a314e405046bf847e254224bc4970d7d25461cb8d62924f02dc4934499872e14dc24c85cb0366031c0a2479b96ee2f4446a8bde8a5716241d881cd0396056c182444b8a2212042ab86c70c92) (ReplayFast.packedGroup 6 0x2a7c2be8c070b22204c5e490dd283e4e7c5ad40078a5e2f242978b2f106e001c297880107561624a2081cb0e66052c0ad80db0fae009c5d9857b04720e242ac851716ea164443b83a1066e2044409881517761e543b590dd0ece152ca268721030e290c2ec86c30c862ebc092943d050e02940ff4837906e14bc5e448378a5e2cbc003852f10020eac2c481cb0e66056c3eb808b021e02f457848018a5e2a7c2ac852f074a20045d9452f8a5e252441b452f800e14bc41b847b0a2e2f7c2ab867d280e21543ef85910aee15f455383ab0e6603a40e5824f0116043c05d8a4a8a5f20dc23d852f00da268a297c52f106e11ec599452f906e001c23d8bdf0a5e11ec57d452f88f6155c6068c6f0182042c28b80db0a5e2a9a637c51718cf11ec553847b0aae15f42c888131016292a41bc83718c331844fb940710aa1f7ca384c6180da26b262ac9f7280e26b2626cac1280e29c25c4cb43280e2b1a56bd46d15ad20de28b80071712155c2ca881321ba313441b900b0a36315409b8ac1151e2abca0383370d8e29c47ee901301820baca474c55980a2a061d585890e6603a40e5808f260e093a41bc007171220dc2ca88131ad643745608a0b27722a045574837971220da626c595102643742ab9441273e30125c4c517171215f40dc8c458aae164c40990dd168629dc3e28ae29713145c2ab8b890afa164c40890d72316204c86e939f169909f613e8fc0985b2b0454391bf157d07e632f81f8980b301456048378b2a204c86e8557089220dc606c3ab0b121ccc6cd81cb02b61f5c604c1d9176120de41b8c058f8a2a1a5d8c089021d2e262ca881121ae462c6164b87a8da2e0a5acd46d14652d365ae941f17bd112686e876b08922cc653294071431112643d844915a92cb686e8a0b15821aec55f4b299f92404413e8fb4906f2a1441b8a0895df282c41b8a8689fb28cc43d8ada89f713f427d4ae3a73e2c52569ca4b2316282a568c51317dd2b16538887b14152a762bd89369503146c8054a77963651b453f49619792258454f423d88fa08f2228c6a508a124de2ab893694eb11ec62248398d322b4a176c38310710b7e17682de8a0b141463948698af621a2520c5d703d112d61d384b4815b0ebc0564a1f8a1231524f6c39f13d9284603689ea920b0eb448249e7868e1b5a4d9d2cf047e0ea4a2f838f18111e5e152879693530e7c658499b966a3182462c337118925b61ce839f14fd1e3e1bd827a85b30e744dd41d587362e02003c1d505b21e3c0038b2915362ec41ce89618afa244e2ac8912800f075416c878f000e15ec4cd839f12da25844898b2c92db0e7c2bd918b21ae1ee4408828f0b5e0a044d48c8106fe25444b68b590c9e2bba4d4d30912262ee24cdca75267e2a741ce89129323145c19f839f12b315644ac42e3867e038415182e290031ebc597444781c223ba0eac78f05b2001c23d855703aa01b4a07899125ca0e7c44141d5800e1e3c16c847b03aa111c1bf8bde888f0e7c2be880083ab11ec2ab8a77154a0e740ea837f067e29ac60283bb1312111c3dd8aa128624374500941f0182317c540495986fe09ea400c55711051fc61bd88828a9315f440042d985b21fc43c7858b0e5615245d9895126d222fc2bd888292a30dfc1be8a4092270dfc44148c986fa220a45fc39d165d22d62ad88838a2e220a421c55b10030df413d47f1800e11ec3c787f100da26cc4f181d513451fc62c587f10e5615223f8c00708f61e3c4f38a4b06fa11ec19f83bb17be202c3dd47af81c222d23c7cb8b000e11ec5cb46418c822e1c23d8b928c8311fc2408b84800f19043d780070f1e29fa3d9c649222d1e3e1cf89610afa164c40e8749051e204486b918d102643745978b1b162a2d0c15c89171aa61e3c56386c1065a26c23d7c641164d1e6e2bd8aa68f170df4864817528d519063208557032919063208007073a19cc2be93230b26038440e8bdf0e921e2a339c7f1158119065c486408c9f030462f46418c82001ca1685931022435c8c58b968c83001c54c41d5873a075212cc64904b10ade12082430875037e0f58784814f0e6c438405190f62b92003c007014e2cbc1ce80510fe22ec2028c57b00a2037c2c981958ab22f2206fc81d0e9216bc57840518af60e7402880df0b26204c40e8749051e2f245ad813703d61e1452140dfa6d24b1498440a7800e029c0ca80df166615ec5a18917158d037e06f89e5026e510442140df873a19cc09b944101bd08961bd8d5483ab0a8c3288258832b001c0538051258a5104a289441026e1e6c06fc5570af624dc4ab881d0e920a3c4ac83ba814f029c06f88010aae15ec49b881321ba06545119407141906562ab857b126e204c3b5864e81bf4d2c1ce87e2814f22fc05389e70fe22cc2053ca250aae15ec49b881d0e92204c86e876b102210bc028824b09a206441be90c9273637244db8123024a029c5a18711222e354c42287b30c821ac415b81d5032a1ebca288b1502c6379c11280ed01bd22fe1ce88050fe22992402c37d0fc520065628b310cfa287a3f8c37f0fc7145c19f94648eab0cb446946738aae15ec49b881d0e9226b42d7c39d0b5d193e43d8ac68b5f0a8c70a4007800e162c39589d10a9304dc4cd423d8ce2152206fd0dd12ee18fc028878503b20e4c0fb87548153190415b85ae800f)) (q (ReplayFast.packedGroup 6 0x1eca0efcb270cf22a62054c0070a921bbc0548a5b03be28ca054c0070a921bbc2ab80a90f52142c409876b0d8b077c27e40a98dde155c40c80a90a16204c86e86c5175a037c4ad46c58af221ac37783ab071e0f1c01e86e5068e2d2a054c5170322155c4ae8b7d17f21c441c58d7f007a2f5437186df0af610bc23d89372652519c40986c50ed643746d38721024a02a240cc6ef0aae145c53b87b3101b19e40ef8a8e8f672df4a368ab48a93001c2a487b30aae1ea428588130ed601449cf87da8f532fe433e8b068a93001c2a487a90f67296c51f8a650f92319a3d4c5570f522e8c5d6850b0f92204c06f8b528f530ebc1c793f28b2715e446f45498aae001c2a48a5b144a19e45054549800e50642ab85931582145c54c886b0b220e3c54385491025164e00394190aae164c28b85911026202c5fc8b430cf30e9464c4593800e50642ab85931022435c28b86791746492459346798aae50642c988130ed626dc1c78c45074a32645b18bf90a930d044694007800e19e2053c517073e0cfc2ad8548800f001c1ed80a5014e2e2c54f839f12c11e7e454912f0be919e605389dc814b029c4ee800707b6029c05246738c9a2ea2053c0a7129a029c63045f18af62e5a053c0a70b120bec00345eb866621c22dbc57b126e0f7c40e839b0666316216bcafb149619f45ef421d811e043a0f2c21d0209029e05382d703c9118e1d691c887bf2e0c48b8ada85af029c40990dd00da31520f2d40f1429075e33c81e4831b063403f8108830708fc1ef40a783ae029c0c1894913da19ca053c0a703062524a38425d875a065c1cb823f018240642f88907050a09c467f40a7902643743d48183014e001c2ab825d18990ab64898a6e84bb0eb40cb8397047e03041ef901905be078406a825d0c7e03ac07787b505660afc012885905ad075e0eb8183153104e609c8133038303ac07780248307155c2be880d0306029c0e0857d1022435c8c68b81103a1d2440990dd0aae0ab43d98c2515b2204c86e857d1022435c8c68b810aae1ecc40e8749000e08fc060839f051e43ec45e42ad8382075c2be881121ae46345b941c195da001c05382ad0afa0e7c40890d70382036c16f855707a10ab605381d7000e2bb440990dd0559110606a82148307060c1cf857d014e001c2208a151022435c8c68913170511061cf857d0aae285440890d70382036c16f83d19106244c1bd8b1285bf0eb40cb8397047e03042f589070be2330a0c1c1d703050ab61d68197175a256ca038ae5047e206416f83de830715f40c18a1515ca204c86e81bda80e2eb20c1c0070b1626cc0de417d8ed628fc5d689b721da0e4c5a940a782fa029c1e8817d03ae118a0bec1d7014e05f40c18b2d0f76204c50a942d151e16dc50541838afa2bb4408881321ae43748c68b8114661aec5c1417d800e075c2c58d4d014e1cbc0be8d410f6a23820bec58b0e5e162c6a68d410f6a15f42ab81831fce22040be80db0b224bfc4ea41838afa0cb444080db15da204453a90d70881029e05381d7132e060c2c5872b1fce1e7c3b888571899060e4cb81830559265e0c180070b16075c0dec72b037a265a053c0070306075c1a4832d0b1606f41568a8f141629c40538a98855b15f42c78a14837b1cac7eb82750379060e00381d703060ab23cfc33f26dd1e2e1bd89f8855b162c3958c071fae0bf434382750496082c1568fc10f3e1a0410286010c6240b2231c57d0aae20344088813103a435c3b5874900a2431c3c58a19067e118a028c051147d118e43d8463147d060e00381d71366060c2c5872b1fce145c2be85570b22204440990d70ed62ecc9d481a510f605d48638ae48307001c0eb89b3065a145c2ab857d0b2220743a488130ed62ecc9d4887b28d62b920bec183030a05f47988ea91eda02249094a759026207486e874928d6256a4d9c58b0e5635046a187b50afa48ec4408a150cde036c40888130fc2437453a8b4c83af162c00381d71246001c0eb89b3180e08361d4828322760e442f5820d0d420f82562c391255647b425049b383ae001c2ab857d142a204440990d721ba463444b8b830f8a501c5a58adb018226ca2c7c8111026435c3b5918d09f914be2be855715ae14bc2c743d1957e2b1424083d09693145c5c348bd917a2d22576c57d1429075e57681d714c92bb60eb8ac1000e075c2be8557142a2b5e409876b136e204486b918d1706218c5b64a158aae20323edc9b710f62b523d0c8111026435c3b5918d0d6326dc5a5459596b2218c51542af814626ca0ebc0070b16075c39393d1276a0e3433490350c92194445590e71429075e00385950a2e2ecc28b86870e22001c1da855704ea13440c8867d071635fc8738ad5273e1f6c2bd842f08f624dc994946710261ac43b581a5024a075c3d082af1f911f6e56b8a6a8b2b0ea411f92cf071e145c2ca88130fb643748768a4b283e11ec51589b301462bb431f8d211335319e9cf8a2a8b2b319c2ca42dd8ce20a9416e479787421e5a35bc5170d6d30361528239074a10bc338941a88972b0455f8391258a112c5574c0794e2145c56086b7154d2ece5328a4b0d6e28624a4c47b154d20de3288c00900315ec57d46c3829a0cdc613464388f62dda297c47b17bd001e297800713b9152e2ad8a42850f44c418041ff868e08d2052c1950a2e) (ReplayFast.packedGroup 6 0x85647b88d701e20b7a07dc28f0f821f7c49b8bd4816f00642ab8007016e03ec10a8a5b146628642bc850d06660e6c3c7421586fa08543e98813103a1dac3a48d5509f908564848b7d0bd62c1a07dc007003202dc2ab80fb0af214342c8881321ba2cc400c8007016e03ec00c85570af214342c888130ed621ec1da87db0b162c4c405833f0e560d0c84040fb94b62c1c46f887b0ed6204c50a40b78aae085407d83510af214342c88811103a435c3d68749281210fc05b898514162894519823f076203c4199839b02a60a5c87981fd061102de1be859110260e4c05b839b28a243b45c140b78b2220743a4881307760ccc05b8b82887f15e4286859110221eb41ce843f069a0df41858a32887f0e74441435194b624245be8bf906660df487987bb10161f8a07dc95701f615e4286859110261dac1a8839b0d6228ca1a8c591103a1d24147827b06fa28aa07dc90901f5085610a83510aae15e428685911022435ca0484811026437415c843f14162894532886706fe1c8431f8b34887f155c2bc850d0b22204486b94090902204c15c8393076a162c239843f1a9a219a21fc2b9087e2d0a271c393047e311c433448185720e7424084d992262992240c59110261dac1c9837d219209ec091832d27dd11ce15c8a0b158210fe1a1883e86a30ae44f58a5b014e2ad41a88b3b10ce03c443e435186a211ec5ea4351873a201210ac2150aae0d442bc850d0b22204c3b5843f1022435ca0490dd0bfe30140788880887f2c549128a2486a3155c5b18a5b136e1dac4098a9d17a908562ab839d01f615e42868591103a1d2414788c9145503ee5b18cef14b502de86e837f118e1c8413d86c10c7e0cb43c6401f8c7e007a028cacb0289007e11f83af072e065c80c826b166a02dc10a8375052e03d432a40198032001c00f89eb0aae27dc02889c511a227a44a6843e80a314342bc87c510aa1f7c4a6858c804727ac32389ca803f155c003898513d61f4c409876b10f626b44c287d310261dac4db89c503d603ea00cc00700a2006400f943f17462eac2868b970aae12042c68813085e008c57293cb1759008e86e92c5175a2e7c619848d06a1007e00f80228897054c37284e2803f162c00f4023800e162c49194190aae225c26c8481004614342c6881321ba29dc33c844b08e5008e55a802316f913665c08bf7157e1434a3644738aae14bc626446f87560304490948f0a6a366c8ba81ca87bf03c405742d78e6e1d8211ec3a7123d07265c38ac0803301440e4858f003228fc5d587d308de204a00cc007047a0064157c6471465006611e85570af214342c888150ece204c3b58007003203c464982af0296239463887db01ae3974082832d23d500662ab85790a1a1644409876b05ae064407f847300320f7a239c6471635006621784810aae15e42c888110fc200621efc64716ed0b5e1d58a63136e434c5b5423d8aae15e42868591102e1d14409876b10221f840cc82d707be08f417d8c930a8624045d9423d94960eac51280ff047a19c450c8ccb071e036c1e38c3506324bb21efc5570af214342c8881321ba1dac0c889b70d7611cc13a83de88e712042ab85790b2220443f08ae301fe165421780198ce234cc66584732652036c26c92ed007a47d400c4595a73e2d722c7c1c90aae001c5d18a5b07562f542bd893710261dac4db90d316c50abe078838f259e47cc37f91132222244410d8c1a839301442ab8007283207242868591055e204c51f8bab08df437435d8bac855f506423782af0c8e2a3a157c5570a1a1644409876b193219e45ac858f0f420d2c53b82af034d11bea0c850d08de2afc240939f15dd11be2ab850d0b22204c86e876b193219e41a582d7186629941efc557136e2db44318b4285af298c4db939f16d50726a0c855717ee2e8c52d8ab51182204440990d70ed646344db8b7d273e2d8a0dec1c908de0412057c3af039a071c29a80ae83631f1c977411596ba287c5e840af8f9a1f3c0ac84a1103e041401f81b081530ebc16b81cc80a301442ab80070b1602a40de80af01e20bec649853525de449c08a84a1050701ac08640af87520a0c196820d0aae5064057850d0b222044409881521ae43743b38c4d029e271c0c580db00fe0432057d419041a02ba054c0510aae001c2c580a9037b50fc28b8591102643741ef81bd15c90f7e962872b111502a602880070152165435b8579112e1bbc01e86e50c860f7a35bcb0717aa1adc5fc459587560304490948f0a6a37ac16bc1cb01d2004401f810e8153155c2c59419015214342c8881321ba0b5c2ca86ef101a29da2cac557273e3014297c67917110b5e96288970a4205ac7b0817d82a6053c54740a9a832155c05480af942a204c86e8b07280e2fe2054d2c5112e1522028c0a9000e014451f80af02fa296c2868bb2815f155c52d8a0b0a1a16543e48a6480a302a42ab8007015e06641d880f105ae50fc28b859110261dac4db805116a608fc8a48c1f07261126642827085af02bc0548557000e05f43d482d70a1611ec40984490ed64e7c37786c482fb03c48c88c39259d02be0548557000e506405785170b22204c3b5817d00a102be00394190dbe1f4c28688130ed621ec86e85570a5e31343ed8b13015e163a297c38f21da14bc56046df800e50642ab851710d622e43d94549926a))) (q (q (ReplayFast.packedGroup 6 0x1dac864812317a2392c3c6405f832a0bfc9a5878f0ab6017c151839d077a1eec86e855b0642017c2bd8bdd10062f7a018c3b50b161cac01881950726090e330948727921abc121924a8063065417f80308f1b237c3c6403180621e3e39f839d09b11cfe2bd8a4a80634d2c1ce855b00620a8c400888280630ed42c5872b073a06e41de87bb21ba1e342bd880117be00c41d1866f0e7d1e361ce88b485170a8c1538b0e851303b43eb849d1231095e0ac92fa824b0dec151825681232f7c3388c0080bf200457d8741162100c62ad839d054608e42d78c290f721eec3ca81250ed6481c9cd809100620a2414581d300bd033606689ba8e972ebc1d140cd819a2712335c2a70cd51d166a3939a8e8311fc43a466b88fe19aa16cc3b527021d02066c7450e9601b44f58579073a244c03689eb0af206540668c370dd207f416c86611a891d2e3a5839d0f1a0a8c3b089a28f1b156438388d113be1d862bd89128e974b941ce89e30af6220c46886e88e8b27dc1ce8745142215e41bf944b11051d161da938128961d064f2857b03f91c6e26f90088e03244c52446ff91a6204a37cd34b14a61ce2371c55b10d91b7e3308d5a839315e41cd837f0ab20ccc0e443b7873e0eda362c0c302150b2e36982ca8d6f0d6497946b1a0363a840c08f288cb301c48bb818e8cab3c94789817b1d01191e03c81688017002c57446438116021401242d784820396087810b010a040202fc05f05ae03922ffc48d0ffe376a259c39b0965177e1d787cd0bbe071a2f5c0f126b9177e0ac849d0215057e0af815909390d361a6874a8b97053419b888e8b6f143c49945958736236a2c7c6ef11e22dfa2c6c1bf21ae1ee4a064583867e22622abc1232779152e04b81008a9312344af452f8b0e4842296c57f284913f63db871a8903162432c447388fa160c606443f8e4a46421efc34523090f562b484c8879f0e2c60a4131872a308c09884a103690f2601e86f9203e1bf481443c38d26409a1dfca8b06d230ea185c30b136d07fe0ff852528d90e8e2ac9116861b0dec65f42f5a76e39bc0b441fd8a2e0cfc1e74195803206540fe41ff87461b940a441fd83fa006400381ff177a2f24285881321ba1f243c48b5b11a22eea0ffc01917162f240038019177a142c40a874303fe2d6c0fe88d117761b1c462939f16e907fe00380190f922ef20fec0190a96001c00c81fd148625440538bbd0af2142c409881d0ed643743a4939b136e2f2454f8b5b222e35545ba82b901460cfc44183bf117e094c2718af083fb00642a5801907860f245c58a430a1620543a18767102643743b588110f5a14345e48da70f86048c36082f516ea054c372833703160c34386807f03fa18840ff43c98a16204c3b58a43136e2d6a1e1c00700322ef21ccc3af17010d4602294428617049c705430982a6053c54442f18f9a1f3c07482ab0f62076c1ac80bb09420dcc9ed42df86b60f2216cc2a713e509761a18d9e844b0e7414741bd82a6053c4c541878b1624a20c1cafd17d903ee86e876b192902de1228462803f25b41474019816e00642ab8007003e060c0de80fb0af214342c88811102a207486b87670e92502412e82d9030e26b411289ca830f0ec428680f1038e07340a585351846048c19f818685b329c41128a8e84bb15e42868591103a1d24a2882d90666097216ccadb0b5e2c6a12ec5790a1a09ec10ac37b06fe2c4a07dc9eb16fa2c1c199837b042a237c07d41bd8aae255c90c81bd13d6272c2bc850d07a906f60de921912ae155c10a85790a1a09ec1cd8b7708f616da10ac90916fa0eec3dc87c121ae1f7c4078ab505f62f542bb8936837b48644ab855728a206f42bc81c98a1a09ea0ded45116fa2c1c5b18b3b056a0dec07d882b047214b20c1c557042a060c0de89eb139615e428683330b2209ec408834d0f5a0c2a0dec397018209742bc850d1932164440e87490392365c49081af0a6a04c43eb81bc83932a3c42281c884bb030462f839716fa2f942a483330a262fe46cb81af108a048c09887bd0e021fba10ac18312ae08520c1c399073651444f689cb047e03c4060829703ca060a10ac557042a15e4286827b06fe0de45b6421593d62d8c9628bf906a62f9200fc0b70032155c003801f042a097416c85790a1a1644408881321ae4374a048c5505be313216cc9eb160e237c16c82df81e20bec3e68c930a6a15040ac85df08310b661bd855711ae220a12ec01f0aae0b642bc850d0b222044409881d21ae43743a4940904ba0b7c4d685af13750b7e3e682b9171216bc58988c70686346c360894b01d202ba16cc557160e23dc46f87f0842b001c00c80b7003e155c10a85790a1a16444088813103a435c86e87492812315416c83df18990b665c4839d0b5e0a3c56a425d94e216bc53f4215803e1ada07dc37b0aae23dc441401f8aae0e5c07d85790a1a164440987f5003e020c46889e901530ae41a181eb05e2380c4d8401f81f6155c2bc850d0b22204486b9409102643740548215133227141bc89f7237e1c8400f89f4842b097416f80f1185902a607d85570af214342c8881121ae502440e87490152271416c828e815302a4147839d258a2d0c1a98b38815303041cb8a870b9606bc29a80a881f727ac46f821501f62d8c041c0c1068607ac87d874104820f0c041821127d5) (ReplayFast.packedGroup 6 0x13962ac855517c513860538a1685c7156416cc55517e1090e23d827900ba00642c5872b04860b6417142438726090c50842e385c6138216cc58b0e560e5446882d904861392342c3a50afa294c37c92ff0b220a8c070881315f2323457942e38afa15642ad8a4905c6285a272c4e509c3145c27044e58afa15642aa87d305c62bfa270c57d0b2220743a485af25fe038457d42d980da1ba416c447b84f20064270801911a2145c4e983a508f513869c483a50a2e11ee47780e1172d09e602e801900622ad413c847a87f315642ad8a0884f315bc2488a9911a209e428183f91c5a0fb4367943509c109e6342878f073a1af415184e50ab60e7435e82a30f3609e235eca6f0ec229aa342c39d00da261c272940f0dc511ee54c847b05af0e4c50893c9018a0b5a320c6850c1a1aba23dc517019a0e7423d8aad0ec22a8223dc39d08f616442bd877b154911ee409881d21ba1d243c485af14dd0f761c4942d10ed09e639c86e30f1509662ac88dc819b15642aa8aac80bb01740668bf681bb15f437183dd14b1033600c874b100a033402e851701b9044e2888bca81bb037415382c9074a15f43718a4481bb2e8451c855b04f22e3a02ec019019a1d2c402805d01ba044c12c8bdd06fa156c1d2857d231603843ba90d726461dac23d90c902461c145688e4b178909661d2857d14c20dfc38290d72316291a089c3a50afa298c2ad86e325fe0a8c0708bdb0d7a2bda06ec0a705920e942be870080bb00641d2857d00ba2ea451d8559071621dc5cd86f50c821b445c9405d8afa006402e80dd0ab609e45ca838b0a2231245c686f51709037651e87591469017600c83a50afa0964406855b197223bc2c8805d01ba204c86e8b95122a200c089480d946a09668c5847f286d033601880190e96201412c8a0515622a4c0668aa284b300c400c874b100a2a6455f839d054e20344078815019a2a6c12c8aa4901f140c153839d101e124440b8c290246391a40bca01141215ec23f855906fe21d2406c80d000d20564ff825914112036153839d09ca156c0668aa51bee1c1c3608e2d101913965008a090af61392407c511101b280c0668aa0900b0bfc0ca47d38ab215545e7479f92262fd23aac755054e0a8c5364755952a0a94534474b93d601b44cf858b1a951bfe1c986ff11491af61c9839f0afa15642c888430eaa204a00ccb150062006428b8195137644a41c68a250ab629fc2be946d0b22204c35e8b1a83ff053c28b81fe831b227c4774019806226ec0ca8019031a201453f44b18a2e15643a588a4831b0e54061889b119a048c28b84b1073e15f419f8913166e15544ba92ff102a036c3b3818c896329f453c89630ab20dfc07dc6c710a221dc3fb93fc803303ec53980190a2e2c9445488130fea43742588a1d27721fc458f44b1964a0e5444d88cd02462c7c3e986c70cc212c49a240fb832a1e7c07d48058afa0e7c053891314451e7e53f857d073e244c5a140fb8f3e03141c98a73164a145c2ac88a928da204c58b90dd0572201461b8a1d0f8620fc07d89770d820b9c473480594e62c9428b855928da2c5c3cf8b1f1afe020c50e479f901a23344078805014e2834510879f1445203e5398b2315861e7c592480d8fa620142be839f158e244c1bd805f166d201653e8a7b14ce156444347d394e615f43e944e183ba13821eec55907b91f4e58f8b2525a621da3d9c72702a11af615c8341107e2d0a00cc019163915ce37790ba806315cc402803114562d8c2bc8b6d032a1f4c31288130fe22d82018c6bd00620eac2c487b3000d202e24e8bb0900b1af43f780308da70bc43698133038e35cc0834481809a120235ec57313890b1635e82c4806315cc0188b52900343340ca47ff927e05fc0bc8f1482eb3a3475b81751d091fc62b7876b21ba369c3b187c312ee048c05186c10c7e11842a3c5470ade0fb426647e39afe2732335c6e5139515ce018866b0ae635ac3f147efa25206523f1c19505fe28fa2b9c66b006215ca3edc671172d1f3e46881868f8f15642aa88d1173915ce2b989d0814b1edc0524573832a15cc86689848ae706541c685730f6e26122b9c19513d614343e389850ae64bbc09189ad13ee1ba44f483890a9246ac9dd47c791a226123dbc57325de1e0c0da4741886a388a335c741006219aa2abc56f18c60fb465e85470aae1332100c54d04011ece39981cb1b361ec6074815b093a1eb6321810e8cd735ac0ca857b0ab62eb428b838b0c4a16443358b9e8f431e848d147a98dca2e0a3d0d0dd0ed61e561c583a28e8300c43a0478f818a23e23a0cd6b172d19ae409876b21ba0e8e3b18721014644720fbc12913d100c60fb8031162907de0188b5d0af60e744898b6c819b15ec1be855b0e8100c6066803103ee06520fec6ef007a2c6c3728b3a83ef0bfc51281f706fa156c5a18b3b0af2142c0fe88130ed643740d383a3014618fc1298d45158d07de3ca83931686145c6bf8b390cd61e3c40982b91bce095c07d81f70fad1e565638b430a2e156c599866b0af61d2e40981fd0ed643743a5478f8cd651441be881d0e920eec3c6c333163519ae2ad85910af62cca018c03101990ef60f58276864302fc087405f8aaa220a018c195064200c402f90cd073a1cfc38089130cd62982190c37d0ab60e7419f8b6911060eec2bc857b0f76)) (q (ReplayFast.packedGroup 6 0x44c2c841d783921564003879b0b22204c86e80070392282c53882870f85073e00382d6839307240e6d12913ed07269cf81c514ca156c5a441c5800e2b0205ac24501d610dc05a80a0834f190c086810f01de12720d2c05918d6080a0c6ca53060251b4a268a0e830f165c33d4175a3664a920b0c16b1285057e32488ce829343ac4094109a2b64a82066c0f1076237ec0b0815b039e127406640cb85360a5c306834e80771ffc0ba4039979a04a452340078076001c26882c700ba00e40c381950212095c1f6856f0762032c3678493057a133409e87d1060a0dcc18f92888213134437782bd019503d6798817f1d51033e1d88199047e307c1c984490959032e0eb81dd0c5624ba01cc58b00721caa01dc109058e017406580f11326042406580cf000e1344163805d030e0fb424f92fb1ff20c1401d81f11f59033e163805d0212032c07a80f301e2001c26883b1033207140a481871a860fb424f856f11ea3fe401d8fad192207c41828011023a43e426684351c86117a065c149058e0174084800709a2061c067935d0195033e482820b23120a6a065c2c700ba0ec40e685411a863f5c0e384d111ca31c40658867032a033c21e83ed20a63b5c7fc86331c6e23a47d641578c5218bc07b41498212001c26887ce8213162c01c872e81970da44394007800e00e61638d6f00b9001e0ca82c700ba001c01c80f10b160bfc065815704b21cac5ea857b14b60f049d4859110261dac0d281a70246028c084815f1e22426c0c6806f0291057e290841d03ae32f496f86cf03b9055e07883b11bf605840ad849d019a042404481ce807306542c5873102ae00e20a4cbd50292450a0abc2c700ba001c0e4858b0e6214842b783ed05f6324c80b8bd50a82055c0af845c83930b1c1ed805c831b3c44849846b2135055e2bd847f174207543cf414988da11ac85a86172125033612292d6800f27ac28b858b058e017400380cd0e56408c28d944100da05240ab857b04f2261425889d082af2ddc5cb896f17a105265c18bf114ca12cc5d640cd876211d466d83051cb2073a054c1571f25017602e80a9003200c40ca850d019a19e42ac855b03920e9c0a481ff14ca30dc0c641ff8aaa156c2a992ef14a9072606681c911a219e42ad81ff1465072633c855503fe2dea0c6c34105720e9c1c6819718be04ec100932701aa12d412f8c62819b065406688d107f2142c560811390261fc450540cd832a1434066850b10261fd4560857905ae2abc43b85490712048c64b8a7081bb1c9c44e40a98226017400c8031032a06341ce80a90cf21e8c053855921ae1ee42d780dd11a213840f582771305037633c847b0dbe294a054c18d073a06542bc80a911a20fe42858813103a1dac3a4828b0cc2244c3a28a08815306341ce850d032a15e4066850b102620743b587f50e920a2c86680a9155a037450140a98726372450481c9015227ea145c18d0b5e0e742bc82ac831b063433c87c713a506360ca8a970ab2142c409876b21ba0634330828b152230dc4fe838b0f861b042ab428b8af2189486689fc831b1564285881321ba1dac0ca8a69289a0e2436087210c7e0634468855713f906361c4857910ee2a42089c05d003200c40c6828b1002044c33c80a70ab229841648a4882270e74286857907f2142c40e8749070e281c0898abc870f0e7415384010dc62822145c1951002274c33c850b152e27f4409947707161dac86e83a31521063602e801900620e1c0c685590ab60fe44e98a1705160e949c39408831b19e40c64387870e234423dc3a50f46435c40887b90cf214142ac93890b5e2bfa1c3c18d11a203320c6c7550a16204c40e90dd0e924c3c54a8a690bea2a5a0a4c123074a15e42688679029e14946138149065a1b749a993f522f5017600c803100ba063423d84e507820e1a272c259140a065455994190c4a2aa41e087a088f701740c687ef13d5111e89489ea8783162c4994279962628643128b00831b006402e8279000e06348948517070f0e942be83c10ab223bc2c8946d01c2204c1c38b76878326fc1d282e311dd0c062be8a530b22204c3b5946d16f22b641808a30870f0e3415c8341107e292a171c0e117bd0636003818d13ee392c37a813b130906361718019074a00c428b818c85bb2a9c3388abe84f3017400c803105ba001c894827885af514c505427984f2145c00383f915820e1c16b8a70870f1e6c2c8881321ba5134143c6c10f360e2443b8287000d0b760188998850f38b455742799332001c8948279157a281c6bf86f5155509e613c82dd000e0a1c37a8ac085bb001c89483f913f228240628a010782204c1a38d4521ba52b44f04279957e001c8948278850f514c560427987f2001c13c828705ba1bd455242dd870e0f04409876b13b60692143c287154a35fc550428790d20f041438aac84f3282416e8a0080bb01740ca4243a27a13ea089c39306fe204c40e893911a50376421832d0dfd0176121827900ba006423d89eb09ca044c27283a50afa111c1bf80dd0ffa140c8c586191489037612c83a50afa03744778959054603841968af50dfe2912223cbd30c0a1e3c582411393d609641d2857d088e0dfc2888865022514461de8684888f0e945f18bd30a22111a272c3a50afa162c466893309ca23bc2c880e1102643745e5878917a5) (q (ReplayFast.packedGroup 6 0xc439f88ae8063145c02e8031000e065400c8b6d0ab2200416b805d0fde001c0188ac9014a0064543857d073e4bfc65c827b01c2036c0a581d681c302940188007150e2db44ab857d12b1029602e87ef00620c1202ec031000e2712018c019032a017416b80a5006203843e489eb0ab2065416a8e4a81c3065400c805d05ae27da02ec05d032a04bc16c80e1014904be02e8998814b065400c812f05ae0292097c05d155e254c56040a593d2254c4fb405d80ba065405281db00620e7c3e5828f17f102960038c4a80bb15f4018833906f251ac3e087df050206e40978bf0806300c402e87ef0f9227ac0528559014e145c3c3412f91622aba02ec019006227440ca82d711622a62018c9f70fde2eb200fc23f075a241c138823f075a241c88a821708820a14135401980ba007c00c8031144a2224599405d80ba0b64097405d832a007c00c8b3b025e0b2c02e412f803e26ea02ec01f003200c45a189531671007e00c8031003e0654097805d031a073416c90e70506296c1d187b10e6507360ca8985112a1bd44f5418d803200c44a990e714a9017609780190062007c4a9855900ba063416c82bd032a28fc37a8ba2831b2e7c4798a54825f0064018801f032a04bc12c87c9088d04be00f8195003200c4097805f057a2742097c0190062007c4a98559032a27a45cf839d105e1d4443c866d0c7e0b641ab947d09022f9200fc019003e0eac097855b003200c419e851710d60c2c2bb8d5e825f299400f81cd0329007e00c8031003e04bc11287bb0ed64894532412f803200c451f85f110d50176a25805c803f007c0ca801913ee017e16582ee80bb261447989d0803f00640188bdf0af62eb45f8839d00bd006600c805d032a2a1c053801f155e2b040978a0b112a1002097c01915821564053801f155e0f7402e8a87032a1fbc0ef80e183b62ad200fc01907ba017454385550502204c40e876b0e9226dc00f8a0b0fde2a6200cc0e1003206545a18953167204bc51283f90dea2cea097c0e107ba00642be81950fde2c9c3e5801f16761f043ef828103b62ce2070c2e30ab20f7402e819505b20634070812f0dea2d8a097c38b0ab2489409387710292215c28186ec81c304bc07088cb231506361ee82d9032a0b8c2ac805d08160e945158a5b15a60e1428d818c874b0b6402e8195018610dc1d281db16c50e962ac83a5223a20ba21bc7ef032a076c5d1440b80ba0b8c2ac88b101c30e940708b6085c70b8c2ad83a50afa01743d7886b16b904be5e88b5d0a2604ba171ca6507ba1fbc1d2857d00ba2eb45b6837906720b8c98c40e18a2623bc0708b5c83b7030c0ed44018dea2ad21eec3dd13310fe600c889514490f7602e8c4a80bf0de402f43d7823205120edd18f086e392c28d83ed07ae190c20581da87a3041c52d43c19e163c242698f0280d701ac0b443a387564e3a192c35906490e1e180869c86831b945b9431f8b624a82180c127025a28da16cc2d9063e06541808341225214342bc85590b22204486b800716a6001ca048a8686830b642868579060215642c88813000e065451587f10c4a2d8218fc19505b200c400380f105ae14342bc83010ab21644409876b021632bc5154305800e2d4a180c2d9000e2db216cc7c905b1077e28685790b2220743a4801f03bd0bbe3a8835710f2030c36942d9832a0b6416ec0c304390b6644a8a6485af03c436242c981861b14034810e850703b414192ec858b2c9c1d08b72857b0e74147c28f21ca507a0d2c02d03490ab6287844a8517157c2a442878abe4f9a11ec7ab047909e62b08db2814b0e4405242778d3e114212cc3910f6d0176163805c84af047c162412f870604ba101c2dd14fd04be2aa812f029315f40a4859084031b2c5dc41ff8bda1b520f8c965021d0776328867283af0cb48a341cf8c962f220e4c2a305dd0716364871e834f186c95041a387b62d8a083c6e5146502fe05f808b020d049631086a6822702d40d340fb8b5e197409240b7891e2bc2053c57d0f3501b60ce80b6800f065405382c700ba08fc00386611119001e0538393058e017411f80070b161c9c9e8811301f628440368d4d02c2350423140fb858e017405380fb0329044e2c582c700ba001c05381950e4e4f441c9823f022628442bc8d4d1a82118c54c8ac113da244a089c2c700ba029c07dc23f018a43ea053c1950a2e03ec2be80a7132203ec05388a9102643742ac8113038a234457281a3173d071607d80a71152204c86e876b022615642c58ae5147e1cac4bb8baf1fad029e07d81c5014e234416c857d073e0f42053c1c501f60e7c053857d09b107160898bac81f7001c08981c9266a048c46881c5039e0dfc2ac8aaf01f6075a0e7c00714d20f7454841c9800e044c0e281cf0392282c538879b09610726003855913fa50b43d041138a2e4e7c0e4855903ba15f42c8881321ba044c0f8813b1c96111c64c834b0e421c7c31f86c10a8e318a0f8c55928da15f45bd890f15b507760899129000e26620ebcaaf0b5a29c2089c517022506363b986ec82274e7c0e48113031a15f42ac8591102643743b5946d0f2a28ca0c6c57d0ab2164440990dd071a063415c8341107e09e42d68a54831b15f42ac946d031a18945bd418d8afa15642c8881321ba51b451686c70319044e28b81c9039e156400381d72832) (ReplayFast.packedGroup 6 0x1284058801104be092498e90330b6616ec85983fd22aa450c84690592122110c2348462835f06bc0da9175004100461d58391032e12d46f581cb023600441ba853b25dd12d61d583910a6a150c56592ee89670e3c68844b1867e029224fc6310469051e1c98375127a051c05e849e894f20e45a286930d3642f224fc3591b1d001e0038a4e8933001c6bd4497800e163a249c007116d123e00394968917001c5f44489800e4aca242c0072509120e0038aea8903001c8c0447f800e2d1a23dc0071cc111d600391e888c7001c988445f800e2cf2228c0070909112e0038bfa8893001c4eb4447800e122a220c007091110de0038b98881b001c5f5440b800e2fca200c007156d0ffe0038ba487f3001c56743dd800e2d521edc00716bd0e960038b64870b001c4d342d1800e2c2a160c00715bd098e0038a2884c3001c2414205800e2f5a0f7c007164107b60038a5c81f3001c5f3404b800e2ae2014c00717f9007e0038bc2802f082c91d8017003e07b41c1838f06b2220402580f306e620c4014923b002e007c1c1820b03da220402580f306e61adc30a83591062089c8ab826c8097005c91d801f07060e5c1c7823f21f6082c125827505fa07bc07c822d044e023c13692950bde09840258ecd1f423f247da93750c021a0c102404b84c63b247e28f9d088a012a131c69b130226544f989c113b2273c2b288a084c33e947e6900d1d9e23ac7f740f983de082c91d8017003e0e0c1c7802981f2098c1148028843310ac0d2842680531ca48168ea9202e3b5c7eb8fc1206a174401483fe83db07b404680f883df082c0f781ed011a08ba0f7c20b002e48ec00f838306b247f41cb838f047e43ec0f7830504da1ca4115921301e9083e075820e81eb03d47f341ef875a082c1ac832323fa0e5c1c7823f21f608d4118808f04c607bc90992010e523f9c8168fd7207a40d4798869705a22702107c15d2311024e0498f231e4e1a6c78d40f9870a09b2068c9c3053e3d42049cec51e363c5c39a8f26803f0eb400b945f047e48ec00f8271120e024c131869f0d42082c7d6902d1dae3f5c7e0887f202d024e1d6801728be08fc91d801f04e2241c1c7820f01ee0b040db90fb1102082c13681ed0126004c00d80f30c620344113813f01f2086435b816904c2125c90e86d684c31cac1ee42198dce4a8421540f98c7603e437392a10d5e109c39581a58a3e4dca0b1cea902e63cc207cc2c10d6e03e40b486d7092d03e616086b723be12e40b440d1910248ec00b801f04e20eb416080930026006c079820b124e05a48fe4093802e09b40f6923b003e09c4160888104160344114822b23fa043c04940d1802e09b40f6923b003e09c41608881041603448fe8235011e024a068c01704da07b41d6945f047e48ec00f8271120e0e3c33b90fb1102082c11386af0e5602b4087809301f21adc33f80d113d5024e1b99104803f197c92d40179102025c00b8197072e024c1ed8219003d024e00b86bf0182220404b809306e61032049c20b075a097400b88970182024c4f5805d07a603464e889c50f962662049c3ad0416005c35f8881012e057412e8397247612648b594410e52024c0688b091835034600b86bf1102025c0ae8397047e065c06080d523ba01d45a791ff0a02161402e4093802e0e5c1d6820b0d7e220404b815d04ba030411f819724760c1459a826b06ea08ac11482bf007605149d5805c802f220491d820b04ea0bf4068838f0726099c13083a50466005c0b180bd0e52444c2f381a50286484c35b91890a36024a0d2d217207a40d47e08ea91f5a17640d243dd9d523cc40c0902282c72204068839304c2082c1d28233045e005c19686210146058c4fb87630ee2215c1ee86bb21ce26f21eed0e716d5058e4c189790d92058c4c0864912f9058e1bb871d10a21d0c38787090a1e1b744f586b702c6246a1d2c0970206466a00bc0d104c2220404b820b074a466c00b43a581a20984440820b0206005a068c881012e48ec11f83ad074a0f6c1358219008e09c4068920503810f6e31f865f0006007a1d2d23b1102082c11f83ad074a03bc00781d9057e0dd4888929516690e9604b8cb723ee478c8cd84bf03da0e1694a85e504650e0e11f925720310de628e858527e10c2e28a86c2860b179494a42ef812e035a07bc7170e3203da171c37d256a372216ccfdf1d2a05ec7ac42d78ada308a16ac56b23c90b2e03a9304857b129c2df803c855f001c52f428f8ad631a2145c1d9021d0a166708c4e85030a0454186c715090a063648c0a84f7194c1dc41d78a0e075c2d64259800e2ffa112c0071575085e0038b0c83bf141c0ebd1ab0515073600389ee8373001c5b341a3800e2dfa0cac6ef20f6063600390d08293192c3248adc825f141c14540e1800e2cfa053c00717b102960038ba680bb001c4f84031800e2e4200cc23f0726138c0a38268800f001c00c805d014a0b640d18031014e02940ca82d900ba2a1c5b1857d0c4a1bd45b040a780ba2db2018c03100ba28aa052c9c500bb145c070805d014a0064097855b244a1dac40985910aee0bec053412f8062006450583db055e296a070c05d006203845198c1114c903862ad8383024e052202ec05d0706156c0528019244a049c3b58149102616442bd859318822a9a052c05d21ce27da02ec03114ca))))) (q (q (q (ReplayFast.packedGroup 6 0x4d42b481210e4a0674831913f09890d6610e804506b22b1406b801b1ade04fa1acc3a927ad04861d483cb06b24eb402083f9284e1124231856b12ce4ffc156853f02d61174090849c88c7112402083a907f20f2c1ad8151079a4f4489d93ad04ea023c47d85a3021a043c0b5851f01d6042436b80d7084e009c02382230c6219a474483a111563a9422280810e9a1a043f98fbd1e320b4c7cd4459852e0884086444987520f2c020942707f20d649e8913b275a023c47d810d021e05ac0758049004a035c090853f12cd11167ae81731e410fe62d183a92276054428f814287b7050c25b859e841f16d4a504041912e01041ed939f07520d141e3918506b20d6c41887932822083c8c48089243a13bc0a1816e84631b243658bec82bb049c3b24041a2820d1410583db273e0ea41e392cf24ea0d6c3c9941101d618541fc8231008207ec0ae927687f31a8c39343dda0d21a2c83543db868a0eb48e9835904160c8a1dfc3ad27b10e961d283f904c619f41ee43b1888a46a496d8446870f1844a154301870e0c0451341d596d6049c0ea43738d163f420f2c3730d121a2c34790be839f189c31641c7814a0e7407040f182520f6a056c4590d0e02b424c8448817f0e4c13683bf04d102b605f821708c61a1c1d880f104b212b4056823f2222444c449891111020abc2b381a30902071c0518924838f079413640bf84b2116423180bf096224c205fc24b055e116434383b101e2071c17d81cf0a8221e417f80c3231e02fc8304463814a11662f586870e4e464410b868701fe126407082a520ed112e81a83652079112607f872d20710dbe1b78baa88734074751817b1ecd10d629b93408803173483f43ff89a613547ca43a19eca3a840b98f2887333d9c0b98f2a830b06147b041778caa05dc0b981811ec105de74e81771d0d03e607c8be0870b03e45fb4373a18a430434a90ac86df1f6c59343338fae4b62156c53925e109ee29c92dc816715ac86d93f08143090405980a108722eda10aca3b03da295a07cc21514c62fbc07c81290b0503e60148abf17de03e4232814b02a60e6445d4215833e07b607c81ed0802307422541ed81f227d453187ab157e085465f41d596d604b452840f993ea0ed439480f90d6a298a07cc1d509a20ed40f680f909621cc446882f108962dac5c083490d920dba0eac02903aa298c4518b6b143e30020ead3ad091a2e040ea8a6316821eac588837b05460ccc5ee857f04f60ab21b7c6e521121acc843435586e64664012434d87fe0a9c22f43318c92007a161c217054a0aa40f742b58ce22dda0c4c341174502b617d8535124101f604793ad0d0e03fc056807d0756434c0c482b50dde14bc36b833105861bdc83a869b21550cc63388114858742a434d9072856b02b4310871301d2116428e8033021d02b603e83ab21a61c4c06d8011031202b415a8b4b16ba2db43cb8a2a856b01f400882b51706439c51942b5815a0e040c48239054a4eb434380ff0e26036c00883a1056a0b0c5328091032236d41aa42c38702062411c82a50756434c38886c90a4e14bc42586d71b724912056c0ad00fa0eac869801114322b6c56a8b130a5e0cc44568b00815b14bc03e834d0dde1c4c076948102da0eac86986d7058606641c783c70eae33cc9d6868701fe062408a8671015904565ea811517bd0d3638980e901da52040ad8c0908b102b60ab902680fb0eac869871301d20044a408687288205640568345238202241c7852f069a050c334807d035d0d7624e810e869b1c4c074864301da15ac6518289093a0fc40c3845d254210d44538426865f50ec13cc049021d062629784490e220cbc00883ab275a0624231834d04f2157c5978a25163610bc35d81912882212c2968b3a869b2ce446a90d31629062613c8189065e00449d68129144909e69d68b3883134eb4599832f00224eb4512856b08924eb434393b90d8e062442887f704f2081c430418988920e2c2af82d50a060cbc38980db2902052c9dc86c71096214442a87e10ece1fdc3a38279095e37bc0d485310a52028c23b8479069a0cdc456818900b64b8a1a6c71301d252049d68379163205643d6432fa75a0d3425c835d275a0dbc25a944128a20e14a28832f143512e61b784b528824eb409b8b1b1686235458a44b5a75a2cea237c37d291511961be8c5c86df0dbc231d3ad16650dbe1b7843d085e11f42ae93ad0d0e15fc246835d08c6289422487ab0c921b843348e3088c706446e48d230a6511269d68b42870b0ccc4598a2486df4eb43438b2f0e52328a1aed3ad164d0d362c3921116710cbe3c688b2839f19a439684832069073666f834d1081067663185412421061e2d88e28816f455c0c3407d816e01f432681ce80fb20dc5e3406980060014034945f033a073403e89a0839b18fc392854f08920e1432881cc833b0d749da407da8be000c31f854e80d30dbc0ce819b000a01f4012806900e2000c31f835d032e4f4c13581eb027e0cba021c14f02a62a32002c19b06ba06640e080ef008600148e080451bfe0cbe6548c1702e63352008c4ed002201720d8c32f056a1b343914011950213b4008805c835f3f84750817f1e51004644b81af00224bb20d7c0111bd614d40d8401188de03c4076846509da14842db8ac5075644a42768391031a1bbc84c81af0176) (ReplayFast.packedGroup 6 0x186030846b07f6100a1fbc40507ee1f521fdd1b908a10fde3f5844087e3143c7e543ef9fc63a8c0bc8f6687bb04a40ef43cf8b820f3c83e84df21050f3e26a840083430df40d041df83be4eea1e1c64b042d0e261c5838914310ee610b867d003d0e66209931686eb128c2544055a03e01547b4434b8b020dd2179c34b05e509ae135928c86ab0ebc1aa415f8ac6057a1c8c02f091d0e16047849e870702f45d843058d3e0c12162d451058901f603e80ac86eb064c2ff436d81ee251a0a0c00b051a05021a5c3ff1f22137c85842bd857a1e4217dc23f071e0ea41ba42f39f12423c26b909484c7098c4fa42ed928204049ae42e1894e2d1417083dc85c7169410342e1968a1a3c34a906e80f7187c03d858522850b062dc816e84c7279433889ba820b30d40fe409f813610ec04f810483eb0e64751414783ea098c0a3429183b230fa0c5c50f067e062a101c203029e2182146c01b002a0402135c0bd22da002a133c385031103e607c8b9a84c71a6c3484257952a2e841a5928a849f3f3c80782458d364092118cfcf1fa21a2c7e442058d2a1a5c7e441f59f9a0f0c80641e5840a1cf422f41cf824e04a456641cd8e4a04820d6c6a3260a10aa0cac66b13d5059e9828dcd228500de28a8036828f3f243478fd081e711ac80140f1a3ee2dc2036c06d178102fe19f82e281270d0c1794007800e03c4131405589aa401201bc3370d8e073438540198442051c111831900ee01548aa821b085610b427b84f300320db429d835f0a9a03dc2f783ef07e60fdc2f98b35006e14ac8a8816705f24edc896886f053e26944d5899d0d9a334201bc221044610b402a801901ee0fdc0a3831900ee45542958221044610b402a801901ee0fbc1fb85ef06be14ec18c807722a2059c00d81b3166a4d6200cc195028e088c110842b09ee00dc3bf831900ee00640b3801b244206b4216805522aa081c9f8810f243a04348b780d705220a344cd8005069100de18c8077003245449108195028e088c110842b09ee10b410d820727e2168c90e856d22de505c5a8826d006e0d1c39289a1053e270c7a640378442088c215814700320c6403b81672366065427b93f1040e15b45a8842d244216942e7821b243a45bc136915102960d24163803703ea23640f28a1880330c64111814700aa01dc8aa8019006614aa00cc1470442088c216842b09ee13cc18c81ad032a073c03b805522aa13e410d8231275a4b442168275193a168c295921d01e6013404987250692006491783c8812719a405f829f012508c60a38221044610b421584f709e60c640d68195039e01dc02a9155275a086c1368c9d272a1aa44fa89a1094e3f3a0fac5151399079623289e8839f0fc42b5845508a64b0412741958632088c110842b035a051c27984f7085a065422a821d00b906b60cc92211099065602e81470446088421584f700aa0c6403b9155039e0bec8a98167021e04349ca8291051a0dd40d6839112fe026c0ca41cf8442043c0a38223044210ac27b8055063201dc8aa803305f6088c18c807722a6059c00d80d7047e04349ca829106ea0e3c13381958d5200a439681e480ab08840a38223081100de0fa80371e923c3476081cf209500de01b8eb1208a3c040168194806f1a6c01b8eab1e663bfc02a802b08ea20b482485fd09f2413201bc231006e00b474142318d3607a43c091670652209c30484e70bfa08c49b28eb909f23b0a118cf0509f23c3a0fad0971f423d147848ebb0bae073e01b8195a6fe4d920c6c6d70791051e95781258446088421540cf84622daa007c00f028d03360148259031a017423d80cd019e071c0f582af014a0e2c48583b8819b00a412c805d031a073c15786dd03ea1cac0ca847b0ace029410b8481077221249f2885b0f761ef4360863f0ca210343b58743003e12442b786db079e0fec28180cd0e1a4afc09241cf84b207d4014872b032a162423d818d033241ec052848107721eec86e82af0f861b0441d87c312ee370c3c486f7081a085c8368651039e1d0400f418d80ba04dc46885b70a421cac0c6857283eb0dfc1c482c083834484176419d829a068a09acce10b29047e79c86951e750016090872507520e3c11f92cf000a09a4113821b27c20e0c14c40058f56044c9678d6f028608fc1c781210e4a0ea402080c5000a31d40ce85e5011e10b4213851d02121162002d2cf018a02f43d581131ade050c11f838f02424eb402083a904d62cd4113821b05320a5c31d800501de07041ba9153023e04d20ced3ad0c7e198c00187190c6618dc7198c0f0206095c09ac6fb02ed044e08992cf0f5608fc1c783a9008215a428f9211086a150c2a28375026a131c17088e2826b0fcc1fa880903ea1322089c51f02260d6c122808f021a043c07782ab243a50ec1fa83ed01ad044e08981352766067400d800d0893035c10e419da43a01049d6816b022604d41d481210e4a35bc2248459038202240ce4449a75a05ac334808f035e172419e88aa8797010c5fb435981124e2a0cec51f02ed044e020921d275a06740b592fb02250676089921d00824eb40b58121026a1c940cd93db092a0db40ce913f251e23f42cc8452826b15a4090872507520d6405a83cb007e36fc01281350232067489f83ed0a3e13121fcc7a917f10f2e28f8359021a03bc087849d0232)) (q (ReplayFast.packedGroup 6 0xc20c8c01f01fe1264837413d8c8a192c0f340c18c720a62053d18b014d02be1748232803f04f40568259000e08940d1848503220abc02e9129003e158c0038225014e33840c980e123161dd486e87c5015e06e432780c1081a523c091830a832701748948007044a0834057884b21ae46320c8c13d000e08940d181910eea33848c64191800e089424280ad04b21dac86e8763220625dc05181b90c7e0e340c8826f268e090402e800701c9064600382250326085c1c5838d0e221dac86e876312ee093439d82b3068e20fa0adc6410d5504f6052939f027a0abc0dc90e704b104f644b80a4826f1b249d39196814b0294010c3b5015a029c09b80e1075a001c1128ce104b20dfc10580210686367c0a584b1135100861bf813d000e0894143805d004206e41dd894f18b60d4c3dd840b055e103486e81db015d04f60038225050e017400b823f1102031406d90fb050a008442e4137800e089412c837f015a017409b8217057206e422c8083055d04de0e48258826b001c11240ad84b2001c0528225015a068a066c233227a10aa057c1f9042d02b61bf8134800f02bc05680070a36125a057c0ad0a0606440038259026e125c157838b015e378c1d1832d0296522c20640af80ba096409b82af0bd6071c2588403015d02b609e80cd00ba02b400384970e6603a414183a302b600940e08643021e1e0c1ba840c827b03340568011055e09643608cd902521032066c05d015a001c0c884970e6603a414183a302b600940e08011055e096409e84cb0d821f0c42a87470ec6028c5d840ad84720cb40c8939304f208a402e800704b204dc1578567071602b40c880cd0bd6071c16880a5077650c43dd82530f0a085a168c13705a20aba13cc137055e01742f581c7015a00a412c86af0c7e09e209bc191000e017409b849685a301742f581c704b209e625e80a4847306446f184b11a9d0706044827883230174003825905b2004415785670716064414185eb01c21c4424b81a307461ccc0ad80e90fae190c1ae8383074a07043b7823905a10b66003847f08750a7e2b884510f2624ec0d942878912001c24041f78a1e3d820d4d0cd002d061603a915c82a301fc16c8179030902ae2468509090d02a60fb80a90156272c4f48337050e0d2c4e240ab93ea277435d88550e8e0e2c2b289ad015607dc0d440a9833e277402e872501520ce41d5843f02a226b414f89c30ec90ce6054838b1332272c2e589e881530174392833913324eac0b589eb0a1e01744e586ef0a3e02a219cc05d0ad21e62192c39f0b190bc634785fb07f50ae61ce833910bd07e6a03801e82bb438c35287a4800f01742f5815d038e1cac00382f1055e02b401483af033212c4052825906fa316c25e83bb0ace06e431f87bb28620ae405186ab09d21fc435783b90c1a07e20aec345015a00a400382f1055e51049cf83af221609640ae83c70f9a0c94107835503f60cea1aac00d10150c962ef80e90f9a0c941aa8159101505760dc8217003e10040ae4021867206e2003c42f00425104003442fa73e510439585b7111502be6bf843680430ebc02e80af0f9a03a421781310cae0564010442f8022510436b872b091616dc29090b8880722cc2064007891614842db8006870f0b2c1c392a086c3043463a837a86970e341a390d303d60d841b291f08277017475680a3276604ec4ee89e913ca15741a5872513ea27dc0af86490d8e13f21a5c05d13ba27949d9813b13d215742178011133215b444889cb029a4ffc4f5816b0dde0654680834a80bf227c201403f81861d4402f8879021e0d5c336803f0b510d9e2b6836706be16a40d94473884e23b42154381996e47dc0b442d18d920b42152c2a501c10bb602c80571ee50b76808868d046107160ea80cf1e9906c62b6892105da0b740e2912701462c1c0d888d1177a2f545fc8be508fa10bc96341b18ada0714977812305da01f416e8bbd17aa2d8c55a864d08e60e0459d811300822f945fc81b116f907160e28ba2836315740d842ed838a2fdc1768ba30e4a227223cca93029a2dba176c1c517ee11e413a8ba30ada4bbc89387250f3202c42d1851f05d911e60e28bf71746073459d437b8d5a0b2c213433b811e3b8a0e2c56d1242067c58381c5156a17ac47b8b3b17f20a8c19d8be50abe1c1a0e2d35d08f22d8c4b8847916c6036c2b68921160e0dec3dc87bb21ae43746278523038a2fe223cc56d12422c1c22f80ef167618145ea433b94b64b14468921908f22fe45b1833b0d8a2ef42b188a08677036c19d946b11421ee42918c5088f311e402f8ab488f323449628ab5160e2ef45fc8b630bd60cec2ba8b3a88cb11b42348eec88c7157c40d445f8ada04c21ffc3ed0a3e02ca17bc34305ed0db61ff8bf6851331c447280d683bb161c1d7917d039605641444149975a0524570864b03ba2f1a0e7c1cf14310b0608182c0869b22441578fd7069a024c16141f983f20db222cc09303710676056819d0449001e36b800702863d2a22ac6590219066e0cd925c80a308fc1d687b500a1114e11c82a5104511461ab927888833f2c2698fc688770d246a744098d320e421fbc60308d21a4c1fb40998b86026464244038806102426b84df1e0910263ad8ee088073c1c78784d51dc910060dc86c904b10ffe3728b8087f7188c41487eb088d) (q (ReplayFast.packedGroup 6 0x18ec05a412d823e043408782110022028409680450376010c34c86971f420c0402b805b1f1a10547c3404383ca050c0618259014206c40cf81ab002207b40ac814923820acc021836d0dde3e62096c211002202840f2812d0402028409e81e50dae0ee47d4839106023cfc02d840f1e8504f60cf81b1050e096443c81ed029104b609e8b6b03aa04b412c8879030504f608686990d2e07147d082dd201a0c0411182cb00b2016c7d9411f821a043c10880110142079409e811f019e1a647d082dd06020b2c02d8ffa8403043434c8fa105ba0c04165805b1e81047e10880111f3a047c5b582d31e35047e016810d014208c41658fc700b602043a7913322ce0ac479b811f1be6106c79a413d828601140dd8259018622ac06782cf1f3a00b409e87810652020402b805900b63dd49578f6e827b17640f3813d0c9a0802167c6990d2e3e84167830100ae0bb47bf82231f190846087810d012e0a54207841b0d5e1aa40e380e706760074a46834904220a4c1dd8100860300b427a877d28f50a5605086310d520674213424b9e4607160bf8fdc81cf012c9f0804e813b10540734011a06a004404e808f038a1ca204ec1e51282050c047810f094206ac02280c3021a2f0404e8c5303f21a1c0f28143035234b405082cb0d4618ec05a8c3d1c36395c9568820813b09640aa86ab05a2040404e8295159500460478011021d06be0ab8234802300440d78729206900460d7808f014207940e280110742048422a41af8496023c050810d035e0e841a483190c62007435482cb084e012c062804e8497071c8b841cf8602075415481ce838b079436b80a1021e004481880cf050207140d783a1078a47040b541c5821a043c69681b503f201140a190610362030c807814f19ee3ddc05a86930c763e5a008c6d70566004403e81c483d7016c1fb40e7a002039c09181eb045206ba0f5c1eb087a1d3c89983cf08363fc44d78fa683d7016c94e40e7a002016c0158081079e106c050805b02461d3c3a691670d02043c0868fcf1fe20e840d7900f1a5e088c1fb8fb9205e1fcc31d924d04ea0bf432c81c903861e740d481b50512092c8c880e7069207ac7d343cf82461ac20a6c14d145d0f1e1be89a88787071c0df43bf89224eba1ddc1c9046608dc36c9154829b054c0a68a04852307940df415989821b5a099c3af02b220f2083c107068212f43d440c792d204cc063426b84d60a421dcc0cf03aa3d1a09ac1351f8a110c7e743a5888e4b6c4d741dd8bd20b8a082c29b041a0412003c1dd000d0d9e1b3800687470ffc00341b18362001a01fc03f000d0e7622f800687330e64003438d8eba001a1c1d303000d01ee03d800686f30de400341cd839a001a1bad301000d0d761ea8006800b0014003435587b6001a089c113000d04860908006834b06940034353a7fe001a1a6c8a3000d0d2e3bf800686670ccc00342e385c6001a19cc8fb000d0ab61568006866f10d4003427b84f6001a198c52f000d0c2e45d800685af0b5c00342d585aa001a147c28f000d0ba61ef800685b3221400342d18d6a001a161d3f1000d081e1038006857316a400342b38b4e001a157cca3000d05560aa8006854b13ac0034287a766001a142d481000d09e6745800684df482400342598f56001a129d2d9000d09368c28006848343bc003423da5a2001a11cd21d000d08962d28006843347940034217a422001a106c585000d07e62cc800683df146400341e58a3e001a0edc569000d07262c38006838f1c9400341bf8b46001a0dec5a1000d06e62ce8006836b166c00341a98ada001a0d1c56b000d027e31b809e833b105c0c9c2cb021906467e782051f99057e95092af053504d67ce8fc51d2633347d740b7800e15ac30680b68167001c0878421083e02ca093c7fb000d03867c58f8f1ef611d477240dd8382109a05ac551096e0f5a041c0070352007c1a48083046a18c402e9208815b4f74003405d80ba001a053c2810b061f62041c0070106017628e800707a606a43d5816b003e27ac1a4816500b9020e00380a507a61eac1cb856d036a38ec14d806f219a06a400f80a71836089c04140a7800e2c2435085a280df01bc982408382ca020a052c7a7000d028628e800680bb1bbc02e408393d605ac37783ce80bb19ac0de8f82809708640034031a196001a014c92b000d007e44b80070f5627dc00387ab138a001c3d590cd13ba158c9d98123259e0cb41ec89f51d5a028c8df88530fba057c9ef89c8800f02940148007003e471a014c0e104b200a409a80310372029402e9129055e23fc3b490d7014d00a60528007003e017401482af047a4b1402581a311aa1032025c031037100a601881b9003e00a409383310d7100c6018801f01b900c60188007003e00a402e80ad0e5a020c1a64031800e0e4c00f805d006202d407580a0806300c4003805d047e02b41d683bf1a9a003a003c00700ba02940208135003e00a40c8805d033a0abc0258ce1090a06fc3ba90dd12ee09620c8c01f014a248c003404b84b2007c1e1802880630ea400f87b280434abc213400781c2007c014821700420abc02e800708a6028c10e4007803e00a410b800703ca012a010c2170042007c15280288043007c010805d225219a424181908043085c010801f00522eb416181ef0e62192c8388bbf1982) (ReplayFast.packedGroup 6 0x27e058800d003600fc047810f01ae027c15b888c816302c404482190176094c199819f01160a5205dc207017623946b987d7021902ee05880890432004404581c1052902c610380bb0e52010a044c0b1011102ee142939f050605b2058d35d01d203b4321828a8113010c10386690d4a31b49ae80e925421f5c32180dc807f07240d4823d007e022405880bb011e0d9c08680ed0fae04c42e9809f0059032e07f9113075a032a026c10d034a1094026816f0856066c0d281270c620d1413741a5885610942f481a5038208920d2c1a5021a081c038842b084a17a40cd85c502d247e4112898d023a4ba426441a5833606940d1820708aa01040b541a5822a09ba0cdc42506620b540e0898c824f05ac6ff811d024d05ce318826e826b17140b482250335013602681bb041a0d2c09a41118c1648e2013c027012b023c74d40279ff601fc0b981a5021e009c04a8007084d02560508223045201fc087810d1f6a182c0e980710146036c02d945d0102038c3a7874d05fa1a048cf816d0fe6101c20281110afe1cdc219823b012a1f9423b866f1651009e0138f5e834b009c7af817300fe10ac7fd81a503a2076c0d18973021d074610c820702d5069600c82fd063a0694114945c834b038c82a8ddf20ad038e02d80e282e7009c7af807f021a043c2dc824a804f009c13f412d8836069411b40e38ea64932013c07f01c6009ca2e802b040201fc05081e51e460b9c09640e382f6402c03f80e3021d05168cf86810c160822071c1731ff63c8c05181e50142016c040874f22ce44cc02281e9005a050c0a2863f18ea196c00f81111a3e348c7f58fa109ba136c2f180e303a20fac2ae873708621fb20f4c2c705d60b9c7d08a4103d2178c2f090a10836422a10fc0d508550856957807b09fd08461cf8b68840b13e49384201845210aa0b1c1631ed9078e023875e80db13c48a24051808a01b40288c8883bf01e48fc4183840a064434c900c81bf0a4c4dc4093956a0df40498ac107ba0794557409387862a64560837f0126282c0d48207003e037c5578a1f03be2a1c09182d681bf2b040498a0b0306078a049d0e71afe2a1c5578619153e19f4538809301be1eea049cd7f155e439c5438619153e19f4538837f1aaa024c54741f3a8d60e7c66240118392004207cc0f9042a11bca45812904ad07b6871911483cf0e249a58bac83c7096411c808f0c6204340e2c387085506c67ab817b1f9506ae220803c833f07043eb419790c21b941b682b51635045608a819f032e22745ae419783562f440cb8115014245c45ea863f03c62f7a0d5c1e5032d067e4f28115033e0b440d4825906a62e5c5538afb061a007a0cfca4b17be35fc0cb81e517a1065e08a81be8307030c1d1411597be060c0e38197033e060c1988bd506fe2f4408a896f07ba2ddc1a68a4a8307067c11c8bdf17a20cfc4b7818328822dda0cfc1c7172d065e5ea8b9717be3074553418397a212ac5534159976a29343818be2829b0d8c16f414991b226b209ec08f02dd04d61df8126800f035420d800681ab079463a407781ae50cc8bb400783ca001a024c3430469001e050802d00ee01241fe82250186113c06c800702d60d0c11a820b08a9001e0e4800706d604340e1879d06be035418382f880ef16c40f98c2f04660d0c03b816b0bd64552099cc75084d04be0e383390d5e0d84087411f98da4dec375410b8fb20edc14040e780f6450c03c832a815727b43b1876921ae02ac5be918d156902ae05587a3155d03964c489e88097012c01e4089821e042c1208279011203a41ab82b880732f6c5e68039148e20d43fc812e81a70db401e40b593ba279423e89f48123024423c85ab029a22cc25e8be28123054c184814f13f627b44598aae80d325a4069824080970f9c7ab401f836227aa009c71b1ed900461d781330395002e0098097003e03f4005828d031e26e412c810300d200441178265027e00b40bb4011803e03f400980971372040c0348c5704b2063c146800b01460e3c114804b027e05dc05081f502ee1bbc0fe803d07a20044318863f19f20242034c34727d5012e306861c803f35bc03480050752004c11f8e710c1a18bc07b82fb23664a3400f91e3259e08a495384b32225004e1c78013224608fc13b8269043e446c1f04013871e03f414680e5021e004c115826a808707240de402d811e0046086810f0422004405081e5005a012c0a180450376065c0d480c3016a033c02140b581ce1a643458c211d6a02d475940e79d5e30c43468ebf016a3af2025c011042200b402580a103ca04f40ea8e8080973a6c34c8e92805b084400880a103ca00b41ac812d023e012c20d82292846092c12c86990269012e0f280a1005a0d64096811f021a0844008804b0292039c2134149802202840f2840f05960b8409ac1d50dae0ee406784091e7d012e0868879027a012c16582e0825b0434087814304b2030ca1181fb063e012a08fc02d0422004405081e51e3605fc7e18229032204f40ea402d8422004405081e5025a3e7408f802d027a075478d402d8bba00b408680a104620b2c7e3805b01021d3c899916703ce19341f4819108363f1208fc12d023e04340878211014207940a18045035606ec0618043029205e47e48fc31fa606441118807026905260f280a103761b5c7bc40b583f2)))) (q (q (ReplayFast.packedGroup 6 0x11400e810d012e001c0068ea11d0e1a641098e95006a01d40808025022e00e4106837904720d2c06b814305ce30aa01cc075001a059c9509145125a0f2a01ac08f000200b474382131d2a001c00e8ea10d32043c0868097066e06fc006842b1d320e34114806509aa3a3c1fb825108721a8c8c480df01fe0f2c58186b7183500b6047801d021e043400081bf001a16e404f807100321ac401681811d2200e40e08035009a10ac74c846903ba019c751816b035a462417e803d09a6044201cc08f0002027c087810d0b721ac40168181003a09ec19b803b06ea3a5c1c184a5177500d60478001013e043c08685b90d6200b40c0800d040a00f420886fd1d3d00b6047810d021e025c006818f0002006403885b9003a001c13d8cab1d023c6420480591e3e0c040e08f170bee0b8c0b581350402263c918834303f50076047810f021a00048058e9b02f606047af85b91e45001e04780011f9604340878e93036206042dc8f1a8003000400e807d007e001c7498fcd083a105c7e28fc70762124c76481031dd1001e00e803f000201f401681e50112001c74f8085083a105c1ce8fef1ffe110c2ed84470fd244cc1f480351d9e040c779846b00c2045401c403f804e105c74d40078112174400e808f021a043c01f80430092103c00393951d323a1c7448e91165605144124089800201f400e900f1d42409420e84171fe240041d884751da2040c77a407d8306093a00ec00100fe00fc2078027003a060c1228190803b01fc05080490022000403f810d021e025c006804301be00fc2078027000e0f8c051802d03ca028408a812f0dde00f40c483f9003a0e149b982e705fe11141e8846701550126000810d021e025c006804301be01240164043821e0004006803f000e103c0868097005a028417086a9008626e410580a10021010e013800d1d1201241e58f5d1eae0fdc7b3403f821a043c04b8001005a028400684271cea06740b3914502020b8401e890506d9000621084150836009c01f8001008e010c7e7902f03d64002023c0271fd23f140f58ff2808710241b983908003009c7508e991d2e3a4c01d8ea30d160fdc2ed846904c20004573403f884204340878097082a009c20d800d01be00fc0218ea11d323a5c7488e930bb61a6422383a50fd21f9c74791330d020fa41f2812b1d0216e41148e87099e3a52021c421021a043c04b800d01be00fc20a80270836028402180471fd23f147d8805b0d32111c3f38681028a49348288f5a808f04340878097001a037c20485db06063eba021c421021e043420d8415008500fe20a80270842043c086841b014200ec01f80439fe23ee4800809d005e019c79480810b721d340a28f64807f009c2218fe91f8a016c1808f9f008e08a47ec817902fe3d6c0dd8f1e80773a842218e9680231bbc069400f801a08d4057832d06860f2c07c400d801a003c00883790bd60cc4377803b076a00fc07f81fd007a099c0cb82a71fa100fe0068379001e0044377803d008600342f5800f002200eca288379007e0f443d48567043a028c6214043801a00ec1bc800f00221bbc01f85eb0662010c01e807d018a02cc997407da8a20f4459d8b07054602fc5f24043801a0abc01d82d506f2003c00885eb0d461a84016808f077a08749ae80a301da2cec5838b5703c203ea01dc00d06f2003c00886ef0076062401e403b801a0de400780110dde0b6403e80d2801f022c190400d811e003c03e8285007e0cc408782b3001a0f0c04f89e7068e07540678f2c801b003c142800d007e02840da83cd23220d14144400f801a010c05081b5011e0434087800f0022070405e803b0cd218c41bd403b8086023c087800f0022011c086803b0b7200b417b8043005a003c006853b03320cc42f581b5011e043c08680e90076070c2dc8011008e02f4044877905ca03d2044c35b04924d0c04c8e06801f003402181b5011e0434087803b0b72070c07680e9014214ec01f85eb06620664144816d023602240168393001e02ec12d80ff26a24c9405840bb8d5618f40ad408984be48a201dc00d008606d4047810f021a0cc401d9171011218c4099403b86160ebc01d83490086028400681b5011e0434076810f007e17ac19880ff02c60d4417387a5118602c68aa81fd1fae09f481c403b86160ebc0068043036a023c08680ed021e00fc2f58331180604b4213803b0c26050c9f583508113023c050840f082a0dea021c03f066202c4021826f011e066c08781770de2050c1a8808927d5010e02180b18f9a0044a20808b065d010e0e4826f001a14dc01f85eb0086090c0448384813f0434160810e81130d240478631043a321c086803305dd010e137803f0662239406c813d18e223941a48019011e18c410e8c8701ad003610c809f005a022410c809f005a18fc01f83310286010c10385eb0036003400880b1038e0b141a481650176197c1fe86ef007a3f6478e8fdd07a2041c0948158817700fc22440b18432081c0068011013e00b401f833100860d94377833102861ca403e81d5019e0db47a7409f808600fc0e481990162006c00682bb011e043c06b8393013e02ec39483ab1bc60acc87c8cf30cea4a1c9fb8b348177027c058800d003600fc047810f01ae010c1038331017631d40f186a5084e4abc00e40bb83922cd487c83631119) (ReplayFast.packedGroup 6 0x45421c802908da3b7c778817b1cfd00ae00080b50053402c7af817b1d35006e000820d039205ac0ba831506220c6418e801b005600a40f284250bd218c4000802b041a27ac05a83c1005a00be065829a805b00040e4889e80530724106816b062a0c4418e801b005200ae106861101cd006e00d81e507da00aa00dc1e50002072410685c502960cb42bb8535085601e432391f9003601a44e88985078e2662015c20d039214d429f84c703be10a2013c001041a072417a4025800208340e485350b8a4c2c035801b00d10086238846501e63bda00fc001030a01d420791dd08b900760008984803300044e8400f80022614006c00108de27a2003c001136a0a9c4e64005811a021c012400393d200060008007003a003c13a800500060034047810d1d363a8c74f8cc71d3211a41fb817100ca3a449658e86800300140008019011e20cc00f400780021884003808f003f043c10f8426800f00140018019000e025200cc06f0325001e00292af0c42003c000829b00ea03ac00c840f082607c4003803280330014957800f0536069c01e815f0bf2007434d80030002023c7488ea31d2e175431182f1104a10f4340801900c63a1a00ec003011e3a4a007c08f00060004086810f1d263a6c007807500a63a641fb8ea304e6087c73a401188d23d9c26a901c801f0034086854b021d002e99283c8800b0004050833904720014352808f03e10016050820d069608e4000800d000a023c0868007028205da002c0a100020de4334800504dd000e000800d00fe04340878097001e008401685e5000608340508379067208e41a5817703c61a941a88141252a057488a4003805a003c03f810d000200346638027000603bc139800b022a1a94148801d02820964164801f023e00f4008900309be3d9a008c02d00fe0434663800f001600043528291000603bc1398115004e06fc00e800d02820964164811f003e012c08780d5008e00bc010846928c63eca005c02d00fe043400180ef0042003c6638f71001600b403f810d198e000400180ef04e6043c00880d5008e00bc0f28021001e003480181f51ece3eec0a080e302a6007a005c027001a080c0058f5680230004016807f021a000c07782730042003c6638f71004e00340d884390406002e1fb8f5c800700b403f810d00020084007810f012e003408080030022002ca1d81770382115c63a8139106648ec06b400b821a00340878097020200ac08780d50bca026c31a800a805707941d685e524620a641b482470656199c30786eb0186127412e84ba802318c40164003800201fc016810f001e00d406a80030c62000403f810d005a331c013800f005618d4008402b805a01fc00085e5021e026c00540118022011c1f7802f0e2a1db2005c02b0cc5000e000802d00fe0434010800d021e025c080800b0dde000a005c5e5001a04840e6800b0752446406088a680070cb401e8001001e00b401a807f021a003408780970202008404d80a306920e74114800303120f444f681a10246058a001c5e50c5203dc318863f000607e40da8551007212740ec8668807318a431885e50232126c0ab834f109e18d49aa8298806b01fc086800d021e025c080943b18ea044c226834902a100b6010800f00fe043c0868097000200b4215842d00ea31d4019c44d015d00b6010800f00fe043c08680970002003405080d51cea109c0809145005a0eb41958369021100b603f810d001a043c04b800101aa39d408080a1084e06748a2803d254216ec2de814703ca008406d863f002208cc05781af039a09941ce832d03120f4404881e703e6024a010c07f021e00040168033014203540104033821e10ac2168033255e17bc171402d801e00b41118150805b000403f810f021a025c00680df001e035420a8223004e011c1f7802f0e2a3d740bc8fda803b01fc0fa84690889003e03f810f021a025c000800d031e001c050816b041601fc0868071001a000400380a102d204740878097031e05ac1d6804103ca140c04d863f000600640d180c3003a0a641b8855103f200b40a386ad001d00b603f86310002001c2f28019021e026c086800d0142025c0c7816b075a007414c824701aa00ae1478664803b043c06a80a1033a109c34f80b68033043c00380d50142043404b800d031e16e400c819d060a109a00cc00d02d60eb42e28299222a0d6c0568076800f04340878097001a063c2dc81bf000e0de411c816f18ea006421686a5060a07b43344007837e04340878097001a063c03885b9287605ac22b8041075a05bc00c8729035a445435281c480030004047810d021e00b474e800700ae01647b08fb70b7200640b74007805a0004003801d011e3a7480d84091fda0704087810d012e00341808fa30bee0b8c01a85b9031e05ac792827505fa00ac105808118323eda01ac08f000205dc01680011ec2001c00e808f1d3a406c2048fed038217dc1718699021e043404b800d02a2086c10082e700ea059c98281fb020248c41e5402d811e001c000802d006a05ec0a88f65007210ac7ae822900b60c047a94039805a023c01a817b000e00747b284091eb61a640008177021e043404b800d00ea10440808f6304ea174401c92af25423d542fc92bb0c0d00e6022820d06f208e41a580d702864dcc6154035811e043c000802d02ee)) (q (ReplayFast.packedGroup 6 0xcfc0f2800d08c627a2007c00113a20de400089f7000227ac00889e9001e261414390cd0246075c4d64011800a085a007c38b07b9002e22580038002000c4e58001001a0ba4008800b001e1f8c4bd400f8016003c00880011332261410889e88017001400782e9001a002c1524011800a0034174800f035206e4005c00113a2266419f839f183a002c0f789ea801f0014000800d288227ac007834d138a287c10b89e8801f0014000944113d6143c17489d1067e0ebc0e5814b042e003a006c00113ed000e00280010006071c12681bd03b6279c0aa853d03520d1c156835501a1000e000800500320cd400189eb02a61b9400881b903ca0032008c50f0352076c00740038472006419a839b014a000c459801c801b00040a9839b000600dc4fb400b800203944fb4009868a315c3349084800b000400489f50002001410682e9004500260048fd70002002410689eb03f20fc2004c001041a27ac002800903f227dc011939f0a1e2714805833d0d361a6409b40098002001400483a70016460c4d6400b8002001400483a713ca07244cc820d0e7a26ec4818345041605d40a68296801300040e48999041a05844f5400580022744000800d0016004410689eb029e0014a0487770ece0cfc0c5800900fe082c24f400d8002004410689eb029e00140e4801280170004008820d13d6053c00281c9001a002c009c16b0dde004c19f8f5880272dcc1a0890c801b000400281c901fa03fc44f800d06de3bda006c33f0011002e106800b231248ec0008011041a27ac0a7857713a227d419289ac801700041d68005041a07241058327120a4b3419185c502ea0a8415f8881222201ac0fd822e801300040e480fd113e3baa002c0010016140c0028009065a08344f589d1002200044c2814f0019004600081c91331002e004801104de18c4009861b0015004e1378631002200241068c652286104c03c802480230004009842b084a17a43188125039208344f5801102d605d418e802f019600f413185c680230004009842b0c620042009c001001208344f58013002a0af4377820f226e0d0c4e18054802b18c410681c902d60c7400a4013800207240028009041a27ac009816b02ea0c74985822d068606ac00d889f1905006e44081cf0a1e3c92009c001002308344f582bd14264624000820d13d607242878ffd1ec200440a78aa6800b00040048005002618c400d81c90a6a007c4a28969006231d4132802104aa11cc0fc80870832017418740218c62083429a807b0466105c04384230832063200fc00900260014318801b003e07e43508631022a0834010807b020a0d0c0c68423009e51a200fc013037e0024002863100361ab47eb801f2012405c81684751df5007e106807b082e4c144c7823302c60b9c4a0401b8002072429a91b3251a207c63a8e7880270004002800904de07e400d818722ae150433480c9065a08340e4801302d605d418a834320c202b41bb835b053a267c01440138002001413781f90036061c106891d0dd6455c33489eb03923db481c820303f23db40e48535007a05f4009820b003e442200dc001219a02d480b4005800a0724106816b06860024002801b0a6a08340e485c5108e05ac18c854120c225a4013845b037e4a4420d8dae8053000436b820d13d60724085903c80370024002820d039205ac18e81f904de18c400ac343031900162a08535002a116c23080b9003607e40008009041a27ac0e485350a7e00942098087000a10641a486d725ce048c0538054804b000410689eb004a053c0fb402582ee4f0c0e48aaf0a123d8480f817d06860a0200dc015000214d42a0845b037e1074004820d13d607247b68163029e4f0c0be8343050240f200ac001002a002410689eb039214fc00d8343004a07e413786310d5200a41ad879309d24af435b821500bd00a6000820d039215142a18535036609e44a0805102ce00aa012c001041a27ac0e491711eda02d436b814f050242ba00dc001002a08344f581c90a7e1bbc1a482d7072a0bac16d82e704f2326c0be801b0002083437789eb1eda07e4394863102ce0bcc0ca80e0803700040e48545010e39bc60d83b319e6055c06681f91ed900560008009039214d407e91b3251a207c8ee80970de601cc0348083072e0b9c60d4009800208344f585410a6a00240f28221002a18c404382270036318c0b386a90052009406388d1069200b49118148805b000410681c9053e00ae27492bd00bd00a60008015001218c400d81e5041a021c0b386a90a82318c113853f13d600a415e86ef25f24af41a1835d09d203c400b81488053000410681c9070209b40a4401b8002002400a811503ca08340e4853f003605d49858383082606fc3508020803700040048015010e04540f28221041a27ac0e481bf0d42006c15e80210dde0c5c72880fc8037083429a853f08260e648a184c50b7a0bac0ff401583ca09ba004c1e5000200240b9801b041a0724215842d00f60fd41f98177007a130c01486b7002a03f403a92a1125a0aac4044015800200f410689eb0392005444f8ef109ae3b7a014c001041a065200ac07b0a7e4424166827104dd00260b9801b041a15142a185410a6a14fc377820f06360c5c189842b085a01b430d81a7002a00241f6924f06ba00ac1a1813f0a8600a40db8c128053) (q (ReplayFast.packedGroup 2 0x400789dd13ea001c006895510ae1d243df40078002000c4fa82a9135a004400783b513ba003439486490026001c363800a800f000c000800f13ea005c00340138002272c0018001001e27d44ee800d12d62552007c0050586079400089f70002003c4d690cd003a00046bf89e8801f003c001800113ea) (ReplayFast.packedGroup 1 0x1410b8001000e27dc007800302764e7c054898480070004001800713ee003c4ee89f50c9227a436389c50dae0cf446a80091395001e00089d10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33976 : (runProg 6 (evenMask 217) (s33976,get4 s33976 0) p33976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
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
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h60 h63 h64 h76 h80 h84 h88 h100 h103 h104 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33976 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R (R Z7456 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z954,(R Z5065 u103 103),Z954,Z954⟩,⟨Z1783,(R (R (R Z5871 u63 63) u126 126) u127 127),Z1783,Z1783⟩,⟨(R u49 Z2579 49),Z6556,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R (R Z4042 u8 8) u126 126),(R (R Z7711 u64 64) u104 104),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1160,(R Z5239 u103 103),Z1160,Z1160⟩,⟨Z2044,(R (R Z6110 u16 16) u80 80),Z2044,Z2044⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6749 u16 16) u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),Z4443,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1369,(R (R Z5493 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2241,Z6287,Z2241,Z2241⟩,⟨(R u60 Z3066 60),(R Z7111 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4764 u8 8),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1505 29),(R (R Z5704 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),Z6428,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3495,Z7346,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3771,(R (R Z7472 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u84 Z1023 84),Z5111,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u100 Z1864 100),(R Z5984 u88 88),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2628,Z6592,Z2628,Z2628⟩⟩,⟨⟨Z244,Z4164,(R Z7805 u104 104),Z244⟩,⟨Z1200,(R Z5285 u103 103),Z1200,Z1200⟩,⟨Z2144,Z6162,Z2144,Z2144⟩,⟨Z2868,(R (R Z6788 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z455,(R Z4590 u103 103),Z455,Z455⟩,⟨Z1407,Z5537,Z1407,Z1407⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R (R Z6318 u16 16) u80 80) u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3182 u64 64),(R (R Z7193 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4804 u8 8),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1564 29),Z5739,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6460 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3546,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,Z7497,(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),(R Z5163 u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1931,Z6016,Z1931,Z1931⟩,⟨Z2742,(R Z6624 u104 104),Z2742,Z2742⟩⟩,⟨⟨Z287,Z4314,(R Z7839 u64 64),Z287⟩,⟨(R u93 Z1293 93),(R (R (R Z5312 u63 63) u126 126) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2178,Z6206,Z2178,Z2178⟩,⟨Z2946,Z6863,Z2946,Z2946⟩⟩,⟨⟨(R Z507 u76 76),(R Z4627 u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1440,(R (R Z5583 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u109 Z2319 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3331,(R Z7257 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R Z748 u16 16),(R Z4834 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5809 u126 126),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6488 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3618,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3992 u8 8),(R (R Z7662 u88 88) u104 104),(R u1 Z101 1)⟩,⟨Z1138,(R Z5188 u126 126),Z1138,Z1138⟩,⟨(R Z1974 u104 104),Z6062,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2776,Z6666,Z2776,Z2776⟩⟩,⟨⟨Z320,(R (R Z4368 u63 63) u127 127),Z320,Z320⟩,⟨Z1343,Z5460,Z1343,Z1343⟩,⟨Z2211,(R Z6248 u88 88),Z2211,Z2211⟩,⟨(R u60 Z3007 60),Z7059,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z556,(R (R Z4692 u63 63) u127 127),Z556,Z556⟩,⟨(R u93 Z1489 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),Z6392,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3384,(R (R Z7300 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z883,(R (R Z4879 u8 8) u103 103),Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5839,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),Z6524,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3680,(R (R Z7439 u16 16) u80 80),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3738,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨(R Z960 u20 20),(R Z5071 u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u100 Z1799 100),Z5935,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2590 49),Z6564,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 Z179 84),(R (R (R Z4048 u8 8) u63 63) u127 127),(R Z7732 u64 64),(R u84 Z179 84)⟩,⟨Z1170,Z5247,Z1170,Z1170⟩,⟨(R (R Z2055 u8 8) u36 36),Z6126,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2841,Z6766,Z2841,Z2841⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4467 u63 63) u127 127),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1381,Z5499,Z1381,Z1381⟩,⟨(R u12 Z2246 12),(R (R Z6298 u16 16) u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7145 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u12 Z589 12),(R Z4770 u8 8),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u29 Z1509 29),(R Z5723 u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),Z6436,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3501,Z7364,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3795,(R (R Z7476 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u84 Z1030 84),Z5122,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u100 Z1868 100),Z5992,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u100 (R u84 Z2664 84) 100),(R Z6602 u104 104),(R u100 (R u84 Z2664 84) 100),(R u100 (R u84 Z2664 84) 100)⟩⟩,⟨⟨Z265,(R Z4182 u126 126),(R Z7812 u104 104),Z265⟩,⟨Z1216,Z5292,Z1216,Z1216⟩,⟨Z2156,(R (R Z6174 u16 16) u80 80),Z2156,Z2156⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z472 12),Z4599,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1411,(R Z5551 u103 103),Z1411,Z1411⟩,⟨(R u45 Z2302 45),(R (R Z6322 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7197 u16 16) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z696,(R Z4809 u8 8),Z696,Z696⟩,⟨(R u93 Z1581 93),(R Z5748 u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2491 49),(R Z6468 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3564,(R (R Z7408 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,Z7532,(R u65 Z68 65)⟩,⟨Z1091,(R (R Z5170 u103 103) u126 126),Z1091,Z1091⟩,⟨Z1943,(R Z6026 u64 64),Z1943,Z1943⟩,⟨Z2748,Z6636,Z2748,Z2748⟩⟩,⟨⟨Z291,Z4325,Z291,Z291⟩,⟨Z1310,Z5432,Z1310,Z1310⟩,⟨Z2185,Z6214,Z2185,Z2185⟩,⟨(R u60 Z2959 60),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z511 u76 76),(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5596 u126 126),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2323 109),(R Z6356 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3339,Z7272,Z3339,Z3339⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4841 u8 8) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1654 u88 88),(R (R (R Z5816 u63 63) u126 126) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2518 113),Z6498,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3633,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4006 u8 8),(R Z7673 u88 88),(R u65 Z115 65)⟩,⟨(R Z1142 u88 88),Z5211,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1983,Z6074,Z1983,Z1983⟩,⟨(R Z2784 u126 126),Z6676,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z328,(R Z4390 u103 103),Z328,Z328⟩,⟨Z1348,Z5474,Z1348,Z1348⟩,⟨Z2222,Z6258,Z2222,Z2222⟩,⟨Z3045,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R Z560 u76 76),(R Z4714 u126 126),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1493 93),(R Z5648 u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),(R Z6404 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3451,(R (R Z7304 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R Z907 u20 20),(R (R (R Z4888 u8 8) u63 63) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1735 u36 36),(R Z5845 u126 126),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2551 113),(R Z6532 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3690,(R (R Z7444 u16 16) u80 80),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u65 Z23 65)⟩,⟨(R u84 Z970 84),Z5091,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u100 Z1847 100),Z5962,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2604 113),(R Z6572 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4136,Z7780,(R u1 Z195 1)⟩,⟨Z1191,Z5261,Z1191,Z1191⟩,⟨(R u109 Z2110 109),Z6134,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2847,(R (R Z6780 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z406,(R (R Z4512 u63 63) u127 127),Z406,Z406⟩,⟨Z1389,(R (R Z5505 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u60 Z2254 60),(R (R Z6306 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7157 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4776 u8 8) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1529 93),(R Z5727 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6444,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3527,Z7377,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R (R Z7480 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z5136 u126 126),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u45 Z1880 45),(R Z6000 u104 104),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u100 (R u84 Z2673 84) 100),(R Z6609 u104 104),(R u100 (R u84 Z2673 84) 100),(R u100 (R u84 Z2673 84) 100)⟩⟩,⟨⟨Z275,(R (R Z4188 u63 63) u127 127),Z7821,Z275⟩,⟨(R (R Z1226 u8 8) u20 20),Z5299,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2160,Z6184,Z2160,Z2160⟩,⟨(R u49 Z2901 49),(R Z6822 u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z491,Z4606,Z491,Z491⟩,⟨(R u60 Z1417 60),(R (R Z5564 u103 103) u126 126),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2306 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4817 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5794 u103 103) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),(R Z6476 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3591,(R (R Z7413 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z87,Z3876,Z7581,Z87⟩,⟨Z1108,Z5174,Z1108,Z1108⟩,⟨Z1960,Z6038,Z1960,Z1960⟩,⟨Z2754,Z6646,Z2754,Z2754⟩⟩,⟨⟨Z295,(R Z4338 u103 103),Z295,Z295⟩,⟨Z1323,Z5439,Z1323,Z1323⟩,⟨Z2189,Z6224,Z2189,Z2189⟩,⟨Z2992,(R (R Z6941 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u12 Z521 12),Z4656,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1471 29),(R Z5606 u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2328 109),Z6368,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3353,(R Z7291 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4858 u8 8) u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1659,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1659,Z1659⟩,⟨(R u49 Z2523 49),Z6506,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3642,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4018 u8 8) u103 103),(R (R Z7681 u64 64) u88 88),(R u65 Z125 65)⟩,⟨Z1146,(R (R Z5221 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1996,Z6086,Z1996,Z1996⟩,⟨Z2797,Z6690,Z2797,Z2797⟩⟩,⟨⟨Z334,(R Z4414 u126 126),Z334,Z334⟩,⟨Z1354,(R (R Z5480 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2229,Z6268,Z2229,Z2229⟩,⟨(R Z3049 u124 124),(R (R Z7075 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z564,(R (R (R Z4730 u63 63) u126 126) u127 127),Z564,Z564⟩,⟨(R u93 Z1497 93),Z5658,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2362 109),Z6412,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3458,Z7323,Z3458,Z3458⟩⟩,⟨⟨(R u84 Z923 84),(R (R (R Z4897 u8 8) u63 63) u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u100 Z1751 100),(R (R (R Z5852 u63 63) u126 126) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2555 113),(R Z6540 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3704,(R (R Z7448 u16 16) u80 80),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R (R Z7468 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z988,(R (R Z5101 u63 63) u127 127),Z988,Z988⟩,⟨(R u100 Z1854 100),Z5974,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2614 113),Z6582,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4154,(R Z7801 u104 104),(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),(R (R Z5267 u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),Z6150,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2856,(R (R Z6784 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z441 65),Z4531,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,Z5526,Z1394,Z1394⟩,⟨Z2269,(R (R Z6313 u16 16) u80 80),Z2269,Z2269⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7189 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4783 u8 8) u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,Z5733,Z1553,Z1553⟩,⟨Z2467,(R Z6452 u88 88),Z2467,Z2467⟩,⟨Z3540,Z7395,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),Z5142,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),Z6008,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2714 113),(R Z6616 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z282,(R Z4246 u126 126),(R Z7831 u64 64),Z282⟩,⟨(R u93 Z1281 93),(R Z5305 u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2174,Z6194,Z2174,Z2174⟩,⟨(R u113 Z2933 113),Z6849,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z503,(R (R Z4618 u63 63) u127 127),Z503,Z503⟩,⟨(R u12 Z1425 12),(R (R Z5571 u63 63) u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2315 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3320,(R Z7232 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z724,(R Z4822 u8 8),Z724,Z724⟩,⟨(R Z1628 u64 64),(R Z5800 u126 126),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2510 113),(R Z6481 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3614,(R (R Z7418 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,Z7616,(R u1 Z91 1)⟩,⟨Z1119,(R Z5181 u126 126),Z1119,Z1119⟩,⟨Z1970,Z6050,Z1970,Z1970⟩,⟨Z2764,Z6658,Z2764,Z2764⟩⟩,⟨⟨Z299,(R Z4362 u126 126),Z299,Z299⟩,⟨Z1335,(R Z5452 u126 126),Z1335,Z1335⟩,⟨Z2203,Z6238,Z2203,Z2203⟩,⟨(R Z2996 u124 124),Z6956,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z550,(R (R Z4671 u63 63) u127 127),Z550,Z550⟩,⟨(R u93 Z1485 93),(R Z5623 u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z6384,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3372,(R (R Z7296 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4872 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),Z6516,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3651,(R (R Z7434 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4032 u8 8),(R (R Z7686 u64 64) u88 88),(R u65 Z129 65)⟩,⟨Z1152,Z5228,Z1152,Z1152⟩,⟨Z2003,Z6094,Z2003,Z2003⟩,⟨Z2820,Z6702,Z2820,Z2820⟩⟩,⟨⟨(R Z348 u103 103),Z4422,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1358,(R (R Z5486 u103 103) u126 126),Z1358,Z1358⟩,⟨Z2235,Z6278,Z2235,Z2235⟩,⟨(R u60 Z3055 60),(R (R Z7080 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4755 u8 8),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1501 29),(R Z5691 u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),(R Z6420 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3465,(R Z7340 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z927,Z5058,Z927,Z927⟩,⟨Z1755,(R (R (R Z5862 u63 63) u126 126) u127 127),Z1755,Z1755⟩,⟨Z2575,Z6548,Z2575,Z2575⟩,⟨Z3715,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R (R Z7457 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z957 u20 20),Z5066,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1787 u36 36),Z5899,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2587 49),Z6558,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z4044 u8 8) u126 126),Z7716,(R u84 Z173 84)⟩,⟨Z1165,Z5240,Z1165,Z1165⟩,⟨(R Z2051 u36 36),Z6114,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6757,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z380,Z4454,Z380,Z380⟩,⟨Z1370,Z5495,Z1370,Z1370⟩,⟨Z2242,Z6288,Z2242,Z2242⟩,⟨(R u60 Z3067 60),(R Z7137 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4766 u8 8) u126 126),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1506 29),(R (R (R Z5707 u63 63) u126 126) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2397 45),Z6430,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3496,Z7351,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨(R u84 Z1024 84),(R Z5113 u126 126),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5986,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R (R Z2651 u20 20) u36 36),Z6594,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨Z247,Z4167,(R (R Z7807 u64 64) u104 104),Z247⟩,⟨Z1203,(R Z5286 u103 103),Z1203,Z1203⟩,⟨Z2150,Z6164,Z2150,Z2150⟩,⟨Z2871,(R (R Z6789 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z459,(R Z4592 u103 103),Z459,Z459⟩,⟨Z1408,Z5538,Z1408,Z1408⟩,⟨(R u45 Z2297 45),(R (R (R Z6319 u16 16) u80 80) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3183,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4805 u8 8) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5742 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6462 u88 88) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3547,(R (R Z7404 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R Z7500 u64 64),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),(R (R Z5164 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,Z6020,Z1936,Z1936⟩,⟨Z2743,Z6630,Z2743,Z2743⟩⟩,⟨⟨Z288,Z4316,(R Z7841 u64 64),Z288⟩,⟨(R u93 Z1299 93),Z5420,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2182,Z6208,Z2182,Z2182⟩,⟨(R u60 Z2947 60),Z6867,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4628 u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u84 Z1441 84),(R (R (R Z5586 u63 63) u126 126) u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2320 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3333,Z7262,Z3333,Z3333⟩⟩,⟨⟨Z767,(R (R Z4836 u8 8) u126 126),Z767,Z767⟩,⟨Z1639,(R (R Z5810 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u113 Z2515 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3619,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3994 u8 8),(R (R Z7663 u88 88) u104 104),(R u1 Z102 1)⟩,⟨Z1139,(R (R Z5189 u63 63) u127 127),Z1139,Z1139⟩,⟨Z1975,Z6066,Z1975,Z1975⟩,⟨(R Z2781 u126 126),Z6668,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z321 u8 8),Z4370,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1344,(R Z5462 u126 126),Z1344,Z1344⟩,⟨Z2212,Z6252,Z2212,Z2212⟩,⟨(R u60 Z3008 60),Z7061,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z557,(R Z4702 u126 126),Z557,Z557⟩,⟨(R u93 Z1490 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z6394,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3385,(R (R Z7301 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z904 u20 20),(R (R (R Z4881 u8 8) u103 103) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1712,(R Z5841 u126 126),Z1712,Z1712⟩,⟨(R u49 Z2532 49),Z6526,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3682,(R (R Z7440 u16 16) u80 80),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u65 Z20 65)⟩,⟨(R u84 Z967 84),(R (R Z5072 u63 63) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u100 Z1800 100),Z5939,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2591 49),(R Z6566 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u100 Z180 100),Z4130,(R Z7745 u104 104),(R u100 Z180 100)⟩,⟨Z1172,Z5252,Z1172,Z1172⟩,⟨(R (R Z2056 u8 8) u36 36),Z6128,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2843,Z6770,Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4468 u63 63) u127 127),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1383,(R Z5501 u126 126),Z1383,Z1383⟩,⟨(R u60 Z2248 60),(R (R Z6300 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7150 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4772 u8 8),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z5724 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,Z6438,Z2435,Z2435⟩,⟨Z3505,Z7368,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R (R Z7477 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u84 Z1031 84),(R (R Z5126 u63 63) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5994,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u100 Z2666 100),(R Z6604 u104 104),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z267,(R Z4184 u126 126),(R Z7813 u104 104),Z267⟩,⟨(R (R Z1222 u8 8) u20 20),Z5294,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2157,(R (R Z6176 u16 16) u80 80),Z2157,Z2157⟩,⟨(R (R Z2890 u88 88) u104 104),Z6799,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z474 12),Z4600,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1412,Z5555,Z1412,Z1412⟩,⟨(R u45 Z2303 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7198 u16 16) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z714,(R (R Z4811 u8 8) u126 126),Z714,Z714⟩,⟨(R u93 Z1582 93),(R (R Z5749 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2495 49),(R Z6470 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3566,(R (R Z7409 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,Z7546,(R u65 Z69 65)⟩,⟨Z1095,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1095,Z1095⟩,⟨Z1948,(R Z6028 u64 64),Z1948,Z1948⟩,⟨Z2749,Z6638,Z2749,Z2749⟩⟩,⟨⟨Z292,Z4327,Z292,Z292⟩,⟨Z1311,Z5434,Z1311,Z1311⟩,⟨Z2186,Z6216,Z2186,Z2186⟩,⟨(R u60 Z2962 60),(R (R Z6936 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z512,(R (R (R Z4648 u63 63) u103 103) u127 127),Z512,Z512⟩,⟨(R u29 Z1468 29),(R (R Z5597 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z6358,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3341,Z7275,Z3341,Z3341⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4848 u8 8) u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5817 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),Z6500,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3635,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4013 u8 8),(R Z7674 u88 88),(R u65 Z116 65)⟩,⟨(R Z1143 u88 88),(R Z5214 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1984,Z6078,Z1984,Z1984⟩,⟨(R Z2785 u126 126),Z6678,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z329,(R Z4392 u103 103),Z329,Z329⟩,⟨Z1349,Z5476,Z1349,Z1349⟩,⟨Z2223,Z6260,Z2223,Z2223⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7071 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4716 u126 126),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1494 93),(R (R Z5649 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z6406,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3452,(R (R Z7305 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u84 Z920 84),(R (R (R Z4893 u8 8) u63 63) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1736 u36 36),(R (R Z5846 u63 63) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2552 113),Z6534,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3691,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z24 65)⟩,⟨(R u84 Z972 84),Z5093,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u100 Z1848 100),Z5964,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2605 113),Z6576,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4138,(R Z7781 u64 64),(R u1 Z201 1)⟩,⟨Z1193,Z5262,Z1193,Z1193⟩,⟨(R u109 Z2115 109),(R Z6138 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2850,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z408 1),Z4519,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1390,(R (R (R Z5508 u63 63) u126 126) u127 127),Z1390,Z1390⟩,⟨(R u12 Z2255 12),(R (R Z6309 u16 16) u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7173 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4777 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),(R Z5728 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6446 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3531,Z7381,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R (R Z7481 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5137 u63 63) u127 127),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u45 Z1886 45),Z6002,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2682 49),(R Z6610 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z276,Z4194,Z7828,Z276⟩,⟨Z1254,(R Z5301 u126 126),Z1254,Z1254⟩,⟨Z2161,(R Z6186 u88 88),Z2161,Z2161⟩,⟨(R u113 Z2921 113),(R Z6825 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z492,Z4608,Z492,Z492⟩,⟨(R u12 Z1419 12),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2312 45),(R (R Z6335 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3317,Z7208,Z3317,Z3317⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4818 u8 8) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1604 u127 127),(R (R (R Z5795 u63 63) u103 103) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2507 113),(R Z6478 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3594,(R (R Z7414 u16 16) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z3877,Z7586,Z88⟩,⟨Z1111,(R Z5176 u126 126),Z1111,Z1111⟩,⟨Z1967,(R (R Z6042 u16 16) u80 80),Z1967,Z1967⟩,⟨Z2755,Z6648,Z2755,Z2755⟩⟩,⟨⟨Z296,(R Z4340 u103 103),Z296,Z296⟩,⟨Z1327,(R Z5441 u126 126),Z1327,Z1327⟩,⟨Z2197,Z6228,Z2197,Z2197⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z6943 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4666 u126 126),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1473 29),(R (R Z5607 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,Z6374,Z2329,Z2329⟩,⟨Z3357,(R (R Z7293 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4868 u8 8) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5826 u103 103) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),Z6508,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3644,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4020 u8 8) u103 103),(R Z7682 u88 88),(R u65 Z126 65)⟩,⟨(R Z1147 u88 88),Z5224,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1998,Z6088,Z1998,Z1998⟩,⟨Z2806,Z6692,Z2806,Z2806⟩⟩,⟨⟨Z340,(R (R Z4418 u63 63) u127 127),Z340,Z340⟩,⟨Z1355,(R Z5481 u103 103),Z1355,Z1355⟩,⟨Z2230,Z6270,Z2230,Z2230⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7076 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z567 12),(R (R (R Z4731 u63 63) u126 126) u127 127),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1498 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),Z6414,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3460,(R Z7324 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4899 u8 8) u126 126),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u100 Z1752 100),(R (R Z5856 u63 63) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2556 113),Z6542,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3707,(R (R Z7449 u16 16) u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R (R Z7469 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u84 Z1017 84),Z5103,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z1858 100),Z5978,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2615 113),Z6584,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4156,(R (R Z7802 u64 64) u104 104),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),(R Z5277 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2128 109),Z6154,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2859,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z446 65),(R Z4546 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R (R Z5531 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u100 Z2270 100),(R (R Z6314 u16 16) u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R Z3179 u64 64),(R (R (R Z7190 u16 16) u80 80) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4799 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),Z5734,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2473,(R Z6454 u88 88),Z2473,Z2473⟩,⟨Z3542,(R (R Z7398 u16 16) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R (R Z7486 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u29 Z1056 29),Z5144,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1920 u103 103),Z6010,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2719 113),(R Z6618 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z284,(R (R Z4250 u63 63) u127 127),(R Z7832 u64 64),Z284⟩,⟨(R u93 Z1286 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2175,Z6196,Z2175,Z2175⟩,⟨(R u113 Z2934 113),(R Z6856 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z504,(R (R Z4619 u63 63) u127 127),Z504,Z504⟩,⟨(R u60 Z1426 60),(R (R Z5576 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2316 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3323,(R Z7233 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4825 u8 8) u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5801 u63 63) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6482 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3615,(R (R Z7419 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3938,(R (R Z7651 u64 64) u88 88),(R u1 Z92 1)⟩,⟨Z1127,(R (R Z5182 u63 63) u127 127),Z1127,Z1127⟩,⟨(R Z1971 u104 104),(R Z6054 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2770,Z6660,Z2770,Z2770⟩⟩,⟨⟨Z300,(R Z4364 u126 126),Z300,Z300⟩,⟨Z1336,(R (R Z5453 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2204,Z6242,Z2204,Z2204⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z6979 u88 88),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z551,(R (R Z4672 u63 63) u127 127),Z551,Z551⟩,⟨(R u93 Z1486 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z6386,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3373,(R (R Z7297 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4874 u8 8) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5833 u103 103) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),Z6518,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3672,(R (R Z7435 u16 16) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4033 u8 8),(R (R Z7687 u64 64) u88 88),(R u65 Z130 65)⟩,⟨Z1154,Z5231,Z1154,Z1154⟩,⟨Z2032,Z6096,Z2032,Z2032⟩,⟨(R (R Z2834 u103 103) u127 127),Z6704,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z349 u103 103),Z4434,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1359,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1359,Z1359⟩,⟨Z2236,Z6280,Z2236,Z2236⟩,⟨(R u60 Z3056 60),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4757 u8 8),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1502 29),(R (R Z5692 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2384 45),Z6422,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3488,(R Z7341 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z934,Z5061,Z934,Z934⟩,⟨Z1756,(R Z5864 u126 126),Z1756,Z1756⟩,⟨(R u49 Z2576 49),Z6550,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3716,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R (R Z7458 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z958 u20 20),Z5067,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1788 u36 36),(R Z5907 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2588 49),Z6560,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u100 Z174 100),(R (R (R Z4046 u8 8) u63 63) u127 127),Z7724,(R u100 Z174 100)⟩,⟨Z1167,(R Z5245 u126 126),Z1167,Z1167⟩,⟨(R (R Z2052 u8 8) u36 36),Z6118,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6763 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4462 u126 126),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1378,(R Z5497 u126 126),Z1378,Z1378⟩,⟨Z2243,(R (R Z6294 u16 16) u80 80),Z2243,Z2243⟩,⟨(R u60 Z3068 60),Z7138,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u12 Z585 12),(R (R (R Z4767 u8 8) u63 63) u127 127),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1507 29),(R Z5717 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),Z6432,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3498,(R Z7352 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R (R Z7474 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u84 Z1025 84),(R (R Z5114 u63 63) u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5988,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u100 Z2660 100),Z6596,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z255,Z4174,(R Z7808 u104 104),Z255⟩,⟨Z1205,(R (R Z5290 u103 103) u126 126),Z1205,Z1205⟩,⟨Z2151,Z6170,Z2151,Z2151⟩,⟨Z2877,(R (R Z6790 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u12 Z460 12),Z4595,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1409,(R Z5540 u126 126),Z1409,Z1409⟩,⟨(R u45 Z2298 45),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3310,(R (R Z7195 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨(R Z694 u16 16),(R Z4806 u8 8),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5745 u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6464 u88 88) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3550,(R (R Z7405 u16 16) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R Z7505 u88 88),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),(R Z5166 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,Z6022,Z1937,Z1937⟩,⟨Z2745,Z6632,Z2745,Z2745⟩⟩,⟨⟨Z289,Z4318,(R Z7845 u64 64),Z289⟩,⟨Z1304,(R Z5423 u103 103),Z1304,Z1304⟩,⟨Z2183,Z6210,Z2183,Z2183⟩,⟨(R u60 Z2957 60),(R (R Z6902 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4636 u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u84 Z1444 84),Z5587,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2321 109),Z6350,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3335,(R Z7265 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z768,(R (R (R Z4837 u8 8) u63 63) u127 127),Z768,Z768⟩,⟨Z1645,(R Z5812 u126 126),Z1645,Z1645⟩,⟨(R u113 Z2516 113),Z6494,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3620,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3996 u8 8),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u1 Z103 1)⟩,⟨Z1140,(R (R (R Z5192 u63 63) u126 126) u127 127),Z1140,Z1140⟩,⟨(R Z1976 u104 104),(R Z6070 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2782 u126 126),(R Z6670 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z322 u8 8),Z4386,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1346,(R (R Z5463 u63 63) u127 127),Z1346,Z1346⟩,⟨Z2214,Z6254,Z2214,Z2214⟩,⟨(R u60 Z3009 60),Z7066,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z558,(R (R Z4707 u63 63) u127 127),Z558,Z558⟩,⟨(R u93 Z1491 93),(R Z5645 u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),(R Z6398 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3433,(R (R Z7302 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R Z905 u20 20),(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1733 u36 36),(R (R Z5842 u63 63) u127 127),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2549 113),Z6528,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3688,(R (R Z7442 u16 16) u80 80),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u65 Z21 65)⟩,⟨(R u84 Z968 84),Z5088,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1817 u103 103),Z5954,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),(R Z6568 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z4132,Z7752,(R u100 (R u84 Z183 84) 100)⟩,⟨Z1186,Z5254,Z1186,Z1186⟩,⟨(R u45 Z2084 45),Z6130,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2844,(R Z6778 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4510 u63 63) u127 127),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1384,(R (R Z5502 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u12 Z2249 12),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7152,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4773 u8 8),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1527 93),(R Z5725 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2456 u64 64),Z6440,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3506,(R Z7371 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨(R u84 Z1035 84),Z5131,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5996,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u84 Z2667 84),(R Z6606 u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4186 u63 63) u127 127),(R (R Z7814 u64 64) u104 104),(R Z268 u8 8)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5296 u126 126),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2158,Z6178,Z2158,Z2158⟩,⟨(R (R Z2891 u88 88) u104 104),Z6809,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z475 12),Z4602,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1413,(R Z5557 u126 126),Z1413,Z1413⟩,⟨(R u45 Z2304 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7199 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z717,(R (R (R Z4812 u8 8) u63 63) u127 127),Z717,Z717⟩,⟨(R u93 Z1590 93),(R (R (R Z5752 u63 63) u126 126) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),(R Z6472 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3572,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,Z7550,(R u65 Z70 65)⟩,⟨Z1105,Z5172,Z1105,Z1105⟩,⟨Z1956,Z6030,Z1956,Z1956⟩,⟨Z2750,Z6640,Z2750,Z2750⟩⟩,⟨⟨Z293,Z4334,Z293,Z293⟩,⟨Z1321,Z5436,Z1321,Z1321⟩,⟨Z2187,Z6218,Z2187,Z2187⟩,⟨Z2965,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u12 Z518 12),Z4651,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1469 29),Z5601,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),Z6362,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,Z7284,Z3351,Z3351⟩⟩,⟨⟨(R Z774 u80 80),(R Z4852 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5819 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R Z6502 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3639,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4014 u8 8),(R (R Z7677 u64 64) u88 88),(R u65 Z117 65)⟩,⟨(R Z1144 u88 88),Z5218,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1987,Z6082,Z1987,Z1987⟩,⟨(R Z2786 u126 126),Z6680,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z331,Z4402,Z331,Z331⟩,⟨Z1350,Z5477,Z1350,Z1350⟩,⟨Z2224,(R Z6262 u104 104),Z2224,Z2224⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7073 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4719 u63 63) u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1495 93),(R (R (R Z5652 u63 63) u126 126) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),Z6408,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3454,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u84 Z921 84),(R Z4894 u8 8),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u100 Z1749 100),(R Z5848 u126 126),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2553 113),Z6536,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3699,(R (R Z7446 u16 16) u80 80),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z25 65)⟩,⟨Z979,Z5098,Z979,Z979⟩,⟨(R u100 Z1852 100),Z5968,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2612 113),Z6578,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z218,Z4146,Z7785,Z218⟩,⟨Z1194,Z5264,Z1194,Z1194⟩,⟨(R u109 Z2116 109),Z6142,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2852,(R (R Z6782 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z434 65),(R Z4521 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,(R (R Z5520 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u60 (R u12 Z2258 12) 60),(R (R Z6310 u16 16) u80 80),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7187 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4780 u8 8),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1532 93),(R (R Z5730 u103 103) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6448 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3536,Z7386,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z5140 u103 103),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u109 Z1905 109),Z6004,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),(R Z6612 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z277,Z4196,(R Z7829 u64 64),Z277⟩,⟨(R u29 Z1255 29),(R (R Z5302 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2162,(R Z6188 u88 88),Z2162,Z2162⟩,⟨(R u113 Z2927 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z495,(R Z4614 u126 126),Z495,Z495⟩,⟨(R u60 Z1420 60),Z5568,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2313 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3318,(R Z7228 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z721 u80 80),(R Z4819 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1606,Z5796,Z1606,Z1606⟩,⟨(R u113 Z2508 113),(R Z6479 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3595,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,(R Z7605 u104 104),(R u1 Z89 1)⟩,⟨Z1114,(R (R Z5177 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1968,Z6046,Z1968,Z1968⟩,⟨Z2757,Z6654,Z2757,Z2757⟩⟩,⟨⟨Z297,Z4354,Z297,Z297⟩,⟨Z1330,(R (R Z5442 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2198,(R (R Z6234 u16 16) u80 80),Z2198,Z2198⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z6944 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z524,(R Z4668 u126 126),Z524,Z524⟩,⟨(R u29 Z1483 29),Z5620,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z6378,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3359,(R (R Z7294 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4869 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),Z6510,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3645,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4023 u8 8),(R Z7683 u88 88),(R u65 Z127 65)⟩,⟨Z1148,Z5226,Z1148,Z1148⟩,⟨Z1999,Z6090,Z1999,Z1999⟩,⟨Z2810,Z6694,Z2810,Z2810⟩⟩,⟨⟨Z343,(R (R Z4419 u63 63) u127 127),Z343,Z343⟩,⟨Z1356,(R Z5482 u103 103),Z1356,Z1356⟩,⟨Z2232,Z6272,Z2232,Z2232⟩,⟨(R Z3051 u127 127),(R (R Z7077 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u12 Z568 12),(R (R (R Z4732 u63 63) u126 126) u127 127),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1499 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2381 u126 126),Z6416,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3462,(R Z7334 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u84 Z925 84),(R (R (R Z4900 u8 8) u63 63) u127 127),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u100 Z1753 100),(R Z5858 u126 126),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2557 113),Z6544,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3708,(R (R Z7450 u16 16) u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R (R Z7470 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u84 Z1018 84),Z5104,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u100 Z1859 100),Z5980,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2616 113),Z6586,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4160 u103 103),(R Z7803 u104 104),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),(R Z5283 u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2133,Z6156,Z2133,Z2133⟩,⟨(R Z2864 u64 64),(R (R Z6786 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4550 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z5533,Z1396,Z1396⟩,⟨(R u100 Z2273 100),(R (R Z6316 u16 16) u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R Z3180 u64 64),(R (R Z7191 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4800 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5736 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6456 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3543,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨Z1065,(R Z5146 u126 126),Z1065,Z1065⟩,⟨Z1924,Z6012,Z1924,Z1924⟩,⟨(R u113 Z2720 113),(R Z6620 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z285,(R (R Z4251 u63 63) u127 127),Z7833,Z285⟩,⟨(R u93 Z1287 93),(R Z5308 u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2176,Z6198,Z2176,Z2176⟩,⟨(R u113 Z2939 113),(R Z6859 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z505,(R (R Z4620 u63 63) u127 127),Z505,Z505⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5579 u126 126),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2317 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3325,(R Z7247 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R Z746 u16 16),(R Z4829 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5806 u63 63) u127 127),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6484 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3616,(R (R Z7420 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3990 u8 8),(R (R Z7659 u64 64) u88 88),(R u1 Z99 1)⟩,⟨Z1128,Z5183,Z1128,Z1128⟩,⟨(R Z1972 u104 104),(R Z6056 u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2772,Z6662,Z2772,Z2772⟩⟩,⟨⟨Z314,(R (R Z4366 u63 63) u127 127),Z314,Z314⟩,⟨Z1337,Z5455,Z1337,Z1337⟩,⟨Z2207,Z6244,Z2207,Z2207⟩,⟨Z2999,Z7020,Z2999,Z2999⟩⟩,⟨⟨Z554,(R (R Z4689 u63 63) u127 127),Z554,Z554⟩,⟨(R u93 Z1487 93),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z6388,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3375,(R (R Z7298 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4875 u8 8) u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),Z6520,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3675,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z139,(R Z4034 u8 8),Z7698,Z139⟩,⟨Z1155,(R Z5233 u126 126),Z1155,Z1155⟩,⟨Z2033,Z6106,Z2033,Z2033⟩,⟨(R Z2835 u127 127),(R Z6712 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z350 u103 103),Z4436,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1360,Z5490,Z1360,Z1360⟩,⟨Z2237,Z6284,Z2237,Z2237⟩,⟨(R u60 Z3060 60),Z7082,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4759 u8 8),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1503 29),(R (R Z5697 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2386 45),Z6424,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3489,Z7344,Z3489,Z3489⟩⟩,⟨⟨Z936,Z5062,Z936,Z936⟩,⟨Z1763,(R (R Z5865 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u49 Z2577 49),Z6552,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3718,(R (R Z7454 u16 16) u80 80),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R (R Z7459 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z959 u20 20),Z5069,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1789 u36 36),(R Z5923 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2589 49),Z6562,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R (R (R Z4047 u8 8) u63 63) u127 127),(R Z7731 u64 64),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1169,(R (R Z5246 u63 63) u127 127),Z1169,Z1169⟩,⟨(R (R Z2053 u8 8) u36 36),(R Z6122 u88 88),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2840,(R (R Z6764 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4466 u63 63) u127 127),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1380,(R (R Z5498 u63 63) u127 127),Z1380,Z1380⟩,⟨(R u60 Z2245 60),(R (R Z6296 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3072 60),Z7143,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4769 u8 8),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1508 29),Z5721,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2412 109),Z6434,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3500,(R Z7362 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3794,(R (R Z7475 u16 16) u80 80),Z35⟩,⟨(R u84 Z1029 84),Z5116,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5990,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u84 Z2661 84),(R Z6598 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z256,Z4176,(R (R Z7811 u64 64) u104 104),Z256⟩,⟨Z1210,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1210,Z1210⟩,⟨Z2152,Z6172,Z2152,Z2152⟩,⟨(R Z2887 u104 104),(R (R Z6791 u16 16) u80 80),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u12 Z471 12),Z4596,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1410,(R (R Z5541 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u45 Z2299 45),(R (R Z6321 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7196 u16 16) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4808 u8 8),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),(R Z6466 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3560,(R (R Z7406 u16 16) u80 80),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R Z7509 u88 88),(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),(R Z5168 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,Z6024,Z1940,Z1940⟩,⟨Z2746,Z6634,Z2746,Z2746⟩⟩,⟨⟨Z290,Z4322,Z290,Z290⟩,⟨Z1307,(R (R Z5430 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2184,Z6212,Z2184,Z2184⟩,⟨(R u60 Z2958 60),(R (R Z6932 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z510,(R (R Z4644 u103 103) u126 126),Z510,Z510⟩,⟨(R u84 Z1450 84),Z5593,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2322 109),(R Z6354 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3337,(R Z7269 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z771 u80 80),(R Z4840 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5813 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),Z6496,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3632,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3998 u8 8),(R Z7671 u88 88),(R u1 Z104 1)⟩,⟨Z1141,Z5208,Z1141,Z1141⟩,⟨Z1982,(R Z6072 u104 104),Z1982,Z1982⟩,⟨Z2783,Z6674,Z2783,Z2783⟩⟩,⟨⟨(R Z323 u8 8),Z4388,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1347,(R Z5473 u103 103),Z1347,Z1347⟩,⟨Z2219,Z6256,Z2219,Z2219⟩,⟨Z3041,(R (R Z7069 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4708 u63 63) u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z5646 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),(R Z6402 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3434,(R (R Z7303 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4887 u8 8) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1734 u36 36),Z5843,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2550 113),(R Z6530 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3689,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u65 Z22 65)⟩,⟨(R u84 Z969 84),Z5090,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u100 Z1846 100),Z5958,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2603 113),(R Z6570 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z4134,Z7776,(R u100 (R u84 Z186 84) 100)⟩,⟨Z1190,(R (R Z5257 u63 63) u127 127),Z1190,Z1190⟩,⟨Z2107,Z6132,Z2107,Z2107⟩,⟨Z2846,(R (R Z6779 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4511 u63 63) u127 127),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1385,(R Z5504 u126 126),Z1385,Z1385⟩,⟨(R u60 (R u12 Z2252 12) 60),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7156,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z618,(R Z4775 u8 8),Z618,Z618⟩,⟨(R u93 Z1528 93),(R Z5726 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2457 u16 16),Z6442,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3524,(R Z7375 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R (R Z7479 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5132,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u45 Z1873 45),(R Z5998 u104 104),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u100 (R u84 Z2670 84) 100),(R Z6608 u104 104),(R u100 (R u84 Z2670 84) 100),(R u100 (R u84 Z2670 84) 100)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4187 u63 63) u127 127),(R (R Z7816 u64 64) u104 104),(R Z270 u8 8)⟩,⟨(R Z1225 u8 8),(R (R Z5297 u63 63) u127 127),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2159,Z6182,Z2159,Z2159⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6821 u88 88) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z478,Z4604,Z478,Z478⟩,⟨(R u12 Z1416 12),(R (R Z5558 u63 63) u127 127),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2305 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7200 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4815 u8 8),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5792 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),(R Z6474 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3589,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R Z7565 u64 64),(R u65 Z71 65)⟩,⟨Z1107,Z5173,Z1107,Z1107⟩,⟨Z1957,Z6034,Z1957,Z1957⟩,⟨Z2751,Z6644,Z2751,Z2751⟩⟩,⟨⟨Z294,Z4336,Z294,Z294⟩,⟨Z1322,Z5438,Z1322,Z1322⟩,⟨Z2188,Z6220,Z2188,Z2188⟩,⟨Z2982,(R (R Z6940 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R u12 Z519 12),Z4652,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1470 29),Z5603,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),Z6366,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3352,Z7290,Z3352,Z3352⟩⟩,⟨⟨Z776,(R Z4855 u8 8),Z776,Z776⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5821 u103 103) u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2522,(R Z6504 u104 104),Z2522,Z2522⟩,⟨Z3641,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4016 u8 8),(R Z7678 u88 88),(R u65 Z118 65)⟩,⟨(R Z1145 u88 88),(R Z5220 u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1994,Z6084,Z1994,Z1994⟩,⟨Z2787,Z6682,Z2787,Z2787⟩⟩,⟨⟨Z332,Z4408,Z332,Z332⟩,⟨Z1353,(R Z5479 u126 126),Z1353,Z1353⟩,⟨Z2225,(R Z6264 u104 104),Z2225,Z2225⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z7074 u16 16) u80 80) u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4720 u63 63) u127 127),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1496 93),Z5657,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),Z6410,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3456,(R Z7320 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4896 u8 8) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u100 Z1750 100),(R (R Z5849 u63 63) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2554 113),(R Z6538 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3703,(R (R Z7447 u16 16) u80 80),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u65 Z26 65)⟩,⟨Z980,(R Z5100 u126 126),Z980,Z980⟩,⟨(R u100 Z1853 100),(R (R Z5970 u16 16) u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2613 113),Z6580,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4147,(R Z7797 u104 104),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),(R Z5266 u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2121 109),Z6146,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2853,(R (R Z6783 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z440 65),Z4527,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,Z5521,Z1393,Z1393⟩,⟨(R u60 (R u12 Z2261 12) 60),(R (R Z6312 u16 16) u80 80),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7188 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4782 u8 8) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6450 u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3538,Z7388,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R (R Z7484 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5141,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u109 Z1906 109),Z6006,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),(R Z6614 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z281,(R Z4224 u103 103),Z7830,Z281⟩,⟨Z1278,Z5303,Z1278,Z1278⟩,⟨Z2166,Z6190,Z2166,Z2166⟩,⟨(R u113 Z2928 113),(R Z6838 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z502,(R Z4616 u126 126),Z502,Z502⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5570 u126 126),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2314 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3319,(R (R Z7230 u88 88) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z722,(R Z4820 u8 8),Z722,Z722⟩,⟨(R Z1627 u16 16),Z5798,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2509 113),(R Z6480 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3613,(R (R Z7416 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R Z7610 u104 104),(R u1 Z90 1)⟩,⟨Z1116,Z5179,Z1116,Z1116⟩,⟨Z1969,Z6048,Z1969,Z1969⟩,⟨Z2763,Z6656,Z2763,Z2763⟩⟩,⟨⟨Z298,Z4356,Z298,Z298⟩,⟨Z1331,(R Z5446 u103 103),Z1331,Z1331⟩,⟨Z2199,(R (R Z6235 u16 16) u80 80),Z2199,Z2199⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z531,(R (R Z4670 u63 63) u127 127),Z531,Z531⟩,⟨(R u93 Z1484 93),Z5621,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z6382,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3370,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3370,Z3370⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4871 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5830 u103 103) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),Z6512,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3649,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4027 u8 8),(R (R Z7684 u64 64) u88 88),(R u65 Z128 65)⟩,⟨Z1149,(R Z5227 u103 103),Z1149,Z1149⟩,⟨Z2001,Z6092,Z2001,Z2001⟩,⟨Z2817,Z6696,Z2817,Z2817⟩⟩,⟨⟨Z347,(R (R Z4420 u63 63) u127 127),Z347,Z347⟩,⟨Z1357,(R Z5484 u103 103),Z1357,Z1357⟩,⟨Z2233,Z6276,Z2233,Z2233⟩,⟨(R u60 Z3054 60),(R (R Z7078 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4753 u8 8),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1500,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1500,Z1500⟩,⟨Z2382,(R Z6418 u104 104),Z2382,Z2382⟩,⟨Z3463,(R Z7338 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z926,(R (R (R (R Z4903 u8 8) u63 63) u126 126) u127 127),Z926,Z926⟩,⟨(R u100 Z1754 100),(R (R Z5859 u63 63) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2558 113),Z6546,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3710,(R (R Z7451 u16 16) u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,(R (R Z7471 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u84 Z1019 84),(R Z5107 u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u100 Z1860 100),(R Z5982 u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2617 113),Z6588,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4163,(R Z7804 u104 104),(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),(R (R Z5284 u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2136,Z6158,Z2136,Z2136⟩,⟨Z2867,(R (R Z6787 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4551 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1406,Z5535,Z1406,Z1406⟩,⟨(R u100 Z2279 100),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R Z3181 u64 64),(R (R Z7192 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z671,(R Z4802 u8 8),Z671,Z671⟩,⟨(R u29 Z1556 29),(R (R Z5737 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2484 u80 80),(R Z6458 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3545,(R (R Z7401 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),(R (R Z5147 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1930,Z6014,Z1930,Z1930⟩,⟨Z2734,(R Z6622 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z286,(R (R Z4252 u63 63) u127 127),(R Z7836 u64 64),Z286⟩,⟨(R u93 Z1292 93),(R (R Z5309 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2177,(R Z6202 u104 104),Z2177,Z2177⟩,⟨Z2942,(R (R Z6862 u64 64) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R Z506 u76 76),(R Z4624 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z5580 u63 63) u127 127),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2318 109),(R (R Z6343 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3328,Z7254,Z3328,Z3328⟩⟩,⟨⟨(R Z747 u16 16),(R Z4831 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5807,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6486 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3617,(R (R Z7421 u16 16) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3991 u8 8),(R (R Z7661 u88 88) u104 104),(R u1 Z100 1)⟩,⟨Z1131,(R (R Z5186 u63 63) u127 127),Z1131,Z1131⟩,⟨(R Z1973 u104 104),Z6058,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2773,Z6664,Z2773,Z2773⟩⟩,⟨⟨Z319,(R (R Z4367 u63 63) u127 127),Z319,Z319⟩,⟨Z1341,Z5459,Z1341,Z1341⟩,⟨Z2209,(R Z6246 u88 88),Z2209,Z2209⟩,⟨(R u60 Z3003 60),(R (R Z7053 u16 16) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z555,(R (R Z4691 u63 63) u127 127),Z555,Z555⟩,⟨(R u93 Z1488 93),Z5633,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),Z6390,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3382,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4876 u8 8) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R (R Z5837 u63 63) u103 103) u126 126) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z6522,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3677,(R (R Z7437 u16 16) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z141,(R Z4036 u8 8),Z7703,Z141⟩,⟨Z1158,(R (R Z5234 u63 63) u127 127),Z1158,Z1158⟩,⟨Z2038,Z6108,Z2038,Z2038⟩,⟨(R Z2836 u103 103),(R (R Z6733 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z351 u103 103),Z4442,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1368,(R Z5492 u126 126),Z1368,Z1368⟩,⟨Z2238,Z6286,Z2238,Z2238⟩,⟨(R u60 Z3061 60),Z7088,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4761 u8 8),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1504 29),(R (R Z5701 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2393 45),Z6426,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3491,(R Z7345 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z953,Z5064,Z953,Z953⟩,⟨Z1765,(R (R (R Z5868 u63 63) u126 126) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z6554,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3719,(R (R Z7455 u16 16) u80 80),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33976 ok33976)
