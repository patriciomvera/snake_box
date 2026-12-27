import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s35862 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424633) (lf 9076734941847163109446) (lf 90117)) (node (lf 127554691580068) (lf 109961632350236) (lf 127554691580068) (lf 127554691580068)) (node (lf 12249124497688531386380) (lf 9298023799943902789678) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1144045712696983726) (lf 11141341222) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 900812293645844612) (lf 136347495456798) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 532527) (lf 963869282075574302) (lf 532527) (lf 532527)) (node (lf 9076770979996205891734) (lf 9372062981116543303732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310421719) (lf 1071984265065775208) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3557007381) (lf 918834384642531382) (lf 3557007381) (lf 3557007381)) (node (lf 516123) (lf 7895990182247599030312) (lf 516123) (lf 516123)) (node (lf 6510338135) (lf 8265105225299742343240) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099733975230) (lf 6125057700878335901710) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 319523) (lf 864776894657314844) (lf 319523) (lf 319523)) (node (lf 614467) (lf 9371756731943835041836) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 10403020812) (lf 6912794663) (lf 6912794663)) (node (lf 3506473) (lf 7305658340891777351716) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 8707908152260916215888) (lf 1409359877)) (node (lf 1417261) (lf 9298122869240100470812) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 138550143057966) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 13959913552) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887797121270128132100) (lf 783720904101576748) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482805) (lf 12885426206) (lf 1482805) (lf 1482805)) (node (lf 136904298930391) (lf 9298077847537477845046) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440295513) (lf 7674521149379438624776) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5838921751) (lf 1116998271643877440) (lf 5838921751) (lf 5838921751)) (node (lf 1400987) (lf 9371765736944066543656) (lf 1400987) (lf 1400987)) (node (lf 1585320401323098192) (lf 9298167931624653324364) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1157564758855778496) (lf 7674521155976508391444) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 125906229469349) (lf 9297915703657241051164) (lf 125906229469349) (lf 125906229469349)) (node (lf 118210990497927) (lf 109962706092076) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835915977) (lf 747682759824424974) (lf 136904835915977) (lf 136904835915977)) (node (lf 3350935) (lf 9076843009546522525732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 864776894858919964) (lf 1153052362329145452) (lf 1006706695)) (node (lf 1062952877763674276) (lf 1008898681950502942) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 2007251) (lf 8264961099116549947444) (lf 2007251) (lf 2007251)) (node (lf 139104664576181) (lf 2097403) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112711552966797) (lf 1144008874291871788) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098977826827436180) (lf 1135019264605519902) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827037) (lf 109964048269376) (lf 1827037) (lf 1827037)) (node (lf 1153058410315284696) (lf 1153030365385375752) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5972860937) (lf 1135019267223158860) (lf 5972860937) (lf 5972860937)) (node (lf 12953559213) (lf 9298077839840896450600) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 9298167937122211463254) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 1153049057888632852) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120685952352403462) (lf 95667980976156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852041) (lf 8265105209906579554348) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726091) (lf 891797948303196180) (lf 15906726091) (lf 15906726091)) (node (lf 3490125) (lf 9076897053841562697766) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13355835527) (lf 94562496643102) (lf 13355835527) (lf 13355835527)) (node (lf 61027123585039) (lf 810743593928343582) (lf 61027123585039) (lf 61027123585039)) (node (lf 103367511432038939215151174) (lf 9150503893848021368884) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827109511223) (lf 1044949471014486096) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1712271) (lf 900818892459933748) (lf 1712271) (lf 1712271)) (node (lf 135801968418967) (lf 1144052852273938462) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321741) (lf 8265105220901695832128) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345131196) (lf 90169349013516) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537312397) (lf 1144031964036055126) (lf 10537312397) (lf 10537312397)) (node (lf 8523341879) (lf 7084333445201925619756) (lf 8523341879) (lf 8523341879)) (node (lf 15638241445) (lf 936833943771676680) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 17181098006) (lf 3490077) (lf 3490077))) (node (node (lf 2751782949) (lf 7379517370382741323804) (lf 2751782949) (lf 2751782949)) (node (lf 14027399305) (lf 9297969756748374245422) (lf 14027399305) (lf 14027399305)) (node (lf 139104127639725) (lf 140747891458070) (lf 139104127639725) (lf 139104127639725)) (node (lf 3490145) (lf 17181638744) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 8781623065464292442182) (lf 1138821)) (node (lf 127554691563656) (lf 7896125283639350624284) (lf 127554691563656) (lf 127554691563656)) (node (lf 15906480331) (lf 7896107279136445759534) (lf 15906480331) (lf 15906480331)) (node (lf 1144045712696983726) (lf 936839992360697894) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11476770955) (lf 139646432993310) (lf 11476770955) (lf 11476770955)) (node (lf 532521) (lf 1144013269854748702) (lf 532521) (lf 532521)) (node (lf 66526963769431) (lf 7896071254737473241142) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310323383) (lf 1130534364192292972) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12147925139) (lf 1116992774085738550) (lf 12147925139) (lf 12147925139)) (node (lf 1564861) (lf 6715425583125804515368) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 9372062992111659581512) (lf 6376054815) (lf 6376054815)) (node (lf 141304359002337) (lf 7969741115451901263886) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1368227) (lf 963856087935860764) (lf 1368227) (lf 1368227)) (node (lf 1876169) (lf 7896026213243641315372) (lf 1876169) (lf 1876169)) (node (lf 15638257831) (lf 936833944040112140) (lf 15638257831) (lf 15638257831)) (node (lf 3277107) (lf 118758262374436) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483200005) (lf 85766403506204) (lf 9076870055333542608976) (lf 2483200005)) (node (lf 4094009381) (lf 9371954881531346681884) (lf 4094009381) (lf 4094009381)) (node (lf 15101206733) (lf 9298122879135705120814) (lf 15101206733) (lf 15101206733)) (node (lf 16309182643) (lf 15570526312) (lf 16309182643) (lf 16309182643))) (node (node (lf 95118293049483) (lf 819749694678155308) (lf 95118293049483) (lf 95118293049483)) (node (lf 11363464594523139899412) (lf 1135012667535654942) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16711885001) (lf 136351656640566) (lf 16711885001) (lf 16711885001)) (node (lf 1693419988264484952) (lf 91268592222216) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 47832447049751) (lf 1144019869408149568) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 7896071247040891846696) (lf 1548349) (lf 1548349)) (node (lf 141302345441489) (lf 9372081008709192351820) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195139) (lf 8560027921910960783380) (lf 3195139) (lf 3195139))) (node (node (lf 125906229436549) (lf 6715389547731715719196) (lf 125906229436549) (lf 125906229436549)) (node (lf 117661167575174) (lf 9371846803936382615596) (lf 117661167575174) (lf 117661167575174)) (node (lf 136904835899561) (lf 936833944174329870) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473729) (lf 114360350015526) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1543626759) (lf 10940022812) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763625100) (lf 783720896249823262) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 2007257) (lf 7527136372163099492404) (lf 2007257) (lf 2007257)) (node (lf 139104933028021) (lf 972886381565771846) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9961448981879698046982) (lf 819750793317302307) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424633258023) (lf 16643981342) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810587) (lf 9371846814931498893376) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 8560262102494514708488) (lf 2072827) (lf 2072827))) (node (node (lf 153937533648904) (lf 14362001443) (lf 153937533648904) (lf 153937533648904)) (node (lf 12685058205) (lf 136350717116456) (lf 12685058205) (lf 12685058205)) (node (lf 1925283) (lf 9372081014206750490710) (lf 1925283) (lf 1925283)) (node (lf 3162383) (lf 8560027923010472411158) (lf 3162383) (lf 3162383))) (node (node (lf 100616656707719) (lf 9297942725255005323292) (lf 100616656707719) (lf 100616656707719)) (node (lf 12101532535098593320968) (lf 9150593961442522431532) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 15772246187) (lf 738675561106538518) (lf 15772246187) (lf 15772246187)) (node (lf 3424599) (lf 17181491270) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7305658333200028598407) (lf 98960543219742) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131404458746023) (lf 918829986595848222) (lf 131404458746023) (lf 131404458746023)) (node (lf 103367511432038389123694614) (lf 123157382692916) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975162455) (lf 1098992668690514000) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1712265) (lf 12080144436) (lf 1712265) (lf 1712265)) (node (lf 135801968320663) (lf 7379472340983537303592) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241755165) (lf 9298167925027583557696) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 1153011673955860492) (lf 2089087) (lf 2089087))) (node (node (lf 8117414155484147122316) (lf 1144037461594194016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 8264925065921484406828) (lf 12953575607) (lf 12953575607)) (node (lf 2007269) (lf 1044920334828765192) (lf 2007269) (lf 2007269)) (node (lf 3440927) (lf 7969930271034297679894) (lf 3440927) (lf 3440927))) (node (node (lf 7046766631) (lf 8264961085922410414108) (lf 7046766631) (lf 7046766631)) (node (lf 128107668971721) (lf 7527091332868290822190) (lf 128107668971721) (lf 128107668971721)) (node (lf 130307497500845) (lf 16845668388) (lf 130307497500845) (lf 130307497500845)) (node (lf 3260771) (lf 135255500439656) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1153051260267364422) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 9371864809538799108124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027432077) (lf 7896125293534955274286) (lf 14027432077) (lf 14027432077)) (node (lf 7449944145) (lf 1130531060959739942) (lf 7449944145) (lf 7449944145))) (node (node (lf 13624500363) (lf 819747494782369827) (lf 13624500363) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 12214255646) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526963769417) (lf 109963377180726) (lf 66526963769417) (lf 66526963769417)) (node (lf 9372063017957968363702) (lf 1130538762373087342) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12147925125) (lf 1144014369366499382) (lf 12147925125) (lf 12147925125)) (node (lf 2056381) (lf 9297969753449839362088) (lf 2056381) (lf 2056381)) (node (lf 17114587351) (lf 136353133035596) (lf 17114587351) (lf 17114587351)) (node (lf 141304358772929) (lf 17181032462) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 29140078370853) (lf 1144000075715035164) (lf 29140078370853) (lf 29140078370853)) (node (lf 125358017413252) (lf 9371765739143089799212) (lf 125358017413252) (lf 125358017413252)) (node (lf 16577781959) (lf 1130531059214909452) (lf 16577781959) (lf 16577781959)) (node (lf 3506485) (lf 135250937036836) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122437) (lf 774704902311346204) (lf 8781695132953935151192) (lf 1122437)) (node (lf 59926403915789) (lf 774711497837576222) (lf 59926403915789) (lf 59926403915789)) (node (lf 1990867) (lf 9371954891426951331886) (lf 1990867) (lf 1990867)) (node (lf 68727597867109) (lf 15973179502) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11610988677) (lf 11543085091) (lf 11610988677) (lf 11610988677)) (node (lf 99517816152213) (lf 963880277192015902) (lf 99517816152213) (lf 99517816152213)) (node (lf 761939) (lf 9298122883533751631926) (lf 761939) (lf 761939)) (node (lf 141303956300009) (lf 118756383326216) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 117657878806662) (lf 963880277192015939) (lf 117657878806662) (lf 117657878806662)) (node (lf 8389140541) (lf 7896107275837910876200) (lf 8389140541) (lf 8389140541)) (node (lf 9445746397716005191888) (lf 139652339056726) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3416479) (lf 118757188632596) (lf 3416479) (lf 3416479))) (node (node (lf 8412526037914533249156) (lf 7895981168451274506268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 9150503889449974857772) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425576) (lf 1071941932995690510) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162439) (lf 135251071254566) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764917767) (lf 1008895937198424092) (lf 4764917767) (lf 4764917767)) (node (lf 7449468971) (lf 900814488306286622) (lf 7449468971) (lf 7449468971)) (node (lf 1810581) (lf 9371810779537410097204) (lf 1810581) (lf 1810581)) (node (lf 16980549861) (lf 1071965573368102982) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745222795) (lf 918829992434565166) (lf 11745222795) (lf 11745222795)) (node (lf 11437260579116744491030) (lf 1117010363385823262) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826971) (lf 9150503900445091135552) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 1153049057083326472) (lf 2072701) (lf 2072701))) (node (node (lf 1286299) (lf 16644333688) (lf 1286299) (lf 1286299)) (node (lf 16980091037) (lf 9298122875837170237480) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 9372081032898448162936) (lf 7852597349) (lf 7852597349)) (node (lf 3408153) (lf 108861718052886) (lf 3408153) (lf 3408153))) (node (node (lf 127005875364007) (lf 7527082315773431414812) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512009) (lf 9372062976718496792620) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478797) (lf 16845553686) (lf 68726792478797) (lf 68726792478797)) (node (lf 3391835) (lf 130855843250256) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205152082650513412) (lf 109955995164702) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071952929991475342) (lf 1116988373152940062) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116164807) (lf 8265105214304626065460) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775538391) (lf 1044953871208480856) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12013707411) (lf 1008905279020367907) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 8264916056523206393896) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16980386013) (lf 9372081002112122585152) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544365527102) (lf 8707754992490189996044) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613777399822) (lf 1144050653250650179) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325175) (lf 6715425585324827770924) (lf 17114325175) (lf 17114325175)) (node (lf 7986815079) (lf 1130534357481406472) (lf 7986815079) (lf 7986815079)) (node (lf 3195173) (lf 8707836062781040951318) (lf 3195173) (lf 3195173))) (node (node (lf 57727112224777) (lf 7379562406379015110684) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 9150404811357684154414) (lf 15772262603) (lf 15772262603)) (node (lf 1067481769849749676) (lf 1044925283906158628) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3285391) (lf 135255768875116) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335443) (lf 3359103) (lf 8707836094666878156880) (lf 1335443)) (node (lf 11745452171) (lf 138548935098396) (lf 11745452171) (lf 11745452171)) (node (lf 15906480269) (lf 9371864819434403758126) (lf 15906480269) (lf 15906480269)) (node (lf 893009) (lf 1107976778201088038) (lf 893009) (lf 893009))) (node (node (lf 24740957888517) (lf 1008898686447255592) (lf 24740957888517) (lf 24740957888517)) (node (lf 12282388627) (lf 1135007169977434142) (lf 12282388627) (lf 12282388627)) (node (lf 15101272279) (lf 112162400469046) (lf 15101272279) (lf 15101272279)) (node (lf 9372058511608756486326) (lf 7305577260705321746440) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5838659603) (lf 12885450816) (lf 5838659603) (lf 5838659603)) (node (lf 2056383) (lf 100066832859176) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 9150548943038434689100) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956119745) (lf 8781623034677966864398) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 99517413531813) (lf 92369446043676) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736542807803314182) (lf 7896071249239915102252) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8121032777) (lf 1130534357749841932) (lf 8121032777) (lf 8121032777)) (node (lf 3359035) (lf 8707755005684329529380) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 810733699330375708) (lf 1153052360986968152) (lf 11074183301)) (node (lf 103915460010125) (lf 864783491727163422) (lf 103915460010125) (lf 103915460010125)) (node (lf 16309182611) (lf 7084369478396991160372) (lf 16309182611) (lf 16309182611)) (node (lf 139104933028083) (lf 16509747227) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13758734477) (lf 1008900885470511148) (lf 13758734477) (lf 13758734477)) (node (lf 134702322458773) (lf 13690830878) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007711) (lf 9371954895824997842998) (lf 1007711) (lf 1007711)) (node (lf 141303956283609) (lf 17180983304) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 963870385950048390) (lf 1144024264971190339) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094009373) (lf 9371846801737359360040) (lf 4094009373) (lf 4094009373)) (node (lf 1892581) (lf 138555109113976) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 17181081620) (lf 3547567) (lf 3547567))) (node (node (lf 30239724199943) (lf 6641611578635998052380) (lf 30239724199943) (lf 30239724199943)) (node (lf 57730333745223) (lf 123156845821996) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117020815994978472) (lf 738675560972320788) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3342663) (lf 8781587019075087368230) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208302727) (lf 1144003926019784732) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 1008900880973791262) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426915254343) (lf 9298059832039456702516) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298276040563618513076) (lf 140750777180230) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1171597) (lf 1135002774548742190) (lf 1171597) (lf 1171597)) (node (lf 11437512784544503480342) (lf 1135030259721961502) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2056395) (lf 123158187999296) (lf 2056395) (lf 2056395)) (node (lf 14020088513050138345532) (lf 81373255860236) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10478020865789331144716) (lf 1117010366271782998) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592287) (lf 9371954888128416448552) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 10402988040) (lf 7852564517) (lf 7852564517)) (node (lf 3522841) (lf 129752439291926) (lf 3522841) (lf 3522841))) (node (node (lf 8486285992611741450374) (lf 9150395794262824747036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119310502125705) (lf 7527082325669036064814) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315497005) (lf 1044920335768289302) (lf 7315497005) (lf 7315497005)) (node (lf 3375457) (lf 129756868477016) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11342520453) (lf 548894) (lf 11342520453) (lf 11342520453)) (node (lf 3154485289) (lf 864790088797028382) (lf 3154485289) (lf 3154485289)) (node (lf 135804116066455) (lf 9150593965840568942644) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204444672183) (lf 1130538760896692312) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1220629) (lf 1135006070465912884) (lf 1220629) (lf 1220629)) (node (lf 499763) (lf 6715398561528040243240) (lf 499763) (lf 499763)) (node (lf 16980353229) (lf 123158724870216) (lf 16980353229) (lf 16980353229)) (node (lf 141304358887647) (lf 8707836057283482812428) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1843393) (lf 774704900767727644) (lf 1843393) (lf 1843393)) (node (lf 17248559295) (lf 98967589650476) (lf 17248559295) (lf 17248559295)) (node (lf 7449927751) (lf 698140415009931276) (lf 7449927751) (lf 7449927751)) (node (lf 3211559) (lf 1153051257046138902) (lf 3211559) (lf 3211559))) (node (node (lf 128104447402149) (lf 8265006121918684200988) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 105564793733166) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 1071946881670430756) (lf 8523735087) (lf 8523735087)) (node (lf 3195253) (lf 17181868148) (lf 3195253) (lf 3195253)))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 1153035867104346182) (lf 90119)) (node (lf 1044928033423917192) (lf 9298059818845317169180) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947084) (lf 9371810776238875213870) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407344877742) (lf 16845684774) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1006739467) (lf 138549404860446) (lf 1006739467) (lf 1006739467)) (node (lf 4362444841) (lf 1008905279020367902) (lf 4362444841) (lf 4362444841)) (node (lf 9076798002144061472918) (lf 9372080995515052818484) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421687) (lf 1130534363923857512) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 29139004465157) (lf 12214255651) (lf 29139004465157) (lf 29139004465157)) (node (lf 1007679) (lf 8264925063722461151272) (lf 1007679) (lf 1007679)) (node (lf 8523620447) (lf 9150548940839411433544) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099197104318) (lf 90169483231246) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 352291) (lf 900805692213149724) (lf 352291) (lf 352291)) (node (lf 680003) (lf 7084369473998944649260) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 16845471756) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 8560036937906308562980) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 8781695128555888640080) (lf 2483101701)) (node (lf 3020251173) (lf 9371909845535072895004) (lf 3020251173) (lf 3020251173)) (node (lf 6510223437) (lf 139649654702126) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 16846028880) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537246859) (lf 810742494416699427) (lf 10537246859) (lf 10537246859)) (node (lf 64324987412501) (lf 963875879145439262) (lf 64324987412501) (lf 64324987412501)) (node (lf 136903762043081) (lf 9371864823832450269238) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528306077785) (lf 7969669054559328321544) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 47830836371475) (lf 1116998268757762112) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056363) (lf 7379562412976084877352) (lf 2056363) (lf 2056363)) (node (lf 15101321433) (lf 9371954907919625748556) (lf 15101321433) (lf 15101321433)) (node (lf 1157563659344150720) (lf 7969669061156398088212) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 99517413499013) (lf 9371702679952213475356) (lf 99517413499013) (lf 99517413499013)) (node (lf 127007083520135) (lf 7896107278036934131756) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835915945) (lf 10403037198) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375425) (lf 1153051257985663012) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1543577607) (lf 900809546141335580) (lf 9076897093423981297774) (lf 1543577607)) (node (lf 1062944631225090188) (lf 1116985074618007582) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728661) (lf 9150404814656219037748) (lf 1728661) (lf 1728661)) (node (lf 16443662517) (lf 936857584546742342) (lf 16443662517) (lf 16443662517))) (node (node (lf 7527046286980775231620) (lf 1144008871808360492) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857884217955877012) (lf 1144026463994478622) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 7896107289032050409536) (lf 1810643) (lf 1810643)) (node (lf 1121531563521933528) (lf 7969930263337716285448) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 153933104447496) (lf 1135019264605519939) (lf 153933104447496) (lf 153933104447496)) (node (lf 12953559197) (lf 9371864816135868874792) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 9371954913417183887446) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 6125057705276382412822) (lf 3178765) (lf 3178765))) (node (node (lf 100617059377319) (lf 7895990175650529263644) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874249) (lf 9150548925446248644652) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 936833944576983060) (lf 15906726059) (lf 15906726059)) (node (lf 3539277) (lf 118760544075846) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11208417415) (lf 95668450738206) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 819750793317302302) (lf 96218744414351) (lf 96218744414351)) (node (lf 103366625961301253300994070) (lf 9298077846437966217268) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440148023) (lf 1130531063778312272) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1155209) (lf 918833285130903604) (lf 1155209) (lf 1155209)) (node (lf 105015642742935) (lf 6420241649148895789096) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389402717) (lf 9150548936441364922432) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345000124) (lf 7305649320498383061004) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12684861589) (lf 1144031961552699459) (lf 12684861589) (lf 12684861589)) (node (lf 4228243487) (lf 7379481350381815316524) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 1130517864806744072) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 7674737329858134196246) (lf 3522845) (lf 3522845))) (node (node (lf 22542605918217) (lf 7527091322972686172188) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638143177) (lf 9371756733043346669614) (lf 15638143177) (lf 15638143177)) (node (lf 130307900154029) (lf 140747555692566) (lf 130307900154029) (lf 130307900154029)) (node (lf 3514795) (lf 129757942218856) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1153040265150922822) (lf 1204357)) (node (lf 1400875) (lf 8265060165114212745244) (lf 1400875) (lf 1400875)) (node (lf 13758980237) (lf 9150485876150976970798) (lf 13758980237) (lf 13758980237)) (node (lf 7449976937) (lf 1130517866820010022) (lf 7449976937) (lf 7449976937))) (node (node (lf 13624254603) (lf 774711505823563816) (lf 13624254603) (lf 13624254603)) (node (lf 1369129474180087848) (lf 864791188308672542) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 6510288983) (lf 8265006136212335362102) (lf 6510288983) (lf 6510288983)) (node (lf 140204310192311) (lf 1130537662727225452) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99516339626117) (lf 1135007172595253302) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548467) (lf 7379508369780556333096) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 9372081006510169096264) (lf 8523603999) (lf 8523603999)) (node (lf 141304359002305) (lf 1153012773601722382) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1400995) (lf 1008892084880654364) (lf 1400995) (lf 1400995)) (node (lf 1646725) (lf 8264961094718503436332) (lf 1646725) (lf 1646725)) (node (lf 16577847527) (lf 1130517865075179532) (lf 16577847527) (lf 16577847527)) (node (lf 3375413) (lf 127554355527716) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9463472261) (lf 756694358065217564) (lf 1153052360450097232) (lf 9463472261)) (node (lf 3020201997) (lf 9298275991627431346204) (lf 3020201997) (lf 3020201997)) (node (lf 15101206729) (lf 9371909855430677545006) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056519836713138) (lf 16846225512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112710479093899) (lf 864785697394393132) (lf 112710479093899) (lf 112710479093899)) (node (lf 11363716799950764785700) (lf 1144019866924613662) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 136904298930377) (lf 138550679928886) (lf 136904298930377) (lf 136904298930377)) (node (lf 1693419988130267224) (lf 1153012773199069192) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 118209782145171) (lf 1144019866924638272) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 8265006128515753967656) (lf 4362575925) (lf 4362575925)) (node (lf 15101272273) (lf 123159664394326) (lf 15101272273) (lf 15101272273)) (node (lf 3219847) (lf 91269397528596) (lf 3219847) (lf 3219847))) (node (node (lf 6641602578041397330052) (lf 7379472334386467536924) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 126457260597382) (lf 112161729380396) (lf 126457260597382) (lf 126457260597382)) (node (lf 128108474212521) (lf 1130517865209397262) (lf 128108474212521) (lf 128108474212521)) (node (lf 3506497) (lf 118758396592166) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617368583) (lf 10469531676) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 810742494416699422) (lf 1433647) (lf 1433647)) (node (lf 1777813) (lf 105565196386356) (lf 1777813) (lf 1777813)) (node (lf 16712114405) (lf 1130522267014070342) (lf 16712114405) (lf 16712114405))) (node (node (lf 1215988393071165446) (lf 819750800632234030) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 65424633258007) (lf 16912449566) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827027) (lf 112163071557696) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 8707836055084459556872) (lf 2089211) (lf 2089211))) (node (node (lf 153937533632520) (lf 14362632278) (lf 153937533632520) (lf 153937533632520)) (node (lf 16980091061) (lf 138549740404776) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 9298276029010826690656) (lf 1990819) (lf 1990819)) (node (lf 3211535) (lf 91269531746326) (lf 3211535) (lf 3211535))) (node (node (lf 127005875314855) (lf 9371729701549977747484) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027399367) (lf 9298167914032467279916) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023324234301610) (lf 747682760361295894) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490135) (lf 118761215164496) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 100066497314846) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 11677319198) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415303) (lf 136351522422836) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975031351) (lf 1130537660848177232) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 114358739894408) (lf 963869282075574307) (lf 114358739894408) (lf 114358739894408)) (node (lf 855784546461073558) (lf 7527046293573482151976) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8389369885) (lf 9371954901322555981888) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902529118) (lf 129751768203276) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10551816850382935736334) (lf 1135043456478969976) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575599) (lf 9150368781461153497132) (lf 12953575599) (lf 12953575599)) (node (lf 16443547813) (lf 1130531058946473992) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 9076734915458884042774) (lf 3490079) (lf 3490079))) (node (node (lf 57727112241161) (lf 9150404801462079504412) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 100067235512366) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127393965) (lf 891802896575283236) (lf 139104127393965) (lf 139104127393965)) (node (lf 3309923) (lf 17181769832) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1153052359779008582) (lf 1335431)) (node (lf 11745468587) (lf 117658213859356) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 8265060175009817395246) (lf 130306155323533) (lf 130306155323533)) (node (lf 909417) (lf 1130533259983028262) (lf 909417) (lf 909417))) (node (node (lf 7453250302387237781643) (lf 819747502097350696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 963870381587218462) (lf 12282405043) (lf 12282405043)) (node (lf 6510288969) (lf 7896107283534492270646) (lf 6510288969) (lf 6510288969)) (node (lf 9372063017957968232630) (lf 7969624018563054534664) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 810733704834072708) (lf 918839888039215168) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564851) (lf 9371756729744811786280) (lf 1564851) (lf 1564851)) (node (lf 139653010940118) (lf 138552156323916) (lf 139653010940118) (lf 139653010940118)) (node (lf 141304224751841) (lf 7969930266636251168782) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 88253503491431971867082756) (lf 6420223628153316507676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 7379562415175108132908) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1062934733606715404) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 17181212708) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 783715955829489692) (lf 9076843038133824847960) (lf 10000375941)) (node (lf 95119232770189) (lf 783718697226534942) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 9298276001523035996206) (lf 1728659) (lf 1728659)) (node (lf 68727597867061) (lf 16846274670) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13758472325) (lf 11544059948) (lf 13758472325) (lf 13758472325)) (node (lf 134702322573461) (lf 1117002666804314142) (lf 134702322573461) (lf 134702322573461)) (node (lf 761931) (lf 9371909859828724056118) (lf 761931) (lf 761931)) (node (lf 141303956299993) (lf 127552476479496) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 117659959222418) (lf 1135017068199903304) (lf 117659959222418) (lf 117659959222418)) (node (lf 4094074925) (lf 8265042157312772997160) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 136354475212896) (lf 843877) (lf 843877)) (node (lf 3449251) (lf 129752305074196) (lf 3449251) (lf 3449251))) (node (node (lf 8412526040113556504708) (lf 9150359765465805717532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852103) (lf 9298077842039919706156) (lf 48933703852103) (lf 48933703852103)) (node (lf 1049465172316979368) (lf 1130534357884059662) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3211591) (lf 17181229094) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4765048839) (lf 1008892084880957468) (lf 4765048839) (lf 4765048839)) (node (lf 3154436111) (lf 918828887084204062) (lf 3154436111) (lf 3154436111)) (node (lf 2007189) (lf 109963242962996) (lf 2007189) (lf 2007189)) (node (lf 139104664461493) (lf 1130534361642156102) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745222791) (lf 11678277678) (lf 11745222791) (lf 11745222791)) (node (lf 11437512784544503578662) (lf 1135024762163740702) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728715) (lf 9298077853035035983936) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347548) (lf 1153051256106614792) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269907) (lf 16643981379) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 9371909852132142661672) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 698134917183275016) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 114359276273686) (lf 3424537) (lf 3424537))) (node (node (lf 127005338427527) (lf 98966515908636) (lf 127005338427527) (lf 127005338427527)) (node (lf 119311039013063) (lf 9372080991117006307372) (lf 119311039013063) (lf 119311039013063)) (node (lf 8389501029) (lf 891797948437413910) (lf 8389501029) (lf 8389501029)) (node (lf 3490139) (lf 135253889826896) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11342520455) (lf 112155286593566) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664260750) (lf 1135002771930857502) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 118211661586583) (lf 9150548929844295155764) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775538359) (lf 1130531064315183192) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12013723795) (lf 1008905283517022260) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220062870) (lf 9297933724652820332584) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810637) (lf 112163608428616) (lf 1810637) (lf 1810637)) (node (lf 115457101795695841518534718) (lf 7969930265536739541004) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1581213) (lf 1144052854756982908) (lf 1581213) (lf 1581213)) (node (lf 17114325167) (lf 7084360466799689891884) (lf 17114325167) (lf 17114325167)) (node (lf 7047274567) (lf 1098963530357309448) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 8781623039076013375510) (lf 3227941) (lf 3227941))) (node (node (lf 7046766601) (lf 7527136358968959959068) (lf 7046766601) (lf 7046766601)) (node (lf 13758980235) (lf 9297978763947629002798) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930401964) (lf 1130531060825522212) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3457393) (lf 17181802604) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 729663413244969092) (lf 3383707) (lf 8781623070961850581072) (lf 729663413244969092)) (node (lf 15772016811) (lf 139648446742556) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132620) (lf 117659421818926) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 860241) (lf 140748629696550) (lf 860241) (lf 860241))) (node (node (lf 42333143932933) (lf 1116985077504344104) (lf 42333143932933) (lf 42333143932933)) (node (lf 16308953267) (lf 1144014369366392862) (lf 16308953267) (lf 16308953267)) (node (lf 14564384969) (lf 7896125297933001785398) (lf 14564384969) (lf 14564384969)) (node (lf 2039929) (lf 7674512142180183867400) (lf 2039929) (lf 2039929))) (node (node (lf 2080563207) (lf 963875884313002048) (lf 2080563207) (lf 2080563207)) (node (lf 1466539) (lf 7896026211044618059816) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348696) (lf 9298122895628379537484) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1157564759124410592) (lf 1153052356020912142) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 95119098552453) (lf 7895963154052764991516) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821732469624815622) (lf 8265006130714777223212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032745) (lf 1107970729880502284) (lf 8121032745) (lf 8121032745)) (node (lf 3391803) (lf 8560262117887677497380) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1220741) (lf 819744752848519196) (lf 8781713156148537688168) (lf 1220741)) (node (lf 130304812884133) (lf 900812289282998302) (lf 130304812884133) (lf 130304812884133)) (node (lf 1777875) (lf 7527091336166825705524) (lf 1777875) (lf 1777875)) (node (lf 16712114419) (lf 16510050422) (lf 16712114419) (lf 16712114419))) (node (node (lf 95118293049477) (lf 1116987276527599660) (lf 95118293049477) (lf 95118293049477)) (node (lf 846776247694688404) (lf 963882476215304222) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 778267) (lf 9298276005921082507318) (lf 778267) (lf 778267)) (node (lf 136905641238745) (lf 7674737322161552801800) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1543675913) (lf 13690830915) (lf 1543675913) (lf 1543675913)) (node (lf 8389107757) (lf 7896125290236420390952) (lf 8389107757) (lf 8389107757)) (node (lf 1925349) (lf 139654620758136) (lf 1925349) (lf 1925349)) (node (lf 3383707) (lf 1153030366190682132) (lf 3383707) (lf 3383707))) (node (node (lf 56628540203047) (lf 6715398554930970476572) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 136350985551916) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449976939) (lf 10403086356) (lf 7449976939) (lf 7449976939)) (node (lf 3457353) (lf 1153035864956862502) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355786375) (lf 1144000075715338268) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810471) (lf 1116987273641295902) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106488855) (lf 9371846808334429126708) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 972891879123910736) (lf 2023543) (lf 2023543))) (node (node (lf 14026924173) (lf 1144009973803499566) (lf 14026924173) (lf 14026924173)) (node (lf 93696104730988573316399126) (lf 1144037459110920222) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1663131) (lf 136352327729216) (lf 1663131) (lf 1663131)) (node (lf 141304224719085) (lf 6051207673089068548108) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164980977407000588) (lf 1117010363385823299) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523358271) (lf 9372080988917983051816) (lf 8523358271) (lf 8523358271)) (node (lf 15906709733) (lf 16845438984) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 130851950936086) (lf 3375389) (lf 3375389))) (node (node (lf 8486322021408760414342) (lf 9297969746852769595420) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147913) (lf 98967723868206) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792429645) (lf 1071941933532561430) (lf 68726792429645) (lf 68726792429645)) (node (lf 3408225) (lf 130856380121176) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13490004101) (lf 123156241842206) (lf 13490004101) (lf 13490004101)) (node (lf 385069) (lf 900818886352863262) (lf 385069) (lf 385069)) (node (lf 9076798002144061571270) (lf 9298167918430513791028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775440087) (lf 140751985139800) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1946329107) (lf 1144013272338382900) (lf 1946329107) (lf 1946329107)) (node (lf 499739) (lf 7084333443002902364200) (lf 499739) (lf 499739)) (node (lf 14832738461) (lf 136352864600136) (lf 14832738461) (lf 14832738461)) (node (lf 141304358887615) (lf 6051207674188580175886) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15033958556) (lf 783712100156686364) (lf 15033958556) (lf 15033958556)) (node (lf 17248559293) (lf 7896017206044386557996) (lf 17248559293) (lf 17248559293)) (node (lf 7449927719) (lf 738675560435449868) (lf 7449927719) (lf 7449927719)) (node (lf 3227943) (lf 1153052356557783062) (lf 3227943) (lf 3227943))) (node (node (lf 128104447402121) (lf 9150449837458353291292) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162573) (lf 7896071250339426730030) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773485231) (lf 1130534359360454692) (lf 140203773485231) (lf 140203773485231)) (node (lf 3277173) (lf 7969930297422576746566) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 8560262136579375169606) (lf 77978150488493595035746308)) (node (lf 1044928033423917192) (lf 9371846795140289593372) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124504285802504204) (lf 7527172397661583638574) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139654017663150) (lf 891803996086911014) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 2885787659) (lf 138546787147806) (lf 2885787659) (lf 2885787659)) (node (lf 368681) (lf 1116991671687872542) (lf 368681) (lf 368681)) (node (lf 9076798001593970114710) (lf 7527136373262611120182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 1099005862830047336) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99516339626131) (lf 963870386754863158) (lf 99516339626131) (lf 99516339626131)) (node (lf 417835) (lf 9297942731852075089960) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 9298122893429356281928) (lf 6510338079) (lf 6510338079)) (node (lf 9408965512754617893054) (lf 7305649321597894688782) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 417827) (lf 918820090991067164) (lf 417827) (lf 417827)) (node (lf 1679561) (lf 7527091331768779194412) (lf 1679561) (lf 1679561)) (node (lf 16577798375) (lf 891797947766325260) (lf 16577798375) (lf 16577798375)) (node (lf 3260715) (lf 108862657576996) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409392645) (lf 136350381572163) (lf 1153049061915164752) (lf 1409392645)) (node (lf 24741897609229) (lf 9150593952646429409308) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223433) (lf 8265105211006091182126) (lf 6510223433) (lf 6510223433)) (node (lf 16577880275) (lf 14496784472) (lf 16577880275) (lf 16577880275))) (node (node (lf 11610988683) (lf 810742501865848876) (lf 11610988683) (lf 11610988683)) (node (lf 33538661720085) (lf 1008911876090232862) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101272265) (lf 117659958689846) (lf 15101272265) (lf 15101272265)) (node (lf 1693419988264583272) (lf 1153003977105915912) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 47832446984211) (lf 1135012670153392192) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056347) (lf 7527136365566029725736) (lf 2056347) (lf 2056347)) (node (lf 15101321425) (lf 9298276018015710412876) (lf 15101321425) (lf 15101321425)) (node (lf 3162371) (lf 90169885884436) (lf 3162371) (lf 3162371))) (node (node (lf 125906229502117) (lf 6420241642551826022428) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044231) (lf 9150485875051465343020) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608430249) (lf 16845488142) (lf 128108608430249) (lf 128108608430249)) (node (lf 3408193) (lf 1153052357497307172) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 900805692213452828) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763674252) (lf 1134999473395925022) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16443482329) (lf 9297978767246163886132) (lf 16443482329) (lf 16443482329)) (node (lf 139104933028069) (lf 936857582399258694) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171471) (lf 810743593928343587) (lf 1171471) (lf 1171471)) (node (lf 1098981675319459988) (lf 14362001438) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810635) (lf 8265042170506912530496) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 8560226073697495678984) (lf 1024123) (lf 1024123))) (node (node (lf 153937533648916) (lf 1144026466477916236) (lf 153937533648916) (lf 153937533648916)) (node (lf 16980123837) (lf 117659019165736) (lf 16980123837) (lf 16980123837)) (node (lf 1892515) (lf 9298276023513268551766) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 90170020102166) (lf 3195149) (lf 3195149))) (node (node (lf 96218610196615) (lf 8264925057125391384604) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745161) (lf 9298122878036193493036) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 1044920335634071572) (lf 16040943819) (lf 16040943819)) (node (lf 3359063) (lf 130855172161606) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355901063) (lf 95662008287262) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 864786790262095902) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151126) (lf 9371864822732938641460) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975260759) (lf 1071971070926241872) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14026907785) (lf 12080021539) (lf 14026907785) (lf 14026907785)) (node (lf 135802505322663) (lf 6641602578033813061672) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321693) (lf 9371909865326282195008) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513899808129212) (lf 7969732107153134878732) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12684861581) (lf 1117015863829921888) (lf 12684861581) (lf 12684861581)) (node (lf 8523341871) (lf 7527055302971760164908) (lf 8523341871) (lf 8523341871)) (node (lf 1941733) (lf 972862740790706184) (lf 1941733) (lf 1941733)) (node (lf 3359007) (lf 7969885235038023893014) (lf 3359007) (lf 3359007))) (node (node (lf 57727112241189) (lf 100066027552796) (lf 57727112241189) (lf 57727112241189)) (node (lf 14564270217) (lf 7084369475098456277038) (lf 14564270217) (lf 14564270217)) (node (lf 139104127590605) (lf 747687708499165220) (lf 139104127590605) (lf 139104127590605)) (node (lf 3539297) (lf 130857453863016) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 9076843028238220197958) (lf 1335429)) (node (lf 3154485291) (lf 9150503880653881835548) (lf 3154485291) (lf 3154485291)) (node (lf 130305886871693) (lf 9371846805035894243374) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976913) (lf 972868789379727398) (lf 7449976913) (lf 7449976913))) (node (node (lf 11476787339) (lf 783718705078321192) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 900819985864507422) (lf 1466419) (lf 1466419)) (node (lf 5973401673) (lf 9150449851752004452406) (lf 5973401673) (lf 5973401673)) (node (lf 135805189939383) (lf 1130537662861443182) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10537312389) (lf 1135007169977540662) (lf 10537312389) (lf 10537312389)) (node (lf 1548459) (lf 8264952085320225423400) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 117661435084876) (lf 15101321431) (lf 15101321431)) (node (lf 141304358969569) (lf 114358739402766) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1466531) (lf 1116978477548159004) (lf 1466531) (lf 1466531)) (node (lf 1876173) (lf 9150404810258172526636) (lf 1876173) (lf 1876173)) (node (lf 16040911047) (lf 972862741059141644) (lf 16040911047) (lf 16040911047)) (node (lf 3391797) (lf 129753378816036) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 756690503801831452) (lf 1153056758496673872) (lf 10000343173)) (node (lf 7315234853) (lf 9372062967922403770396) (lf 7315234853) (lf 7315234853)) (node (lf 123159329734856) (lf 9150593962542034059310) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007157) (lf 15838961772) (lf 2007157) (lf 2007157))) (node (node (lf 112711552835723) (lf 900814494413422636) (lf 112711552835723) (lf 112711552835723)) (node (lf 11363716799950764785684) (lf 918844280247222302) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1117015867454570696) (lf 139650191573046) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 141303956300021) (lf 108860778528776) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 118209782145159) (lf 918844280247222339) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 9371810772940340330536) (lf 4362575917) (lf 4362575917)) (node (lf 17248821465) (lf 136353804124246) (lf 17248821465) (lf 17248821465)) (node (lf 3227907) (lf 108861583835156) (lf 3227907) (lf 3227907))) (node (node (lf 8412526040113757855906) (lf 7527046286976412385308) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575462789254) (lf 7896125292435443646508) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136904835670185) (lf 972862741193359374) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522881) (lf 127554489745446) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764852231) (lf 963859940924637212) (lf 4764852231) (lf 4764852231)) (node (lf 3154468903) (lf 819749693805658142) (lf 3154468903) (lf 3154468903)) (node (lf 16443449493) (lf 8265006135112823734324) (lf 16443449493) (lf 16443449493)) (node (lf 136905641205941) (lf 1044943975603830854) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1215997189164187654) (lf 864786796906020910) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 65425170161703) (lf 17046683678) (lf 65425170161703) (lf 65425170161703)) (node (lf 1827019) (lf 7896125303430559924288) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 8781623031379431981064) (lf 2056435) (lf 2056435))) (node (node (lf 237595) (lf 14362001475) (lf 237595) (lf 237595)) (node (lf 12684992669) (lf 139649252048936) (lf 12684992669) (lf 12684992669)) (node (lf 1089999768121016482) (lf 9372063005305799114848) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3244303) (lf 8781397859094644441110) (lf 3244303) (lf 3244303))) (node (node (lf 127004935774343) (lf 6715425576528734748700) (lf 127004935774343) (lf 127004935774343)) (node (lf 14564270279) (lf 9371954890327439704108) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 10403102742) (lf 1941613) (lf 1941613)) (node (lf 3539287) (lf 127557308317776) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4899020807) (lf 105564055535646) (lf 4899020807) (lf 4899020807)) (node (lf 855780147877691534) (lf 963865983540641822) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441649815) (lf 138550545711156) (lf 119311441649815) (lf 119311441649815)) (node (lf 113038991888536552793096246) (lf 1107999867945271376) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1543675923) (lf 963869287243235380) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161190) (lf 94569274638376) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843421) (lf 9298276011418640646208) (lf 1843421) (lf 1843421)) (node (lf 14093884496544902529086) (lf 17181016076) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10551960965571011592206) (lf 1135043453861691459) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114341567) (lf 9297942734051098345516) (lf 17114341567) (lf 17114341567)) (node (lf 1876133) (lf 1130533257969762312) (lf 1876133) (lf 1876133)) (node (lf 3522847) (lf 1153035863883120662) (lf 3522847) (lf 3522847))) (node (node (lf 2751766537) (lf 9297978754052024352796) (lf 2751766537) (lf 2751766537)) (node (lf 8560262142083443769480) (lf 7896026214343152943150) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1135037413930598604) (lf 1130512369127571492) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3178857) (lf 130857722298476) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 1153056757825585222) (lf 1204363)) (node (lf 11611234443) (lf 123155772080156) (lf 11611234443) (lf 11611234443)) (node (lf 15906611405) (lf 9150503890549486485550) (lf 15906611405) (lf 15906611405)) (node (lf 909393) (lf 1071947981182058534) (lf 909393) (lf 909393))) (node (node (lf 1155085) (lf 11275624488) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 1008906378532012062) (lf 12148170899) (lf 12148170899)) (node (lf 8120967257) (lf 9150485880549023481910) (lf 8120967257) (lf 8120967257)) (node (lf 9150697582724241866934) (lf 6124985639985762959368) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 918839882200670272) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 7379517376979811090472) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 139651667968076) (lf 1843297) (lf 1843297)) (node (lf 141304224751809) (lf 8781587005880947834894) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 88255274378863047984037892) (lf 7379454319987958022172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504451858498) (lf 7527136367765052981292) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15503777959) (lf 1130533258238197772) (lf 15503777959) (lf 15503777959)) (node (lf 3408183) (lf 7969885242734605287460) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074117765) (lf 783712101566103580) (lf 1153049062452035672) (lf 11074117765)) (node (lf 130303739125925) (lf 810740295393411102) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309215443) (lf 9372062977818008420398) (lf 16309215443) (lf 16309215443)) (node (lf 13724936103172250681444) (lf 16375832692) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11611119757) (lf 963864889196724268) (lf 11611119757) (lf 11611119757)) (node (lf 103915996881045) (lf 1135017065582231582) (lf 103915996881045) (lf 103915996881045)) (node (lf 761883) (lf 9150593966940080570422) (lf 761883) (lf 761883)) (node (lf 136905775456473) (lf 129751499767816) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 963870385950048390) (lf 1135017065582231619) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074909) (lf 9150485872852442087464) (lf 4094074909) (lf 4094074909)) (node (lf 843811) (lf 138553498501216) (lf 843811) (lf 843811)) (node (lf 3482023) (lf 130851816718356) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 9297933718055750565916) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 9371864818334892130348) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150634525732254580904) (lf 1107970730014720014) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227975) (lf 7969930279830390702118) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9597689991) (lf 1116978477548462108) (lf 9597689991) (lf 9597689991)) (node (lf 7449468967) (lf 11543085086) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269854691476) (lf 7896107282434980642868) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16980549813) (lf 1130537660177088582) (lf 16980549813) (lf 16980549813))) (node (node (lf 95667109314694) (lf 1008901984982138926) (lf 95667109314694) (lf 95667109314694)) (node (lf 11437512784544503578646) (lf 1144031961552699422) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056403) (lf 9371864829330008408128) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347516) (lf 1153052355618258952) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1269899) (lf 16912449603) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 9150593959243499175976) (lf 4362592311) (lf 4362592311)) (node (lf 7852630117) (lf 738675560167014408) (lf 7852630117) (lf 7852630117)) (node (lf 3473689) (lf 118757322850326) (lf 3473689) (lf 3473689))) (node (node (lf 6715398561535624495238) (lf 7896017197248293535772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107132035271) (lf 6715425586424339398702) (lf 128107132035271) (lf 128107132035271)) (node (lf 8389501005) (lf 936833944711200790) (lf 8389501005) (lf 8389501005)) (node (lf 3539291) (lf 17181573200) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13490004103) (lf 112155286855710) (lf 13490004103) (lf 13490004103)) (node (lf 1071961176664227982) (lf 1144009971319816222) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804653068487) (lf 9298122882434240004148) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672231) (lf 1071975468972752984) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14161207443) (lf 1116991674574110772) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 9371720700947792756776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2072797) (lf 9371864833728054919240) (lf 2072797) (lf 2072797)) (node (lf 141304358953199) (lf 8707800028486463782924) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1843357) (lf 1144052852273938499) (lf 1843357) (lf 1843357)) (node (lf 1581121) (lf 7379508371979579588652) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 140747891343368) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 9076843001849941131286) (lf 3309861) (lf 3309861))) (node (node (lf 10920940888539839889416) (lf 105563585773596) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 15772246155) (lf 9371765740242601426990) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413527748780) (lf 1062939682415673380) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3482023) (lf 17181818990) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1089541) (lf 3408255) (lf 9076770976141740277840) (lf 1089541)) (node (lf 15771984011) (lf 8265105201110486532124) (lf 15771984011) (lf 15771984011)) (node (lf 1712209) (lf 123156980039726) (lf 1712209) (lf 1712209)) (node (lf 1657385143260479568) (lf 13288824902) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 42334217805837) (lf 1134999476013858856) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308920467) (lf 900825483422728222) (lf 16308920467) (lf 16308920467)) (node (lf 16711885015) (lf 8265060179407863906358) (lf 16711885015) (lf 16711885015)) (node (lf 66528440393833) (lf 82472499068936) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691241495) (lf 963875879145463872) (lf 3691241495) (lf 3691241495)) (node (lf 1466523) (lf 8264961092519480180776) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 9371909871923351961676) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1157564759124410560) (lf 6051207677487115059220) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 125905692598437) (lf 8264898035527627112476) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504384708614) (lf 9371810775139363586092) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047028777) (lf 698140415144149006) (lf 7047028777) (lf 7047028777)) (node (lf 3440955) (lf 8707836070477622345764) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1351813) (lf 819740898585133084) (lf 1153051262549065832) (lf 1351813)) (node (lf 130303739076749) (lf 918826688060915742) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443449555) (lf 100067638165556) (lf 16443449555) (lf 16443449555)) (node (lf 136905641320629) (lf 16846340214) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 112710479093893) (lf 1135001675037114412) (lf 112710479093893) (lf 112710479093893)) (node (lf 1098981675319574692) (lf 1008918473160097822) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 680011) (lf 9372062982216054931510) (lf 680011) (lf 680011)) (node (lf 141303956185305) (lf 7969885227341442498568) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5972877333) (lf 963882476215304259) (lf 5972877333) (lf 5972877333)) (node (lf 8389107741) (lf 8265060171711282511912) (lf 8389107741) (lf 8389107741)) (node (lf 1990885) (lf 139654889193596) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 7969930269934786052116) (lf 3178761) (lf 3178761))) (node (node (lf 88859811084653856798556166) (lf 7379481341585722294300) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 138550008840236) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960491) (lf 9933119508) (lf 7449960491) (lf 7449960491)) (node (lf 3391821) (lf 8781623047872106397734) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10134610055) (lf 92369915805726) (lf 10134610055) (lf 10134610055)) (node (lf 61026049810447) (lf 1135001672419213342) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426915254295) (lf 112162266251316) (lf 65426915254295) (lf 65426915254295)) (node (lf 69827109511271) (lf 1130522267685158992) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1171593) (lf 819754099167117364) (lf 1171593) (lf 1171593)) (node (lf 100617327796375) (lf 1135043453861691422) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956932425629850) (lf 138551351017536) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224653533) (lf 82472767504396) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10478164998020038606868) (lf 1135024764781297750) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309039) (lf 6641611587432091074604) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 891797947497889800) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 134150485868566) (lf 3391773) (lf 3391773))) (node (node (lf 8486322024707295297670) (lf 9371756723147742019612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564335817) (lf 7896017207143898185774) (lf 14564335817) (lf 14564335817)) (node (lf 68726792233005) (lf 1130534358420930582) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440993) (lf 134154915053656) (lf 3440993) (lf 3440993)))) (node (node (node (lf 110512261111941) (lf 123151745310750) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362461225) (lf 918833285130780702) (lf 4362461225) (lf 4362461225)) (node (lf 8191327264458147414166) (lf 9371954894725486215220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775440055) (lf 140751984877656) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 29139004465171) (lf 1144013269854871604) (lf 29139004465171) (lf 29139004465171)) (node (lf 1007677) (lf 7379481348182792060968) (lf 1007677) (lf 1007677)) (node (lf 16980353181) (lf 138551887888456) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099734106334) (lf 6124994650483552600078) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1335331) (lf 810733698323562524) (lf 1335331) (lf 1335331)) (node (lf 140750441922748) (lf 8264952087519248678956) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986798663) (lf 1130493675819008012) (lf 7986798663) (lf 7986798663)) (node (lf 3309863) (lf 1153056754604359702) (lf 3309863) (lf 3309863))) (node (node (lf 128104447385737) (lf 9298023790048298139676) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124504285802504266) (lf 8265006131814288850990) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 140203773452463) (lf 1098968479434702884) (lf 140203773452463) (lf 140203773452463)) (node (lf 3252619) (lf 8560226107782356140102) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 1106053) (lf 3539321) (lf 8707836089169320017990) (lf 1106053)) (node (lf 127554691580040) (lf 112160655638556) (lf 127554691580040) (lf 127554691580040)) (node (lf 130306155323595) (lf 109962840309806) (lf 130306155323595) (lf 130306155323595)) (node (lf 139654017630382) (lf 1130512369261789222) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 9597722763) (lf 139648916504606) (lf 9597722763) (lf 9597722763)) (node (lf 532525) (lf 1135006070465789982) (lf 532525) (lf 532525)) (node (lf 1777753) (lf 105565330604086) (lf 1777753) (lf 1777753)) (node (lf 140204310323415) (lf 1108013062084804712) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10537312403) (lf 1008906383028650038) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558540946620442) (lf 9371729708147047514152) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 9150593976835685220424) (lf 8523604055) (lf 8523604055)) (node (lf 141304359002361) (lf 8560027918612425900046) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1351843) (lf 10469228572) (lf 1351843) (lf 1351843)) (node (lf 13758963845) (lf 100067101294636) (lf 13758963845) (lf 13758963845)) (node (lf 15638257863) (lf 1130512367516958732) (lf 15638257863) (lf 15638257863)) (node (lf 3244337) (lf 114360215797796) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 89620666892316) (lf 1153051260938453072) (lf 2483134469)) (node (lf 59926403964965) (lf 9298167905236374257692) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027432137) (lf 9150548926545760272430) (lf 14027432137) (lf 14027432137)) (node (lf 16577880243) (lf 16846094424) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758472331) (lf 819749701120606252) (lf 13758472331) (lf 13758472331)) (node (lf 64324987297813) (lf 1116998268757737502) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711950553) (lf 123157516910646) (lf 16711950553) (lf 16711950553)) (node (lf 1693419988264583256) (lf 90169080578056) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 30238650327047) (lf 1135012667535679552) (lf 30238650327047) (lf 30238650327047)) (node (lf 9224227824150015983770) (lf 105564391079976) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17248821471) (lf 9372062994310682837068) (lf 17248821471) (lf 17248821471)) (node (lf 3187075) (lf 7305649324896429572116) (lf 3187075) (lf 3187075))) (node (node (lf 125905692565637) (lf 6641602571436743295004) (lf 125905692565637) (lf 125905692565637)) (node (lf 126458200129735) (lf 9298059827641410191404) (lf 126458200129735) (lf 126458200129735)) (node (lf 136904835899593) (lf 891797947900542990) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440961) (lf 9076897052742051069988) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 918820090991370268) (lf 4764803079) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 1144006672784883742) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832836757) (lf 9371765743541136310324) (lf 14832836757) (lf 14832836757)) (node (lf 16980582645) (lf 1130517868967493702) (lf 16980582645) (lf 16980582645))) (node (node (lf 25840603750411) (lf 810743601377476654) (lf 25840603750411) (lf 25840603750411)) (node (lf 1499191) (lf 15033171998) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 9150485886046581620800) (lf 2056413) (lf 2056413)) (node (lf 1040507) (lf 1153035862943596552) (lf 1040507) (lf 1040507))) (node (node (lf 1261056275651919880) (lf 1144026463994478659) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12685058221) (lf 123156577386536) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 9372062999808240975958) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 7305649325995941199894) (lf 3244301) (lf 3244301))) (node (node (lf 127005338443943) (lf 9150368772665060474908) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101532535098593321030) (lf 9371909854331165917228) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16040943787) (lf 1130537656821645332) (lf 16040943787) (lf 16040943787)) (node (lf 3408215) (lf 135253218738246) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13356032135) (lf 98966985670686) (lf 13356032135) (lf 13356032135)) (node (lf 105015105872015) (lf 900815587817930782) (lf 105015105872015) (lf 105015105872015)) (node (lf 103367511432038939215052822) (lf 117659824472116) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826975260727) (lf 1130534362313244752) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1712269) (lf 12080930868) (lf 1712269) (lf 1712269)) (node (lf 135802505322647) (lf 7084324435803647606824) (lf 135802505322647) (lf 135802505322647)) (node (lf 8389369933) (lf 9150593972437638709312) (lf 8389369933) (lf 8389369933)) (node (lf 9335178535360133824700) (lf 8560027917512914272268) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14832345229) (lf 1135030262339436640) (lf 14832345229) (lf 14832345229)) (node (lf 8523341855) (lf 7895990184446622285868) (lf 8523341855) (lf 8523341855)) (node (lf 15906676901) (lf 1130522262853320712) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 8560181045397803286550) (lf 3408159) (lf 3408159))) (node (node (lf 2751782921) (lf 7896026204447548293148) (lf 2751782921) (lf 2751782921)) (node (lf 15638012041) (lf 7379517380278345973806) (lf 15638012041) (lf 15638012041)) (node (lf 139104127590573) (lf 11007123492) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195235) (lf 134155988795496) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1153049061244076102) (lf 1138823)) (node (lf 3154468875) (lf 9298077833243826683932) (lf 3154468875) (lf 3154468875)) (node (lf 15906513101) (lf 112161863598126) (lf 15906513101) (lf 15906513101)) (node (lf 909421) (lf 1044926383417786406) (lf 909421) (lf 909421))) (node (node (lf 13624270987) (lf 810740302842593320) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 918834384642424862) (lf 3691421747) (lf 3691421747)) (node (lf 8120901719) (lf 9371810780636921724982) (lf 8120901719) (lf 8120901719)) (node (lf 9372063017957968363734) (lf 1108016360619688046) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12147990677) (lf 1144014371850010678) (lf 12147990677) (lf 12147990677)) (node (lf 1548443) (lf 9150395800859894513704) (lf 1548443) (lf 1548443)) (node (lf 17114603743) (lf 123158993305676) (lf 17114603743) (lf 17114603743)) (node (lf 141304358969537) (lf 129751902421006) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1351717) (lf 1134992876326076444) (lf 1351717) (lf 1351717)) (node (lf 1679493) (lf 9297978762848117375020) (lf 1679493) (lf 1679493)) (node (lf 16040911015) (lf 1044920335097200652) (lf 16040911015) (lf 16040911015)) (node (lf 3424565) (lf 134151425392676) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 774708756574732316) (lf 8707908156658962727000) (lf 11074084997)) (node (lf 7315234829) (lf 9372080982320913285148) (lf 7315234829) (lf 7315234829)) (node (lf 1761491) (lf 9298167915131978907694) (lf 1761491) (lf 1761491)) (node (lf 68727597867123) (lf 16846258284) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537246853) (lf 918828892922937388) (lf 10537246853) (lf 10537246853)) (node (lf 11363716799950764670996) (lf 13422362654) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 778333) (lf 8265105215404137693238) (lf 778333) (lf 778333)) (node (lf 136905775554793) (lf 114358336749576) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100065692762246) (lf 13422362691) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362575901) (lf 109962437656616) (lf 4362575901) (lf 4362575901)) (node (lf 17248821457) (lf 138552827412566) (lf 17248821457) (lf 17248821457)) (node (lf 3293443) (lf 114359142055956) (lf 3293443) (lf 3293443))) (node (node (lf 8412490009117514285188) (lf 94568469331996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 126458200121478) (lf 8265060173910305767468) (lf 126458200121478) (lf 126458200121478)) (node (lf 1117020816129425608) (lf 1044920335231418382) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3547567) (lf 129753513033766) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 963856087936163868) (lf 2617434119) (lf 2617434119)) (node (lf 3154468879) (lf 864785690750451742) (lf 3154468879) (lf 3154468879)) (node (lf 2007261) (lf 9298023803242437673012) (lf 2007261) (lf 2007261)) (node (lf 16712114357) (lf 1130531063107223622) (lf 16712114357) (lf 16712114357))) (node (node (lf 1215997190170861574) (lf 900815593925050414) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 65424633159703) (lf 1008923970718318622) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056415) (lf 8265060184905422045248) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 1153040260990173192) (lf 2056427) (lf 2056427))) (node (node (lf 253979) (lf 15033172035) (lf 253979) (lf 253979)) (node (lf 16980091053) (lf 8265105207707556298792) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 9372081019704308629600) (lf 7315726437) (lf 7315726437)) (node (lf 3375385) (lf 1153012774138593302) (lf 3375385) (lf 3375385))) (node (node (lf 100617059360903) (lf 7084360458003596869660) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638012103) (lf 9298276000423524368428) (lf 15638012103) (lf 15638012103)) (node (lf 8389501035) (lf 10067337238) (lf 8389501035) (lf 8389501035)) (node (lf 3359067) (lf 129756331606096) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4899282953) (lf 105557613084702) (lf 4899282953) (lf 4899282953)) (node (lf 1071961176664260774) (lf 1008901980485435422) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415255) (lf 139650057355316) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204444672243) (lf 1130538760359821392) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10134659219) (lf 963869282075697204) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161174) (lf 7895981175048344272936) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101305037) (lf 9372062987713613070400) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902398014) (lf 7969885229540465754124) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960982613777399830) (lf 1144050655733727352) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 9371729710346070769708) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 1071941932593037320) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 8560262110191096102934) (lf 3178789) (lf 3178789))) (node (node (lf 7046766629) (lf 9371765730346996776988) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 8264961095818015064110) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598572) (lf 972867689868099620) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3211625) (lf 134156257230956) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335435) (lf 3539325) (lf 8560262142076933308496) (lf 1335435)) (node (lf 15772000427) (lf 136349911810076) (lf 15772000427) (lf 15772000427)) (node (lf 14832738445) (lf 9298077843139431333934) (lf 14832738445) (lf 14832738445)) (node (lf 893033) (lf 1130534359494672422) (lf 893033) (lf 893033))) (node (node (lf 42333143932939) (lf 1008898681950502947) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308936883) (lf 1116992771199516702) (lf 16308936883) (lf 16308936883)) (node (lf 8120901705) (lf 9371846809433940754486) (lf 8120901705) (lf 8120901705)) (node (lf 9372063017957162926262) (lf 81372987424776) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 2080563219) (lf 12886237248) (lf 2080563219) (lf 2080563219)) (node (lf 1564827) (lf 7527091329569755938856) (lf 1564827) (lf 1564827)) (node (lf 12986944728738600517712) (lf 8265105227498765598796) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224555201) (lf 1153035863346249742) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 88255274414891845003001860) (lf 7527028272577902870556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027664485213765386246) (lf 105564659515436) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1908841) (lf 1071941932861472780) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 8560181053094384680996) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1155205) (lf 810737553593761820) (lf 1153051261475323992) (lf 1155205)) (node (lf 130303739125901) (lf 819747494782369822) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134419) (lf 9372080992216517935150) (lf 14430134419) (lf 14430134419)) (node (lf 13724918087124272316468) (lf 16846323828) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13758603405) (lf 1008900880973791267) (lf 13758603405) (lf 13758603405)) (node (lf 134702859460773) (lf 1144024264971190302) (lf 134702859460773) (lf 134702859460773)) (node (lf 778315) (lf 9298167919530025418806) (lf 778315) (lf 778315)) (node (lf 141303956283625) (lf 130851011411976) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 117659959222406) (lf 1144024267454660680) (lf 117659959222406) (lf 117659959222406)) (node (lf 8389107765) (lf 9298059825442386935848) (lf 8389107765) (lf 8389107765)) (node (lf 106994141370981130044981282) (lf 139653010145376) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 135249863294996) (lf 3514795) (lf 3514795))) (node (node (lf 30239724216359) (lf 9371720694350722990108) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 117659287601196) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129196200) (lf 140747891392526) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3293511) (lf 8560226090190170095654) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 1134996726765027356) (lf 10134560903) (lf 10134560903)) (node (lf 7449468943) (lf 963864884028997662) (lf 7449468943) (lf 7449468943)) (node (lf 1761367) (lf 9150485879449511854132) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 1107994370387132486) (lf 16443547829) (lf 16443547829))) (node (node (lf 9597722761) (lf 1116988376039227438) (lf 9597722761) (lf 9597722761)) (node (lf 11437512780695877238806) (lf 1117015860944044062) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728667) (lf 117660629778496) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675216444) (lf 1153056753664835592) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1286173) (lf 17046683715) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 9298167911833444024360) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 747682759421771784) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 127553416003606) (lf 3490073) (lf 3490073))) (node (node (lf 8486322024707362447522) (lf 8264952078723155656732) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912455614601) (lf 7084360467899201519662) (lf 114912455614601) (lf 114912455614601)) (node (lf 8389500973) (lf 1130517865746268182) (lf 8389500973) (lf 8389500973)) (node (lf 3318163) (lf 127557845188696) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261111943) (lf 1335326) (lf 110512261111943) (lf 110512261111943)) (node (lf 8781505959233624260750) (lf 819754091852234782) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609976533143) (lf 9371909858729212428340) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204444672215) (lf 1130534362850115672) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7748434236364146507923) (lf 1135006073083625524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516157) (lf 6641611585233067819048) (lf 516157) (lf 516157)) (node (lf 1810589) (lf 117661166649416) (lf 1810589) (lf 1810589)) (node (lf 141304358953183) (lf 8560262104693537964044) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 15101075613) (lf 756690501989810204) (lf 15101075613) (lf 15101075613)) (node (lf 175926223028284) (lf 7527082324569524437036) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986864231) (lf 698139315498287116) (lf 7986864231) (lf 7986864231)) (node (lf 3162407) (lf 1153049058022850582) (lf 3162407) (lf 3162407))) (node (node (lf 92919941079177) (lf 7896071240443822080028) (lf 92919941079177) (lf 92919941079177)) (node (lf 128656552321162) (lf 7527136368864564609070) (lf 128656552321162) (lf 128656552321162)) (node (lf 1957999) (lf 1130533259848810532) (lf 1957999) (lf 1957999)) (node (lf 3178869) (lf 135256305746036) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 872488965) (lf 3441023) (lf 1153040265822011472) (lf 872488965)) (node (lf 8633859947400709554314) (lf 9150548916650155622428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750395977) (lf 136351119769646) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913395) (lf 16845946950) (lf 7986913395) (lf 7986913395))) (node (node (lf 9887652997285959254020) (lf 1144006675268616232) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8929043885775664726162) (lf 918839882200645662) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709622509769) (lf 9150503894947532996662) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528440393817) (lf 7305586267904576503816) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 5838725143) (lf 1008911876090257472) (lf 5838725143) (lf 5838725143)) (node (lf 2056371) (lf 9297978760649094119464) (lf 2056371) (lf 2056371)) (node (lf 1585320401457315920) (lf 9150593979034708475980) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1157564759124213952) (lf 82473304375316) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 99517145063557) (lf 9150341751067296202780) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023060679) (lf 7527172396562072010796) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751456828358694338600) (lf 738675560569667598) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522875) (lf 8781695104366632828964) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 864780749122306076) (lf 1153052362060709992) (lf 1105927)) (node (lf 846771849111306380) (lf 11274616862) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14564352149) (lf 7896026217641687826484) (lf 14564352149) (lf 14564352149)) (node (lf 16980549875) (lf 2097307) (lf 16980549875) (lf 16980549875))) (node (node (lf 112711552835717) (lf 1135001672419401772) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098981675319574676) (lf 1117004865827602462) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 104576584825608356753915930) (lf 9372080996614564446262) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153058410315284712) (lf 8560181037701221892104) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5972877321) (lf 1117004865827602499) (lf 5972877321) (lf 5972877321)) (node (lf 12953559221) (lf 9150503887250951602216) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 9150593984532266614870) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 1153035863748902932) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120682653817520134) (lf 7527055294175667142684) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333810761) (lf 139649520484396) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 16845537300) (lf 16040960235) (lf 16040960235)) (node (lf 3457357) (lf 1153052357631524902) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208351879) (lf 94568939094046) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 1144008871808172062) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426780905495) (lf 7896125296833490157620) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511255) (lf 1044949473161969744) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14026924169) (lf 864790095440904244) (lf 14026924169) (lf 14026924169)) (node (lf 135801968418983) (lf 1144050653250650142) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 139650862661696) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 6125057699778824273932) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478164998020038606860) (lf 1135024762163740739) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309023) (lf 6715398563727063498796) (lf 4228309023) (lf 4228309023)) (node (lf 1908965) (lf 1130512367248523272) (lf 1908965) (lf 1908965)) (node (lf 3440925) (lf 135249997512726) (lf 3440925) (lf 3440925))) (node (node (lf 1384489) (lf 7084369465202851627036) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 8264952088618760306734) (lf 15638077641) (lf 15638077641)) (node (lf 139104127639757) (lf 1107970730551590934) (lf 139104127639757) (lf 139104127639757)) (node (lf 3473761) (lf 135254426697816) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13490266249) (lf 136350381572126) (lf 13490266249) (lf 13490266249)) (node (lf 385065) (lf 12080021534) (lf 385065) (lf 385065)) (node (lf 9076798002144061571222) (lf 9298276004821570879540) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775308983) (lf 1130533264412213352) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1946329093) (lf 864791194952532022) (lf 1946329093) (lf 1946329093)) (node (lf 516147) (lf 95668786282536) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 139651399532616) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106302) (lf 8781325797102559870990) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 303139) (lf 819740897712521244) (lf 303139) (lf 303139)) (node (lf 581699) (lf 9297969755648862617644) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 747682759690207244) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 91270471270436) (lf 3326247) (lf 3326247))) (node (node (lf 92919873962120) (lf 9371810766343270563868) (lf 92919873962120) (lf 92919873962120)) (node (lf 12249052440094493458444) (lf 9150449847353957941294) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 139654017663206) (lf 1107975678689460260) (lf 139654017663206) (lf 139654017663206)) (node (lf 3277175) (lf 8707800060372300988486) (lf 3277175) (lf 3277175)))))))
set_option maxRecDepth 524288 in
private def p35862 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19423c83aca3a313cc22a51cf80b60eaa8e6c3b1075543fe28190fea39707ec040474990121d228e4c02d01011e6640d8799060d471e2d4854ca33f161c8cf51a38b0a468a8c8c18103ce46428e2c55b2341470e2bc8398a383151c30151bf8b0e0f6c1d5509f8312427a8dec67f05e146ee33f8480a37300c404051b7819a1d343da51b5863609b28d9c30d04d9468e1f391a2882f00dc20b51b18a8a006a8d7c37f059e46148ca918fa31e1eda8d6c55b006e0f3c20bc4190721102e20b840b09b9467e2af919e88e311c426e51ab8b1216c28d4c66f0a99469e023857ca34b188c19342df85be0b9419347e790161f9c29b41db8312076a8d1c55f0b6946862df85f0a33f0f3c2d7519d8b7e180a8cdc581225d466623b84dca32f1d743b3457f84360c9a0dfc1810afe0b3c0df5195830216040df51938b06180a8c8c253037915f61bf857d08b20e6a8c7c7d70ef945362c586f5229a151c304518d8b3e44743f6448384aa06f2240c4810996120a8c5c06721754626217847ea30f18842b4854c809f0b3c02751858afa117c1cd51838fae1d028c0c05701010bce2c8805b07590bc6178831305e5013e0c0804ea2ff092c30247fd8ef61d363fe874ca2fb002c003812ea2f7001c098404f8aea013c0df517980c20eaa162c19f02220b06162830b058145de0a786c70a060d9c377905302dd427e033909ea2eb11ac1d3517387be45c62af85ae96e745c4627833b16e545c6198832b065a2dfa09bc4c709820dc43804133826e0044099516f8cf243ca8b6c187006a06aa2fac0ef022517ce2fa853b0be545ae18883090e121c0a8b4c5730b3d459e2b681b2a2cb110c26e51638c4219628b0c6210ad219628afc36f05d545760778130a2b73f347e8860b1f9d45662b29090832b05fc01382310329455e310914c8d2f043c15f46938d26150c34b480f860e203c4065155831207762c981dca2a70dac856479f90460c1c3d7879ea2a30b548a7c81f0f2f200c3cb514d8b161bd4348514b8d221a3c174847ca29310c43155147822611523fcc7b310161fe28a2c18b042a006a897c047225d450e009854ca28316041ccc37f07313fde7fb86a31fbd44fe1bf805307351fee3f887faa27b0a4c193513b8d3e3f5a89cc30f064208fa89bc1890b1e153289ac6070e7944ce03887718ee2202c39f47878ffa1e1a898c6070fd944be1bf83990f6301c43d888090e7944b61e183b51abd44ae109826ca2531534366862509b9449e1f185aea24b160c2d8480f90361e62398c80f0e62448e3ed851aa2430d5c1bb4801865e0dda399c7331001447e27186d2a23b20243d8511b82fe065236ac6c50da944661368602a22f1b1419b86d4a22b160c2d751138caa1b8a888c6cb0a221a2c380510f829e0d7c08e816ea21b194431f854c89670cec2ee86d8880b1f843f187aa880310042598404a2171b2427a86470dcd44261b68702a20f1194882c7c90ed11b9627c86e48e571b2437186e50c42158c2a64729800a1cac39451038b8a0fda87cc06521f14406365866f0e02132c31550ff8a3a1bc487ec8190fb143ee0a587dd0ea7200c3a950f988f216441d750f786e61c1287ac553032943ce1b886fea1e3110422784dca1df0a6c19350ed89e6106a875c64f0d8543a62c383aca1cf0a4c1764fd39f963f343508fd2a1cb11b41d750e3802a04c2382c6cb0e0943860c3803d0035437e21784dca1bb0f3c86750db842608fa6d8cdb31b62137286cd0d50fdd435e2b6803d072143564058770a1a711b41e983a8a1a30f54867c587075542660788326812705540494765a1321d92866c58d2197165413750c989d613945e550c78a0a2ee2862c015027142c68588764a18717dc13946d38d8a1b4a860c015025d42fe2df85fea17b1b2c0ee858f0b261c1285dc595075542e62c981daa16f06240ee50b581e604ba859c0ef025d42c640d87d8a15f0434083801aa15b084c13950aba1361472854c595075d429e0c4859503b94296386870f0e0e33a23a3c7fd0e8d428e385870f1a49428636486e4a13f16540ed47c590361f1284ec75d0fb5426e82c87daa133206c40647cb8fc61f2a3e4c7330f91425e1a0907aa12b1e3c401875e8dff1b2c37f50938c660cdc36b50918b7e17ba847c78f1006204a846c58b0bfd422e109826ea11316142d745b9842617a40ce82408b6f16dc29c85b8a10f150c2a385fea10b14e429d85fea1071cdc40a47f3812a173483d47358e6a1fca834c33920d1420640c880ca0eb0cd483a507f85ea0c6c13b507d83160634193507b8426091283cc3f309b941de364834f0bd61b9a3bbc6c50eed41d636284eb0c661b5a839d05f06ed1e0e3d2875d90221d72393c7270f060842838c19920df0d1c11f506d8f4a1e36408878ca0d703e43168454a0d313ac2eb86d8a0cf0a4c832c213068e0c9a831c14d09d60572830c0f90289417e82c87a48e771cec3e284648f5b0a3c16a477789d61b5a303c8090eed181630285410c0d1ce639c87aca0bb03bc00d505b885e115282cc811101d415e3d1905590361d92829c8210ed71f8c3b5481990362062828c0950489413e18582eca09b0d2415e504b868e0902824c81910361e8a3b0c50515911cde39b8760a08f0534272832f02b914860a7850506b205ba28fc521095e147a822c4231a21) (ReplayFast.packedGroup 6 0x45227c2c21b0a993e0e2a085ec9e8f033c02c90a89e0f171c76dc089043d033e0678f028383162c89340cf800a0f9c7c38f831e8e013400283b122821ee43bf858104a607043da874d019e04747a3804d000a0ec48a087b90efe160412987b50e9a03340418f071db53d1e7c3800507a20f9c8344f278a2a05ea783cf2703813c162c18f018ab616c277dc371064d3b7e08e8ca4951b421c34c478189e21b7a3a5c75d208d14d602b915c87331e6c3ad41f58c421ab48f341198b7e461a002c00500b246448fd40cb821203da002c0cb1e0e482c78291f11df6001478082c71519032e7838597000a47c40358f851e8e0dfc0268f971e862cbc0718edf010607d43c0875721d2032c3a5874d0f6a0e641cb853508b604643948025029543a6041804d023e0e5c3da874d04fe03327cbd1f1000a3d1c87491ff22821ee43bf8581009a04747cb50e9a2821ed43a6804d04a603340418edb81c63b6a7a3cf471e0d3e160ef8f471efe3e06026913a9e8f482c7c24a8d951a2ac408e8c92951b048408f8a8c9e0f3e1c783800523e23e1c9068f811e8e2cbc8fe8f830092486c8a091ff0f7204743bf8f9784a607027c0d20d000a47c47c38f470092077c0718f811f0646bc08e91fe9f07186c7c14f819f2e3e04771857521d14766598811f1475206e12981bc800b3c0c0028059103646460fd91b89037001402c83ad23b1204690980cc8ef700c4092c55f07210016002881123223e4a002d20d102247c47c39205009248640c0921b243a038c90491fd0106094c1bf80cd0e9a1ed43bd839d0382049400280250896206a90ed21b1f0e47c4902804901c64824874c08321d1486e2ba85811f2d48667c083b51f05482677383b51dc543a612987fc90233e1c904803100b643a440880809e8f3d0c0258f471e9207a489d5217983604a45f552159f1607a47bf52138e9a0012908c3910ad21152907c0ed004a020c394520d80b60ea2905c05b21d148267c283b31f11481e1f980929bdb37ac6f684dca40b3d241da8f46a0ff0dbc83f520386360bd28fbcf45059e3e428f8c03123ed3c068f88f01235e45042c087b90efe09fc0e052018ab616ca8ffc04d22821ed43a68253019d47f67cb81e91f0147de02b83a923f602040ef81fb1efe3c0c7c285810096094c8fb51fb9f0e186c7c551f98f460dda8ecd1d91f0d47de0de877b0e9a033404180e31dc13c1e30d8f06a3bf012c1298575037947667c583b51f0946be8a0918f2329413e827837ca32314b48c2c6bd095942f685e9140a29715941c8481184020eb440840a38146006a89dd1410b02094c85e5127a10e1a3a889d08723cd43d682c87d29f2b160c85f47fd819a1ff40de481190223e541da8f9aa17b1ee43bf81bca127163c0ec50698c363e5a794c6bd0fa93c9e163813290373ca41da8f2690230efc1d98f96875b16541d6480b8b26452a404c3e32371200e0c490bc8fff0ee48ef47f5808247623f8c04523211fae02991ae8fd30dfc8c247e38d3a44ea3f0c17f21e912ce36284b28faf1b2488947d58abe449a0aec14d02b905ae0a7816a82e3053c0b8419382fe064a0cbc17f032d057e0a6815e82b305340ac415b829a056a0b7c14f02dd05b60a7816c838306040e0439b86fe0e6a0dec18103791bb636386ec8de71b1c37946ef8d8e1bba375c6c70dd51f4e36290688f5f1b1484946d78d8a1b5a1cbc37f072d0e761bf839c8db31b1436c46f18d8e1bc23b6c7af0ed91d8e3d787628eb31ebc3ac47898fc61e223e8c7e30fc11f063f187c08eaf1f8c3ab472f8fae1cba3dbc7d70f6d1efe3fa87be8f771fd43dd478f90061e3a3c2c8110f091cb6408872c8f7b20443de479b90361e6a3c9c81b0f250a463f882908f9f1fc43ff474590161d12392c8090e4914de3f585368f3b1fa429b44bf8faa12fa3cdc7cf097d1e263e984be8f0b1f4425f43078f3a0c1a396c79b060d0a463c4829084231e1410840058e5a0012392c72500091cbe3978004a3eb151c2f751f38b1a0e9a8e1c04d238546560299194a34f0eec8d35167830e459a8a4c6cd229106562ab8194a283014c8a0516b8a1e45aa372c6c90dc944263659108a1a7019486940f782a603da315c6cd0c55087e0c5821e8dfb1b2c37e47018d961c02381c6cb0e0507660c481d883af06240eb416982a205a20d9c187036506c60c381b0835b061c0d641af830e06ba0eac18903a9172e36785ca8dc71b2437146e18d921b8236fc6c90dbd0a7e0c6829e8357061c0d546e78d921b9a3bbc33d0eed42e603190b888f3164423c511186e24442853c067214d41de27c9076a3e301340298f00882310441c8518d86360c5417643958ae60dfc8c68394a3df10bc23d42498e42191c38f424384860c34124446b87a20eaa1ecc58d07550bce1ec846b05e547b62df85eca0cf0b9c09744178aca105a3d0c36f20cd1dfe3d0877ea3d70fcc20d51e78b16479a8f4c51121ed42e60c482e9217105960b280c2a2eb16448ba51db86fe476a8b2c45122c9479e37a868e83bb018c0c482e903b9479616390b2a3c700ec00d51e182c2044a8efc5510d4645a28eec4ed0a61476e22d839a8907060424151d98aea46428ebc061075d47562df86f50bfd474e2e084dca1cb165487247418fae1d04038447580ce42a2238c47508e110fe21f84dc88f3)) (q (ReplayFast.packedGroup 6 0x185c72f4e69845e4ccc6c9801d061e0c8412284db02a2132418e9339031e05fc2ab81ed004e1dbc73d8f29083643441bf804722660edc734803b0586370c15389a716ee025c07d8724a1a339ec2c1806b003a43441d880eb245e4cf2868c1ed0aae009c3ba91830ee61d1c11791332432000c05083fb1b52390c1e7922e9e534ce40f68557004e1dd48c193331b2600740aa90d11e5244cc90c8047008a369c91a8e049e5339ec2c1933d077638942c18f291c7d4cf699e87d50d7a396299ec4c909ae4cf273dc1ed0aae009c3b987470b0608bc00e855d26820284001808322660ec42d792050d7639ec1dd8e1d245e368a724d3431c860f047245343876e0eec72d534183da155c00e83fb26820ec41ef83cf2266011c72153418b06481471f533f820236ea99ec03b08a94cee0aa9234a673054c0aa9337a1c2379a99ac0dd04e54cce3078e30a5fb141497e533182a60554870532f84aa079c571532d81c209ca995d32b04ae094c70a532b89b6134426484d71b4209546d8532782aa0352991c15302aa4c9a6c9cd9302a60554991822d045e4c9c6bd532982aa035412591daa64f061c00d5323861e0c841229322a64b0d641bb48af82a60554457801aa647054c0aa88b30035355e99181e103da355a991cde503ce3552990d32103de07a46f253219be207847074df58c0603841364d93861e0c84122815302aa364c00d81871bea08ac459531f823e05b23ebc4f506961f5a7a3c59500ce3d1a98ec09d02bd4c6e27190730db14c661aa82d106ee1e5c3d353178d9e4c562e284dca627062c0c4826ca6231394937530f8a061b1c0a684e50f094c362178484a617086413953098c82194c2a653078a06497c87e851aa60b14042818ce4a4bf0d8492f5303a13a1472980d0b10a3d02f605e8168a5ff134c266847ea5fb05c497dd0b10a354be627b87130c8e4bd297bc5c107ed4bd61a886e2a5e7165c10152bd89fa4af2978c56b036509d633b85110e0109c613a831504e14bbe0e182f0a5db196c38052eb86de070c974d18d04dd4b9e2b081b2a5cb1ce425f52e386e61c0a970c09508054b2e27892caa5bf17dc0da92dd86d609ba96dc59303ad4b6627187aea5af10dc07b52d5868a4282969c5f925a30d9c28586f0a59f0a3c16852cd8b361aaa93dc0f924f54b2e38b90a0a593139c36c52c78d8e1984147879f0ddd430e06290c2a58b159c0d6508f8cf21c023cac72d0f2a0b42155d08f05554b0e0e1826ea5830a3c15552bf8ad6159c373525f8a06497a95ec351214112ce27384b2a5770c1411182aaa5731c4c95bc6490dc54ad62878704a567073c8af52b18e5e14da944c50725114abe1ad86eea55b1f2c23248058fa22012955c199052a0aea947c4f1069e143c384837121421c0438185e1251d4a9605892a4a553084c1b98272a54f17e437852a5814a006a951c19903fd4a8614982bea53f191c94b529d8a16498294dc4552533134c20d5297869e1c4c27886e28f831f041fe529585aa453e8a786eea5271e5c3b452918b1e075a947c58b0e554a3640c86f0a517073c069826c900f1ce440352898cbe1bba943c23f250b159c0d85283867a13ac2e686d8a503066493f86db048149fe0cc82bca4fb10bc23e527b8c5a0afa93cc0f9058149de02f801aa49314f49245275902a1f4428b4a8d8b162a32939c4890a3d49c68298170a4df04040ae526da0b21eba048c245012217241fb526b86360902934d0810dad499e1b58272887b10f426e52658cd61bba931c12105a949861b0925f8cc21bba92ed0851f41496e2c481d68d4b1a943998812a4b31d440a147cb8f96208292bc591239d1f063e08814a4ab204c39986aaa4a70fdc26e47518eba1d42928c23f249f085c2f6524d88aa492e01d914aa493151c2f65247807206aa922c1150cb60bba921c1c304d949062b081aca47f01941d4520b8ac200bc0d743db87b6482a919c55d2465417602e905ca47b16040de5133a266009a91dc0f1053d48e602e8130a46f008c899921ea46b09ac06a52338b061adc2d852318a1e1c02917c06107b11d063a0877ca45b15b401e81b0a45715b41ee8410887f017c21f51c18a864702914c03501d5489e0fc81b09e8f15b401e8f46a44b00e42b582b90361488e2b981f3225d488623b83aea43f154c013521d8f4a0dda90dc55f0b65486600f804100e1484e1e58410a413157c1ef8411806e10427a4c1f91e9146fe2af91be890715ec24152058aba1adc2d751ff80ca433a8fec57923f7007c89751f187e2172a8f3c29305dd476e0389135037946fe1e78390a36f16540ec51af8e4a1d0c0504027804e08ac88d51918ad606c289dc29306de0bba893c02f0101444e29c81aea17b0d1c83d509380b202027d0c5830b653e7e2b081ae9f37038c20d4f498b1215847a3c1db03b206c43d081ae9e0715b40d74ee780b646fa3dac57503d606f23a6c6f52225111e2c0805304aa42f221fc26b21250e5e223843e80a301448ed404d8c721532002cf03009a0f9c0024237846e170c76d40cf86d20df2066c51b0f0a1f6a026c00507ca3d1c02680cf00b200141d890a91f3601fc0718ee7010643a47cf858f03b2076c12580cd0e9a1ed41cb857d08b63e841748f48a1d301348e18257236d42a630d8f86a0d30a4c15d4f479f0e3d1c8344f978536) (q (ReplayFast.packedGroup 6 0x383a6bfc5bf232535ce6f2932123be37c26b7c15302aa234e018801a915f1c1c37148ad915a000c18b832104da054c0aa80312362006c2a486032656234a456c0dd00050f4e06e826c80070f4c0018e208e8f370c09d8dd4870f079c8cd40039b0222b400f83d3070e0fe400187472152364c1908153061e0554870823f238a18542108df91ca207b40238dc4915b0e1c1fc800307a61d1c8548d930642054c187815521c208fc8e28d6e870f0e1c6ac46bb8ab61aea1c3cd9300060f4c3a390a90ab60c840a9830f02aa0e1c1d883b71c92438411f86151ca21aee2df85830bde1aec2d7438787a6000c3a390a902a605544568d85070e07b4457438782a605541c388afa1c235ea1c3c0471b26156c190830f031e008c11f80710e7a447430a8d970b7e47142f78387228235fa456cd7326720c3c190818f047e22b486888ae915b0c3c190818f047e054c0aa838f00360e1445650cb8ee2064a6b9c15302aa08ac99b43878b06054c18784c9063a135c0aa8189226e006c1c38d730b5d37066e9813b1b8142a66c78d691cbe393402383b7003e054c0aa90e11be207b46e2d1330a6644ba3a3c0030e8e43746b4815502a6062400d803b1b8a04ec6ec90e5215142ee31c862a9ceb05440bd4e6983f216c26b7c6151add366e0389135090535ce31c862b0d621b8a3a3d0dd07260f4c001815302aa363c6b48e5f1c1e007c0f380450c2a3a048708df101d63ca4899853326510f4e0018d731b36363c7408d69003e39a41e990bb1c1e079c02284830efa460c03883b10e8e36bc73a803b236142ee0a981550312478a73ad1cd24310f4e73480031b3635a46c78d731d020c840a9830f062e05541e9874704e636bc12b90bb21c208fc6f8822b1cea2b8a85dc1df03ce46dc70743d39b8a0f4c854c1411ce139a60018d9b1ae60c8418b8e4d265a000c6cd8d691ae63a0473481891b1e364c1908153061e0554870840f003608fc01d90a9089239c41dd8d5501aa36ba854cdc51be208ac0f6817f008e0dfc00f830f02a20c7474282c30ab20a9c0138b77134e03ec3b780970e4939a66b980031b363a046b48d8f0642054c18781551c1e438411f8df1040608ac9974d9b8642054c18781551b3639a2747c1ed1bcd39a66c9855b0992135c20783df249617c42f9854126864ccc8b946bb861e132435d4de18046007c6bd4d739b2635cc1ee47b1808e1ec48d34ddb8b0617fa6cdd0e1047d35d633785fe9ae70c3c1909331047d357635e8d748007364c1908153061e05546b9800321c208fc1ee40039ae6000c1d88d9b1ac20ed47478d5c9b37000c6b983b107860ef47478e429ae7184c718474786420c5c0aa80d5219645e2001c15302aa438400140438c263942001c0431b260c84187823f0c26000c6cb83dd8aca376a001c61300861d1c0f980030b2e007c6b98d9b0ae6011c91b80711bde1cf488e8de108ae0f740a981311b9208248ec4d7383e6136c26884c909ae35cc7348df9246e01040708db09ae735cc6f74e75a176080a021c0430c363622021c15302aa43843a381f3000639d46cd90a9243e184c6b987752306186c0218e649d1f48bc0754e75803e488a6cdc1f30b2e136c26884c909ae37b491b8613008a01047288e051b4e082421f4d7383e648dc3098045008239d4706933b1b59010e00f921900e2011402193491b964cec6ce4d55810643a26a9c58b23a91d1e6c9832102a60c3c0aa90e1047e184c6b785bf0aca17c4207861b1ac1000e6c9832102a60c3c0aa80031aa61594870823f1aaa07bc90f861321aa35bc3f785bf0e8e1a8c6b98d750db617ba3a3c15502a643846aa81ef0aa645a430d8d5d267a3582001cd9b03e6364c1908153061e05440aa90e1047e000c6bd855300461d1c3f790d5032e0a8409f81411af235dc6ffc03b0be91d1e0aa815321c235ec2a9861322d2186c6cb8d85267a3622001c56503e637fc3a380029bff05540a990e10aca184c30d8df91f0e376e20791a08e8f154c90f90d92699000e00f81f30456487c91b86130ee61dd40018047008a1d1c8c180a107f217c46ed85bf1ca1366e6c9815302aa1a6c35186a121c2366c91a8e349b3707cc6cd8dff246e184c02280411d1e386499d8db4a46b38fc229862102aa054c8708565061e0c7436d82bb0cb143e687c858f0b16386287cce8f0b2638526edcddb0b1a16447474de1808e0e6a6edc1551bb638647478d9b246a48646da4ddba1f237848ea813f1bb5378609f8de0a6a316fc89b534f8aca4d029a6c5710d42167a9a5c5410be14d260a9846d02614d1e0d1823ea68b15941ee9341881e0e4235dc6bb268146c60a9815523614d0e1f1830f0992103c8b986bb0be64d0635e86e2a667191c22a4e7b8b1216d26c9cd931c5939a61e983d89b27364c73480311ab11aee2ae86bb0b5d39a66c093331b2639a473d9341008e4d0c30b8daf264e092c1358e0f03ce16040de877921aa065401e8df0a687011c1bf822f003a020c30b803d007637c46e2817f03da06543b787730e4a1d1c07d809ea6834cf430b8e4ca67b16341e583aa9cf739ec734806b2666364c00e815501d6186472f8e4303e648bc1d880d504d63824022857526513ca61d883c3245e393273dc4db0992106c734822f1b260c3c19082451e5239ec1db90d187162e7a794c3fb1cf7) (ReplayFast.packedGroup 6 0xfc02f806300e236bc6ec873f0e7a435488e911b23861fa42ac8e811d0e43e408c4043804601ac02280710e7e1cf486a8607223614cc2ac87f1037a3a146d7824b0892036c8f183ec80430324716815102aa008430d8043003a008c20c80c30e8235e2021c61b00420324716857500861dc42094043819200840218771806e488a3a0c565242515d671683eb000e00fc0338061265e1d0470444138aea382402284128aeb0c8418b90dd01b609b2209c57508251d066d487410fe9104e1f58e2d06420c5c86e932904d9010e30d80c907d6104c9958043008201c439e86070f6a3852209c0c50087184c26d84d10992135c6d880db1cc900860648e2d0086104c00e80230042355430d83eb1c5a05440aa84191af6030c11e8f871b724d142298def1b4637f46b991310ffd104e30d803707d638b40a881550826011c038873f21aa1064061877104421f846bd477187d6011c038873d0c0e1cfc86a8e2d0b7e054426484d702aa030c110823d0fc23e1c6b981890b1e15949a285ed1b46443422a441387d638b40a881551c86104c06d80c31b4e088411e80411bd601c43b887e0808703246bb804307d638b40a88155008e01c439f90d50c2600dc44884190fc208840614d7b883205440aa87490186036c6bcc23d1f0d35de716801d0046184c4484d5589b6054426884c909ae05540918dec912305440aa81231bf11d260a881551b3e048e20c823d0185032600180c900be048c70a83eb0006032402f81231c5a4ccc3a488911aaa007c6cb4d55800600fc1f580710e7a181c3da82551c612246001803f1b1e383c740801f1b351d26001800726761d2499c8e4c8e930ef444841238192038471685bf0006032402e805f26660fac091921f0e9239347078dd90fd648d47434749a6660324091800300ba00fc1f587490efa460c3db8071003e00846c28d791aee112c2b980511b191d261f593330192048c90f8e2d0b7e000c02e805f246a1d247028dd3009e395a3a4c0030192017402f83eb0c3638246ea87eb1cd9048e7948e5f077a390a064d3330192048c3a48e4c95db134418b831d09ae18ac36d87008e93369c1f58d851c5a224490c873d0c0e477c702873f0e8a007c04185670006004c003831d09ae010c2df858f226e180c2ff81c5036206bc11080a107f217b43a48e5891230f0c9968e4282470fac09183bd0ae647ec6c04749a6121bd431547299b6a162c3948db68247000c01f800707d638b46c78daf003e4ce4038873d0c0e048c6ec80631c1e16043f841239b5e363c00180c9266601ac08a812300d11ca62df86f50c01048e716800726723554740858f0b7e00fc2b38013024608840d7839b838a180a091ce2d0b7e020c00f83eb061e1324038873f0e7a1d1488e80a10fd20fe474390e50bd903269998003007e0fac7168321062e44e46f0933b00e21cfc39e90d5223a37141bf8aed049609b40e7827300c607140648df11b1e36bc6ec817f226608ac04187290a6628c4091839a81930dfc001803f07d63784038873d0e92447489c8573073648dc6cf8d7b1b92020c0648123025222443925237800600fc1f58e2d246e186c1ee8d889b8b39346e287e11bd52bb60018aed00d6080c0e6803f07d637847169333267601c439e911d267a4d0499b92371b2f184c6cb5341a33a38b299ec00300d6080c0e68063007e0fac6f08e2d26664cec038873d223a004c6f88d8f1b5e37648998d550fd215647408e8702330464742533ba272000c003933b077a4ce699c83b71cbd4cee72683c31c860f740215339877a0eec9a28e7095db0fac89c8aeca66f367c8e18df895db2bb413d8afea667000c035806101d6000c0038e2d265f0f2c9a74e159c1e184c70a532187964c82996c3b126414c9e03080eaa15742ac36c5321881e435a747ce0904a636a21f5ce2d1d1e38a41f58d589c5307cc7144e8f83be0fac6ac93270b0a3a3c2ad85b10d6a4c82993d3271d1f0fac0ef8e8f0ffa3564001806326594c9e1f58d59264e1624996532783be156c74787fd0006001c0d883eb1ab2061c1908317063a135c1779327265a017c0eb82730b7e153431e862aa65b079c700532783be3c023fec0350ff93a3e1f58e8f1ab14c866e6813f1c49368e6f7818902a6055401d801b00c604fc6e447fd8ace08f40d743eb87d6015c94e43eb87d64c9c225802d03be468c040805500b603a47128e211b46380470e83b30ff9468e03a929c87d74cb42ad81df061e134418e84d726424cbc1f5808100aa016402d8449057e06c4999849d23461212999c0e9000a0784700532f9b9a36ec09e8e24a65b38a499381e91c014c9e02c929ca647035c0015217a42e29aa990c0070056000a94ec0e3000548d62c58602a447054c0aa818900ce006a3fec321062e0314129806904da01d4603457b80d603aa12fc25f0af61ff290fc0d3000547f62858170a3c701849934f29876e3ca28e6c039264546de275833d0db1377e094866b1bbd46c682b8376a343019c8db519b89d61b628c9c763102e1b628b9c50b253a414c8875135876e47f2872d1d50e5543861678beca1bb16348ce50d9a1ae103c12250d1818a03aa854c47f241935be29786e296c7159401883e1268122b657e828516c5000e00188ad031235ba6e2c4db09a2132426b8d85045637b26c9cdaf04a6)))) (q (q (ReplayFast.packedGroup 6 0x165c1034e31818238c2883c62d103543fe1468798860b0c1412d82d2a1f3054c14a9064a1d313ac19e90dd02b9439608580bca1bb420c3bb4ff780c607627eec1050216006a7c2c31b04dd3ca631686a69e0b0d648d887468d2f0d2434b4f03a0ae05c2747c5bf04813a1e1a3831b056208fa742c12102893a0618d830d06423862736c31b061a0af2732ccaf023e2a5272cc2970c55395e15e82bf1ca300e40d74baf8bae2eba726c67723d1392614a801a9c870d1c832907d052e1532718c4fb02d137963448de49c5b09bc70782729c430fc41f9821e9c370dcc36586890d06386683e8f85064d38561ac8355152938361ab8e0c9c1f017c0ed4e0d86aa2fba704c297064d36de6db82c29c0b0c9c83e82170a9937f603188029bf346c488746258c4a1532046c08d043d37c631b87fb0f3937be08781689bd717f42a64de58d0615326f0c21723e1377e1aa90729bb31ce41bb4dd586b205c26e9c5fb23e1372e094850902dd37261a3810f018205a26e2c5d52591370e0d082089b8315346da81d105d936e6149881a9b6f0c6c1234db58ce619f42a64db1833208226d7c213048136b60f691329b531b1c87f4da786624c6a3d8c3bb0f61368e19992ba95db193c5764da186ca4a9a0dfc551037d065e2ac81969b3f142498f4d9d866a49ba40dc34724fd012e025881a85230614148472783061c9a108c183042135d619c8d749123142c44847f586c21fd22bac33d0ae9366e2c692209b2f07a48ef4d939fee1a743508fdc8827159c2094d8f807a3c0a6c6c3452595362627e92f49b0b07f4905477b87ce1dea1d6c0670759360601e91669af70d9c82a88190a1622440b7865b022a11fa6bcc3730bfa071c8454d7789c2108c28e4d7589d24c726b9c4e906ee1e0c98e4d5d89ca0cd424a851b213a4c426aad0d7082e08fa680c10d02d12bb6149869691230d9c3774809867a13ac3ae905902ba49ec3bb47ff8386457a3fac50724c91fae28783710e011fa6281851a8fc3193c22a47b5868e054405a87a1098e05a23bcc11d0a411dc628084e50a351d26883816e8e8f142408f816e8e831414363851d21fe1f642fb905522a603140b8473d8a3643f4377472986de490a35dc31b06160664120408784de09cc04392768af30d1c93582bc8aeb13ac0af457180be4552299c5eb0dc9105633a91a8882700d411e81b287d7102420a84dc85b3158c9a842d785b20bfc16b43e380b207ec404439b823e048454b425f892e12542478d0081b7054c0aa80da837f15c434e859e832f0a9c0cb41238c8e1b8a08cc40f0bd9008602e80d4800300046ac802100aa4c8a010c3170642008494e805904da01cc1f581191b5a38341298afe8233046494e805900e6015c02d80e909a2135c010847d062e0c8413683b107d638b420b81231c863a3c6ea845b1601048e01f83b107d638b41d983bf1b4e36147028e4d010614cc12f8e50823300841f5929d0642134418b84d700b601d402c805700e609b423e8afd23b2372c1298d9c80430464010805b2539032605c85ec804300046ac929d01d20084064861b1c8503261f5802101d20c5c02c832100aa09b426884db00ae38b426484d7019236a46d08d9d076a111c3f587291b6103261f580c9004203a402c8057007e048c1bf83eb1c5a0ed47048dd5082e06048ef844b1b121de49078dc2824701cc5974021804200046b483eb06420c5c94e805900aa09b46c9807315fd03268d1811880430f8c716855b000200842c485b30b5e07ec6ae40219c5a156c01085830a661aec2d98003047a038c0ff40219c5a0fac19084d1062e0c7426b826f0042046402a8057265601cc90085850e0a0bb424280c8823300046ac4021804238b2064ca33160e2c046ef8af88087054c0aa888d0035008620b8002800338b402180010192008408c84131c910466716800101920ec40358119082e112c00180eb00ba1d1c1db8dc0819301ac064800300c203ac08cc0210086104c71640c980020ec420b8e2c800338b401080430826000470e80c9004246b471640c99c42000c0358119264e000c00080211c5a14cc0644119800600fc000804300420fac71683cf1b0a007c038873d0c0e03242c1839b00be01747028dd31cb247540df8e568193185472840018232007c6c08e2d0042010c08c80230002156c1f58123083203643a48f8121d237946fc81890b1216fc2ff85ed01921532091ce2d008605440aa8122823315d42bc8e2d0042156c2df81190bda02e42f741198042160c71685bf0af2156c19083170232180c337c0d9226e09b208cc5830b7e152c08c40c98b7e0c3c26480c88af3000c7168021008615d41cd805d00be160c2df804707d601c439e911d0c0e180c2ff824b247a372c3f48e190dea386a1cdc5830b7e0c8418b91190006004c2ad85830b7e153418e84d707363c142bc862b0c7a18e491391390bdd15e6009855b0b0616fc6ba854c8737160c2df839b000515d61f5912f0af238c2299c0130ab616fc2c1854d0b5e17fc2688317063a135c3378701240a18aa209c3df269d06f606c800282330c3c26485ff019343945764043800e00dc00140219c5a032401083b1082d008606480210085036e0c380350035010e1f58e2d02a605440aa80370832105c0618221047a37c401180431c1e0624911801b1c9a) (ReplayFast.packedGroup 6 0x50662eb9418a8530cac1565427831e0aa225dc3310db10c1640c830509764982a12c24d05a144a62c89128a847486433094218ed2507e3cb921ea83b0d7c1b38cb8a8370834199872ca83318cc36a521f851e487aa0bc06b0291505608a907ea67b0d9c99e9288a82741646e251ad86de070c1b3850b0ffe46b41764d2198f245cc6204baf975e34842ec8bca975f17545d74533869e14ca05fc19b017d50461a786390dc5503e1a78326a81b08fc2df85670bd9502e04783f6a7c719dc9f15409831e501e2e682429d0b123c7425095a12a3672a02c33502021e3e3c78d9c817f02fc11f540386da1c3c1be54018fe61e92314c629086e0a7a9ffd3910dc14ece1b5834127654ff61ad93eca0af0d9c82b53fb85360bb29fcc1c306de49129b8c1c306de422a98cc35b26e110e621c862a9edb0a3c98c4f3f9d8e3cfc09d8f6ca7ef1b3414e8326a7eb15142a485fea7e7415440c90c2a7e30cac9ef46f38a0e1bca182c28f0609418e831877701f24f1a9f7c3371b894fb69948d9ca7d7061c0c48200a7d31c541be412389ea048a9f3cd3727cb17e460e479182421e429f1c49d23114f8640e875d1b390c16363866106094f7e1ad8376a7bb1e8c40c9288a7b7047c0a253d589f24f529ecc5f704ed376e1038ddb04e14f5e3108690a7ab179432286dea3d30dc48f4404d89f21b9437185df0bca01329e9c5870a994f4632386dea79f070c83f53cd83861ca4138936186364d829e5c5ad040d4d4e1b781c326a61dac410889125a2196c2fb92e8a6a70d9c28591fd02de031408a93530e514f261b886790e1e1c029e3c62d266d3e160b6811525de1ffc37a8f84a09f0da43878679209d4eb61af879320aa0b440b581b5018a09b29a9c31b0ffd1d7e9a9875ea2a34eb49d5479186c219ac8a887f48eaf1d5c3c853b78ace4eda9e2c1cf04d94f0e16e826ca7830a6419353bf842641ec9dec241006a4eee2b081b0a77318ec8a453b7805e06c29dad0551032468c18d90c2a767084c3f9881d0ece430a9d8c10124b14ebe2b082428c1b183436c53ad8ec6205c83a464b8c9618ec6f553ab89d63672707c5891c1d4ea63d2920e8fe70cf4275875d20b21fca861c36721854e9e3ad8d9ca74b00b40894dcb86be372a9d1c5390cb11fce2ba87f30db14a4e3ae815c8f1f1d7c3c782a8825304a428482d5252605ba9d0c78f0ed14e7e0c88f92a73b157432c539b86d60df29ccc777272f13ac9cac8150e6e36729c9c64b0a994e461228241006a46429c7c1ef03da3aca9c6c03500660aea9c5d1971ae94ac695887a29bd717ec6f5534386964d0c373538986964c249c3c2bf00720af2829d05324314e16285836702dd4e0e1a5865509ea1b9a8fec36723f9415e1bb905724310e7e1cf83ec815708640559206a70312346704227844e1b5293cc62d24f14dfe2b0855d05814df6090811d159d4dee2fb80c504e11a562a385410d294de62b185eea6ef042c0d4c1a905814dd62c98694a6e7018c1385371a3861bc29b0c6f526c14dbe0c5818904dd4db60e792b300ba09c29b5c5110e094da694982d0a4e34b441b3850b24e14d9e15d856b035d48869109218a6cb159c2f746f38cd61bca326c2930c9a18f46e0457f8d9e15fa9b1c6f5064e4d8613282eca63b15042f742cb90324c74363835f029e415440c91fd059603143cc820b04e54d7e279933685970d842858891059605ba704c6cd1c114d76139826d0b1e076a457c34b0c9222ba86fc4f321bd050e0a187a6a6b719243838d88a1cb13ec1a490e4a4c7198c9315359885e115424d8416a6af10dc26e46978caa1a5a9aac76926a71d4c0a253498c9e13dc9a451a38a160d9c82a88192345423e1b8908e8ad70aec2b582bea69f019409a5349821e4cda9a1c2bd0ace395a9a0c76902871d4c0a14e219c420c9a99ec8210ed61d1a958c819112106ee2b39090837306ec0dc92b0a6770174097430586ba20643c983050f314ce608482bea66f127482d53338cf20bba997d05f0eed4cb61ae836519714cae08a8144a54f160c95353298f060dda3a4c5090e911d463a8814aa64f015402c826c80570d1c0d1802aa647163c30051ad8cb604548d6531f83e6079c7d6531d8bee4b4298dc33d20c546a62c482089cb310d4338863d1cb138a61b3850b23524b426acce291ab149161b39244a5eb0a4c1755139867a13ac89c50dda1ba15d2965c8190fe94b2602b812ea57744942d892a78b0a1c1294dc31b047d372627b8dc8a4ff16c489285850dfd49ee2c28690a4ef14241b387f5025246a292cc33d24b2418a937c2b1064d49ae3c9875aa4cb015c09a402b805608fa922c21304da422c06285f7244247f22bcc1a50af1490e139826d0b1e48f602c81daa46f160c3005227841208048aac05922a9488682992d09c870dcc721521f823a0b526f7c4f71bdd4866285910ea427139c1fd86d8a3c70a4c89787a10d9a478a907c35506ed482e279929aa4030a5407782baa3f70cc436b51e98d161c12182c3050dd9478e14987a106de1b3c6e051df8332090a8ecc5fd21ed390e2fe85fb1c8504de3838679026e1b8a8eac6db0581470e6ec8822a35b22448d4d05302dd468e448924502dd459e0c68e48a1874b4486191fca2731b648418574a2670c4c15d51318d9e085c193512f868e069432682bca233)) (q (ReplayFast.packedGroup 6 0x6fe7138e3d089206fc71b51638c2638ca8a0ce2f16c6388a89fc34529e5446e116911a9dcb08b477250b98ad2416a7fcc4230baa42aa7c9c5830b1e080a357c6af22c53e0618d93c29c871fa4202920e9b5b0d6c27194ea8fe317e46d447b98676175c85547b38d96390a3bfc50521551ad61a087f288f30d2c27892b8858f04749aa910e80970d1c83291310c0500a602b91c8804f157c2c28027076216cc01386b10d6a3f841d880291d720eec7e484792a2100a60ef8ee703fa07ec7e48f931f660ecc2c08fd516c648247f98eed032a1dbc303804b01be3c42013c6af0d623fe435a87f11d721dec7738fc90efe3d8402b87b303be07f40fd8f931f66156401480ef0f723bb4013876f0c0e44748ca913f058e115c93247b99dce3f2406b8f811e2100a62798ff91e72474499b8029086604d43b782c70c0e46523d9c05707ce46e23bfc6b10fe23ae47738fc90abe1ad47f086af1ff20f9c2c285b308b6077c0fe81fb1f263ecc2ac8581227e1ecc3dc90d50efe009c0258eed01ae3c423f8c6b50d623f84a8886b10fe23f241e784788fe31ac40238dad0fe23eca6d6c6af0d623fe485c85ad03f23e4c2ac80231b5a3bb490484171faa18647f947f18d621ad47f087f10f7245023f8c5810efe47943f88f10a3cb01743bf81e7028246548f28f38aa2304fc7b0550f82823ce289fc581227d543682c91b6aa17016c04055098eba4c6a8e1d1c3255d51a62819469255d541e282851d21fa2242a82c50d24f9540e2658530aa033ccc7ec81411d69078e75a8f8d03c63ebaa7fceb503da3e32a7ec05903b153ee05c8242a9f3176457954f7867e52bc1be46e1868a1b82a7ac11d06be3c0aa79c7170dc5416e276849920b536de1a381991b6d474e2b285ed0d9e474a8cbd31b232e05baa78cd9d232e1d1aa77c28f0f2153b6281833106b6376428e54eb866253a63f48dd99bb21f92a73c71525a9539624a851ea9c70ddca3187aaa8571c54a1554e186e61bfaa6fc587074d537628f94db880a4f7aa6cd0fd0a3d47c62ef91f0a9af179432886e6a9ab0d9c94454d386560dda988c70b22211e7e363820d0f3e3682244c5010912146a8abc3650e7906b60d581ad000e14e40ed4645869e19126e9c6ad22ad2bb610d8dd2832f0d2457640298052065a21cc33526210a7614e84389b3701946cd536f864200042e6830f04891d061b38740810f4dbc04352c786c24b1a940c3472501532602e915ca157138c85553f7865e53227dbc1ef03c23eda946c15327ed15e62ae85789f7b140c946851a9e3312542458bc29e133ef478482551e31534619d86d6a99f0ce40af54cd86120bbaa65c00f000e030aa64d32902bd531e28185050a022b52a62c449057d530e84184b2a9830d643a354bf80c64572828c8090aea0c6c82854bd852e190c315480186b220022dad4810b6952ee858851ca97316542a654b789262ea2a5ac495092634222e5c21d0b95131626984c508a952ce19c815ca9630d2c3735469a8d22082946d28d0fb152be1898309057952760c3949ca95b13f437354ab89520fb2a54c35b1b51529e27184e51405529618d82931c59528e005829502124d9a6f7c3491bdd032e21980caa94310cc09c5489852e52226b9c3391ae5527e6ad81f31c5552760c582409deb08b41158ef4a9373ac40f98fd6a29f15742b082bc85b7453c16d549986d20dac853531f86964c24373473d8a061cf2759d31f1d6607a47544eb3a63e3acaa4bc3631e0552060c39480a92b0e44006854ca9274e3406154919b96246a059c0b30035032e14a80caa91f04cc07b52fb8a0a4bec0b6548d8cae0af2a45c4e309ca138450754898c864522a43c4950916124c68144458c860afa21ec44508794ce632193389c0b0d1c702548586121c12a41c31301ed52060c481fea8ff1d746ba547d86c62fdaa3dcffb202e0ef4761547986e21a0c9fd547786620ddaa3ac32f065a0cc44da50b1a16205ba781c50525f605ba77dc3591e0507c636582931df50796a3a947703ca07c475454779d4e07ac7bf54759f163eb40f18eb2a8e712542498b34a8e3017402f92f4a8df138c2708ac0a8db138c2708cd2a8d70d240a88e49a0fa392419354698fa214727dec25704a63ef2a33c51d216205c2a32d1b102e13eae7d582551fb5518e3e8851ea8c31254354545f89161254671545d83324802861c81920aa084c1b790c2a727465c6e5425986c6053c12c463b8c764e4a9e8c4f527a1516e1ad835915b5514608f848f06c65142a2cc3630e8d515e031847ca6830a3c08093a126d2078c9a053a1851e0cd4080921927420aa29b4c367023a4da28cdc33d0eba41642ba919b012a501aa2ac6170d51514e08f9451a6aa1d1aa27cda121023712a26c4e91b394da69b4921884b341543c9879902d60964168544b885e35eaa24d0810db1511e27593950fa55116147941aa887156c2b186bea883198c638543f86860df2732d37d1cc950f61af9420a877156c84854398386463439446258c4a1372a1bc18d0032004c09882f48c8b179c32286e0a86b144497154338c4e0a7a094c35f025150c60a6814f131538c61a68e30a75b04749d64d0189ee0d3405d8d00a85f018c85a46f386c21bca9dac36f27694d061b0850b023a4d040b7542d8cfe04c29f4c34506d24fa2a15c3450245) (q (ReplayFast.packedGroup 6 0xcac78250d986b643628bfc4fd01ce458e1a88168a27f0dcc845513586623c12895c0b51bdd44a63318f5ea24f0cfc950511b86960afa87ec29306e24cca86cc32b27ba4f7a869c28f0cc604a2841c661036e3ec2839c6bb10351e0e3c1815c9e8f0cc49074ef985263a461b482ea9d1b427428f4e8b8b365182741d4db0fd139fe062816c9cf30d947de4e6f86b61cf2733c1150cb61202731d0fd0a2d395628791dc9ca707f40d84e4f866a4ff2725c4e929e1391e278850f0e1214c2719c50d08f5385e286847c9c270dac89545578aae446a705c3712799381e1158ef89bbb518c40a4dd78a2213726d5c50506be52ea34ec69d26353666a618d749ad70d04a014cf38306061439647fd89d61f048db47f98ec6205c6e247f78c5a43a2351c0c51b3d1a8619e8dc48d3b420c8db46378c5a03e48744551812a44e21f0c5bf0b8609ca1efc539269503de19d85d709c61b62072c42319e5013e278913e808f00f401492231e8d00a60148e23009e03dc02392251b7e0f7c07b8d8f16c603921efc1411ab5013e31b8e26808f18dc8dc80f7245a0a8402787f707c20f7c1e58d5b1c56389c71b8e1f0d46154402380451c7a162c8b1463781ee48b4188831f1d1500a630d80288afb47943508e78888f0cf483991b687270f4490641e99ca63a4422c8e76823307a470140458c3e15f43fc86368053011401483e71c5500a60228119237203dc916803d083a0e4c014808100aa016434e8dd087270c4418f82bf0c9e16dc715411987a20e4a022cd5b008a46e408c85951c3d0e1e0ab817a8233011430c80f71c5e1ff470f91b90ade013c2c68ddd1c6636ac7014045823246e402286cf0d9a15b489b8589293e38cc308861901ee39fc74187fd226a364208cc0452372162430d8d6a808b46e42b68045023218546b585831ae1011630c804f01ee186c30a80451d12385c6eb87fd088e007c1c34045a37215bc02780f70d96160c73f8e110ffa37748bf8044888f111c6cc4ddd803e360a6d9cdb31b1d375e0f38e169b6702e486b4dab84aa01126b3ce270d4638da022c1e7008a476a304d18b0c11358e367832306321b2c2ff86050b1e09b23dbc61b1cfd153e36486cb0e3510462fc8cfe81cb0c8c18880e4809f0ec486b8d670a9e03dc01c8561035e104402783b106460c4422587b71abf358c6af8e470782392a6b3c54f076203dc6d585b69ac736cc6b183b31acd36ce1db83bb1cb936ae07b922d06220c7c32782be8a9f36ac208804f1ad6393c1dd83b7247e153c7314dab809e104430583b10fef03dc19183111b1e435c3dbc0b921b1182e8968d63077a391a072c0e5048910460748411009e46e418c832300aa016413680570d9618143058e470c2a394a305c319064609b436586050c161a746eb86151bb91a7618c832304da1b2c302869d1c16185470b469d8d96181434e8dab0c2a36ca34ec6cb0c0a133c18c831f09aa094c34e8e830b0a0bd424292168d3b1854711460b876a39522a7c0f71c26363a208c3b1224d013e1d8804f08220e4e07b9264809f013c91580f70f6e363a027c3c3078a153c1c981f3009d0e4e34e84cf030e131c36784d9064a15b489480f71b1e39e47098e6e809f0e4c07b86cf09b20c9426784c7030e15b491691b9234e44a4150858d0c16184c7338e771d221124746861f0c6e1fdc303804f21a63772305ce070c16385a2a7c3930a9e11247134411a37216346b883b1245635ac3088d6301ee363c2b6832306224c84208512781ee449a932c05b224d48ae0c385610905469e36786cd29713a2e22594c481ef03dc0fc8e2b01ee1b3c366856d226e458a735c6cd0d96164c34741198d9e1b2430d86171ac604646b64e558c26399a709c03d06460c44709454f8a9e15447458e6b2642395288cc61b1ccd1826367832306321b2c2c6922f04da1822709d22b268a09123dbd1b90b1a3a0c3db8d91047a183c73f47b7a372163474183230622025412293210c2a398a241c6cf0d9a4f4a07bc0f72372120c70f877d8b0e081a236c06508da0f341d4469d8d3a47942248e36890746e407b8d5b03be0e4c7098e2b0b4616142c18e3d09061df43db91a71c4e06fc7204e1381ee4462703ce0b1c0e4c84709523f9ce60ef46b3514197e22fb432f8bf485e70b3c6e841bf8d921b2c296871a81ef06fc1d892b901ee495c854802f06220c7c179856d0892112c15f81b31c3e0ec41918311076a450471185cd0821120e7018e3324ca120a07bd23f257206fc1d881f701ee42a426784d5090a00bc188831f0ada0e44224844b057e06cc7188e3d06220c7c15f831905d6380c6e88e1f1b7e0b3c22f8c3f0202279a854d3c31c3d03de91f81bf0762133c26a90a9247e016c017832309b20c7c26a818701c60374049801b089603da91fc1bf07624d34a79846d247d53ce71381bf25720efc0748e228d431a8471e534da57206fca7980e9269a392c1df8e46a9e7112c1d8802f06460c4418f856d0722112415f81b3017209142e68e1f076a45029e1c3b91c4d4d361dc83b501d23972208c41104894ae60fe8e2a837f07f40df8e2aa4cb387c0298e02837f03740fb81bf0c0e380c6cb8da4a3cb1a8471341bf8fda07f40ef81bf1c5546e636786cd030e15b42a641bfa2c61b3c36681870ada15342c581bf1c7a4d342a7861b2281) (ReplayFast.packedGroup 6 0x112c6c38d9116f208ac1ca440f8d9e1b2c99143d385b639040f480512316165c014949f0412182c8968529037e00a418f83110d720af41e9844b1b210f4e36486cb15ee2c445898b0d06ca138c3f841bf9c8206fc02843959bda0ed47c342db85b60e5421f8d62872b0b6c0f4918b0b2e0c8c18c827301ba527c070860b165d0b6e0f4859700520c8c18c8209266a1b343678189038e1534365908480a301440f4802903de37a2028c3d3231622b40f4855307a615f420786cd0d9e062402885690a9a164c7138e3d1c3e11641ca405183d2154c1e9857d1c4e103c0c481b50b2e00a436786cd0622133c365831f09aa0af42b985650a9a15bc2c9859f08f61b0c3f68d03166a342462b911d0a0e072c70f8051192a11641b082da8ae738bc014831f06220af40f4855307a615f4713840f1016387c6c8857322d200ec3f787ed21aa44740ca80511b0637444cac0ef23c1202e014831f06220af4207880b2a422dd2405c40f0d92175c62c457d8d9a133c36584d50d36202c2be440f83d20f4c8c590a887a707a41e9840f1c4e0f146ad440f83d2165c01483d3040a0464188831f132a0af45858d911cee2ba40148de9045a186c7178e23081e492a51dc3311bbe47ea4cac1e90b2e00a41e982050d96046459c831f063239044ca8b350d5a0bb458a83610c5a28ec5918e77050e2ba251dc6cb16721b2459b81e91c820c4438c8b3309c628ec07b911f15d21734a904a3b8a06203440a88190fa21bc4308851c932b07a42cb802907a60814365811916721b2459b8e410d3647946b3862d0e3a1c6c0bb899514761ddc6afd08111212d8e40a873708712b8e41188d38e72483a456c0291bd10f4e0f4859700520c8c18c8119040239dc4698ae904f60f4c45648d38062234c01485970402133c26a8ae316c6542c23e4b63863e00c473b831905d61b3c36686c90d961a6429c858b072217bc5b184d9098e3e6a571c4d5099e11fc90690a891a700a42cb82012ac116d635691608907120c2eb85d516ed120e63185d916fd07a67158e4111a6438472085b50abe07a2208cdfb1ab507a636686cf1bee07a42a285b283d31b343678df71f421ac436484830a9a39dc6c58e7706460c642c4826f09aa133c23d86cd0d9e37dc3658d6d0822357c9048d711bf62bd45718aef0bf207a26fdc02903da37a2208c58906460c6413786cd0d9e37dc36588ad1c3e10446fd4df7a90237da91ec1790e3516d62af80290d9e1b342da854d0b1207fc2db45b58a8a16d271bc6b7273936460148de91c6e0a9c6df4d8b8ab617ba469ce2b06460c646c888d30b1207ec7fb80dd1ac609ca469ce41247a14bc6c890e11b160c7c18c82ed0d62557c095805706460c4401480e3047e1b3c26c84c70d920374469853f0bde106c3bd48d38646136404988d2a47b39046c890e11b160c7c18c82ed0d62153a6c5c4cf09aa362c8ff847b0265471e00c812e9b2339046c890e18d7a06fa6c8ce41099e0c6418f84d51b221ac46c5955f05d6462c23e4d9186320c7c1778d911d1316240fd923c9b2303746c84e1183c2380a6c8c4cf09aa11fc6c84df78b46471a6c8c319063e0bac6e88323063209b471e8da51c4e380c22e825321c1362e358927a8f6307b401187b096c7184c30b8b631d11361e6c88d8b076a361a6cac1ef03c238426b8c0291b2a35c46fb4d95845a08ac6ca4e7780520c8c188823f082e54826bec0e3047d35c61178d7c9adb35c43078d6c9bf700a4191831104821354267847b1ae239dc0f48dfb07762e8aab2cd310bf2306aab1c411180d37ee0148dfb045a3a22ab0c0312301557e36686cb0b0a1a3a93dc6cd0d9649eaaaec2130e520dbc19387ff000201742e69331048151c61b7821305261e8487c815526de4e3400d94712789556e1b6936a81670c6c18682ba815f029c05940a3815e028aaacc56726a145ee005917a81cb10940725557a8f237aa20fc3f9083e0392a6ec32b29b95556197920eaaa70a4c8d155518f464c92aa7c7210fad553627287e9080b1014aa2474b8e961f6a733d0551032148473392aeaa97138caa4c3311bb3376428d547786b651daaa3c50f0df9551619793deaa870d9c3a3848b26015506272953685b70a3c16d553f86d2479aa9ec5031b4154ee24a8e8caa73140c6ae553786ca1fc2a8cc36d2a3154d61b5908aa087410c12a8fc0aa6702d411f5531823a36aa731ce6324bd54be07c815ca9a31c2c884521589c653427d6d21503de07847d6479f86ca1e7aa96c36d0dfd54ae271927501ed54a639886d8aa430c8ca904f7f9efe079c7535527867e033a774c22d1dd13a367468438a89351249685525816a05a2a91c70b0a6554860148240aa3f0d9c7de551d81f2546e04a815aa56f0d2c95b5519868a1c2c1be551786623712a8ac32b241d544e1a88122aa23138ca7a54f38e1e536e1b694c5867e0df2a61c36d0cf20bbc18594bb8e1e033a91fc34d247d52e61ba817a8f7f1efc3ef547f8916047c78153dda7ba4ff624a851aa7bb0cc46ec53d386b237629e6d47f0fb54f0e0f78fcca4db49b43ed534d8fb2147a9a5c519268b427421c5333892a53d2990c48b29e94ae61479404a26744cc1be52658cc23fc291fc0b520f548ae0a587530f4e0dda90bd4c1023e4d528edc0b71bdd417e82f9324a37313ec05b8168a34f))))) (q (q (q (ReplayFast.packedGroup 6 0x84442c8373050220ca108c32b20ae209a102c101003200346b381131e7207961478019001a359c0898b170d3606240c5818d030e1ae41938353040a07940a68101066a36f47928f2b1b1636946c387f12a8a12bc3d187a510321e643ae878d0dde1bc40ac94290cce096c2de8225010a156431a87fb042136966c594ef02020cd41478379123636943ad878b1b3a0ab426f93c69b4b0de482a921910d9362e1a98d831b0e0de44944d87866a4fb26c1c4e509d625a4389897283cb08140f28858840b0db46c141e5a9de21341a9828f0a8a14fc006842f093a081499b905b23a2130442883910a06361c1e781e903c9361e23d847d0cb6045494a4205893a151435686b703ca07a40098019025e12020f2c189030e0794102882a9ab7205c39c94d28d73135436584cf1b7e364402881010d5a1ae442c8e2729de05044268d5b07a211ea6c1c70d02f535b628893e2962f0034009801902a2359c0898b17025e35b46c18867023a37326c1c01900262c5c0978189030e38046f38dcd1b760b3c1538e3b1c6a1ab471f4d6d80322c5c00681511ace044c41d933f11b92c5e18b8189002600640c68b169acf06340c3864f0579358e0a886c906a241f26acc8bb114a18cc45e4d09914a04044174d038d6216c259bc5050a1634da58bc2eb147f50b417649979bca43ca38cc6870df919be1b7821304e605441a6832705320a6c57b80a90176006a15cc1c321cd0ac67ec869f1fdd036e0a98155003606f49894045966e0dac19f837d042643e402282b909ae0c74268815126de4e3415d82bf010e061c0cc80db28e248cc99382b11ba635640bc80b901b209b40318485168a2d1c33784e1147e4c8458c466f947a2c5c4cb811d09160d7c2728f02857319bc05c8b3706d6084c38c904b034a19bc87c8035010e1ecc2fb82b90f42340c2118c991572488468a4d0384262cdc337836b067e41f487c804501c6036407392a504da018c3c84c598a0a3fe23c8cf531e5e04ec75747198cde0dac109833f1c12011411e82c10ac6036435dc27326a209b215cc66f008a0dac19f837d05721aec11e91d48d774e0c15cc66f06d62cdc832828d0f420cfc83e90f904260df462c904b0d76069401a80870bee1ecc68182b90e321ac435e80d9254a09b41588063090234dc7328e29159e1e4454a4d038426316482581a50cde2cdc1b590f9006a021c3d9833f20fa0df468181790e36038c07392a5056252aa681c21318b2412c3378b3706d6419435d8db298b319bc05c80450cde08f4160856306d617b406c83e08cdf2cdc3d0836b20ca084c19f9071047e068c337916701a24d72337c33f04260dac704866f01a62bda337d15300be54d215cd1ab224a54d2022c213166e0cfc1b580451d0e4dbc193404581720112158c06100ce09b2022c36b042619bc825833f166e0ac419380db264e00fc0cc82b9293a51c40d2837d05420364073826d213e000422590d707da0ec48d5869b0d6238747128e351c761554022466f80662cdc1b590f90426021c19f85cd0b7e000470485650cdd315e9c78f8b03e63a9a59bc33f063e00a415e836b06fa1b2436581790c9e1c6a59ac2011f5a222a599d1b102dd2cc628284e509264d2a597c58d08560eaa591c21b23e12c8633a85fd29c12c56245851a9627131c3804b118d0e1a042a6477189161dc2585c09520e12c1e1ad8afda5124124aa240bd86a213f408680bc95ef084c57b4afb842642b457bc26d20f6556411f4ae98b9a4e0a3c1c32f0f065512456c75d20b2418a405c0f92a111efe3df83fc8dfb144437e47f186b61fbe19584eb27d91fb61ac86eba6aa05ba359c75d20b24c6c83586d68c17143c2788701098e1c0a2cfc32b264908d611a823b064d15f62768531099615ce6ff84548adf19549ac93828aa7150414985430a72370228cc34f2822191485085e10a99131e2c590a10b7e1caa235c6790fd5103e03083a887a716fc2c6854c872b14348f743198a0a42c428c42f38b82022c1fb42db867e44ca166c3ab0a820fda0f4c05b08d506fe0178e5280ab0bcc701405180a201540f481bf01ba356c1e18e22837f0384028c1bf03d20b6c08c8051090e165c720802906460c4418c86c90d960c7c35986b905da0af4100826d059a380c6d2852d04a62c1c5828b0315ee2be457d84e3066e390a166c323063209b4014859704020c7c17681190e320e5470186c90d9638f46d282cd04a62c1c5828b0309c6184c7de439580520c7c18882bd0d921b2c5848b1f16422c7419b861701ad015616d81e90b2e00a410081e905b604640288e41072a1b2c0f482db02322ce43648b3700a2121c18c831f09c6140c28d87d91032015432d82ed162a4c1c3fa8b35093a2cc202ac6cb03d20b6c08c8b390a06014424386c9166e138c28d87d910320154191831922ae1bac9ec8afc80ab1b2c0f482db0232165c0148055040a2ce43648b3700a2121c72083230622036411f8ae91ae20cec2e680d7072b14b459940d789c6140ca94405583d20b6c08c80510b2e390401483230d9a0c44364831f00aa08048e482bb1616364435c86590ac6090457480d71ae10b6e0f4859700520b6c104949f072a2cba16dc1e905b603a4309911885b70b6c207439583d201441e980e92316165c01484d90622133c263831f09aa112473b82bd01c6) (ReplayFast.packedGroup 6 0x50ac45e944511ed0d0ea15890a8233062400b850b103a0d4c3b38171018a0d4c37883790ea1013e00b836b06d20db41a98119009e22f44b988f71106242c02a88d8809f013c00b836b06d20db41a986c510ee053c282834311f6230448788db066e0834147872d0ece443a1a1c8770686005c2de836906d6232c0098019025e04747b045bd809e21dc28285bd1b411d4612b82551e1518d624994f48b7b21dc027801706d220843b585bd243223722dec81d0eba005c1b4905302e610e441d434386f2005a111c33b0d8a243c46d828f01ee0834407404f809e084400b836b06d20db41a988b912d221ec48388d500aa23ca08cd42b009d0156147814f0d8e506c3b39218809f18b400b836906da0d4c08c804f00aa230445288bb10be229c45c866124be507c40f40558232152c00b836d06d21514348836b00aa09ec46b405586da0da41b5862d009e0154111827b11b5088e111825b84f6232a111c503030e198412d8e390445096e13d88c68447198419992c704463e4202ac96910f6241c46a805511e5046600b836b06d20db46ac811904b617341b683690676133c31a83430c6623ec2859261103a416436c91b709c620dc0bb85bc86870d0c47a425b8a960db41b485450d220dac3a8833b099e18d42eb814f1fe2096c47a896f11ae0a3c285879e8ea309ec46c4635921218cc46e44cf90fe18cc43343438c66254212dc63311f6198446e411992e625ac47b88831216236402ac333029e142c021c20d258d005e0bc8055002e010c36486cb02e6096c08c897312d623dca9c88568233010c00b805502f2046212dc019001a044c29f854b0d92196447985bd10a204046e34119803200340b981130a7e152c36486590d96364447a88f311f6219c271849506ce45cc78188dd022a096a02ac0170422010c18886c90d96152429f837d0bde015408c93eb0686227444f88990a06175c3db87b880ab152429f86c90bde01440c4800d0a96063471b86b10b5a0bb42678d710822223c4498d911c7a265402a441181c61042267c189030e222c7088de8854b043c874882a823306240c381191b2a37ca00bc043062206340c382bd0086193c152952702e605e402885450d964f5c2248019002604bc2a4853f0d9217bc26784d5001a005c1c2847f018635c4417885f117243244538f1929e90a9636486cb2479010e1528d63001a005c009818b031a0d1419380030186132400085cd0dce1b942a28043070a4812021c18b031a0a941a28327099200042e686e729ce358c00680170026000c06186e50e1636342a485450312061c07180db0412315c30080431136226422484951f550a9615288b2868706240c38b34854b0a941a1818b0026063494e832686870dec152863501c60d0a35cc5d712150d0e0c3822f1dd10a9631a86b929020cfc152888b06862292152d481054a06240c3822d1efd1ae61be818b031a0dec1938013000602540c381891aae0544a40817910ba20ac44e8575162e226428284eb0eba226c3ed93fc8c6b000431a907c8ccf3e341158eea8c6b06240068013030e18d40ef8fad0cce0f9c0404667867e18d4333834386860cfc0c481871efe00640068113031206440f081ed1a123a52333c285114918d631a82a506860cfc194806b0cce1ae40bc877f12ce01fc27289330202367424987508eff1ae4398c4eb0ddf4e548db46b991ee01fc0bc84eb11c2219c47984930a0a1cc48db466790ae01fc0bc8843104e2144212877e8c6b06240c381ff054b22741a1882b09d60cfc447817910ba22646ce85050eb61d8c82a8817221e41d444982a5113516f64b288f30c66259a2acc5eb069e5272235c013003204c2152c189002600640c68369147e096e0c4818d1d2109361b0942124310896874883a842308440ba8179044a096c08088df10ce129c2ac832f11da530482a87a3049a237c235920f11b9096e41b883f104e129c2ac832b04b50896108817902ea0a9441b883f044a209a152c10111cd08460ba8179042220dc41f8827094e0cac112855904b73c1442642258656129c3868527264a3c1442c87a328962132108c17502f2006400681130422096c152892510da13ac98d84ed0eb64154112870d21d224a43168367266e53c448d4225894e1564112891b08d61d1c1b38928854b0cd415288830fe24c6c443875d0e1a11ac3d2920f10d50a9619a8359054a1c34293852d264a361c78287a309d6360ca25895c854b0d640098019054a129c2ac895d0262047ca788f2309d212344a083851265156627685490a8a14fc2a5850d0a6210a42159494854b0d643f7425b8422237c43388f709da4c6c3ad9055298223b43fb9336849b551447d4211894e0842112d49111fd084638984f1001a006410885310996191c97c91468423191c38984f10a9214fc36f9297085217c2102c647266d07966b381e5040a006400681130316004c0c3812f10ce047478f8f4502f6129c7aa81411d3a038c11f8edd04563422102cd6703ca006458b818b002606341028327025e219c08e83791ec108160098019025e219c08e8dd083cb00640068d6702262c5c0f28205042220fc1128e4120f908961478189002600640c3835306d60db40978827106621640a7811d24321b1c78f8f4b1e8a1d9c152824d0e59084610281e5162e062c0c68e41064e)) (q (ReplayFast.packedGroup 6 0x199641b93248a7f47f412b92d08193152429f818b030e08fc064949c8cb313a49fb41ed9efe07840f68ea8899f0a3ca14446b8fb635da108c47904210bae19784e902b9091e2fc8e28841b004c4b3417d89c651fa021c013297100663ae87db0ee1004e021849900862124009801902fa06240c6818708d60bac106830905da1a2c42688c0841b061c1068287114d08361978355241e1994407417d8cd2196200cc669008614fc00680190a96091c009817d1091004e3348043031a061c2678013057a114c15d40139092010c33484cf0d320cbc0c4818d06120d1c45e801306ee242c3d182ed1032196c3458883112225ca009c66912d6010c34c850d10920cbc2a28013241e35cc3d389410ea610bc1c283ab126649f423d8497022a196c1068149077a3f0a334c0430422359c18483470fee0dd438686688fef0dd413a86688fe313bc21485308de3203c155931a8d330d6444142ab8c5a0aaa32cc043099f14fc00680190a96091e32c811320b505f61a382ea8087212434c804302fa13ac1978247102e1b5c26783591e0a4fb44764247865e1ce43b1932526360404433417d8316061c1238575012a41bc0be42478ec6205c8db85cd0316061c825817d82fa0d643fb417d865e0ddc3d29059048e3c143fb404382fa143c38684a700861c0c2a485450312062c2768df50a61010e1b9830906ea129c386850f0316061c8ee80e7047e010a35cc70d1ca91a66424895d065e3c1444146698312062c02193f504dd199631687a510160b02175c18d030e0af431b82ba848f1f4c45a417d82fa08442a28189002600642a5818d048e1a646b3830902620baa235c35b065e13ac332424782fa08441238849065e061c6b3834708d62574482896109d60d54332c80f24f21e0a235c46b11820a0c08c889e88d70d6c19783770f4620643fa890b114e1ae42234247831211aa0bec849065e05f441d824706b6210c412896b12b2141c3f89545088e203c3d1855510321bc495785bb0cd219946f8446b88d60bc2421c24706b6210c57e895c9087091c1ad854b0a8a1a3c1978189031a061c2758b07101e1e0c316863301f223b41618309286d091e4b9896f09d6062c0c3884d1182210c3ae90590aea46dc3d780950b9a091c47d4843865e210a426c32f21ea210e3d29325110d20ee424883b12c2243caaa87a320aa372c443483b86b655143d1881910764a244a5483b92b21fd448448378f46415440c87b6905f0cc49924247868e091a244d09b091120ae3ae8438904f1414887481fa8961e8a407d32f06ed201e24a93068ff71254aa647f7850e217a3dbd1fd26f64b423cfc50d093214c23c5c5d71b4d16f62828495060f138c28d42c9892a5442155c0f920b50a96247921684f30e142d7425b89ca361a128c5030de108a606e8202844b10e4419422389fa458a106c377100e1aa20a3d2b12a890466a4080170312062c02180dd04da09c41b993f480ab1414027c33b1ff1010e02188a1050e2332021c27b050222aa00bc01706d2010c184804f02e60792021c04f0086005c1b5836906da0d4c18485450a961a4402a88c111b625bc443814f041a06240c6818704f2227ca40807f057601ac08c893701f2047424b8f4b1e8a3d7c6e78147059208a43a983068233004c8e34055830e005c1848043031a0aec15e854b06da0da42a28691009e0dac0c48055036e046445d9083111506de0c4818711ae22343308fb103c23e4208cc2790caa03e431682a51139015629f948127d615142de404f8086005c1b48309031a061c15e82bb0caa03e4316890b021e0892021c01706d60da4111825b0446005c1b5836d00860aac46040438a7e152c08c86d100aa196400b836d06d215143488223009e0dac0c380431142231c46b888d032219847d340438a7e152c3688659036e2174445889b111e053c285833b008506de0c481b71f8209e433088ba80ab0464362804f002e0dac1b6835304221e2c02a88c1114a217c45088b9066e0a3c0a7850b09c61b5c40688190f32094437840558446005c1b5836d00aa0aae46d8279113d015608c833b0f160844111804f002e0dac02a88c7111a235414781910556485202ac2790f16088c42e8055111d1e2e111801706d60da412dc8a7119609e44494223802e0dac1b4822304b6229a2dec07f0b5d0d0e7c7822d1fdd088e08c86d1009e005c1b5836906da15242a2853f0a96180411186910cb20d0c2a4853f0da217bc2de88a111ae175c93245bd8312410c330827b1175088e2de814f0232013c00b836b06d20db41a9821104464fac28585ad0f1609ec45288b9066e368427192688f17005c1b588a111aa233c3bfc33b0bae1094855422392d223ec11188c080ab005c1a980548b7b0464027801706d60da41a9885f10ce21ac431828f041a0cec362877f0f3205342de477f86761e2c15681010b7b05cc4134119802e04641b5886304f6217a08cc119002e0db41b5834391b609ec4604119809e005c1b5811911420da41b588cb118e1b1c0a7811d06861d9c9c2434386d20dac465828f06660d4c3c68da30e590466285801706d204641a185bd11ba24240bc8173120e357441d45bd80320da4009812f0a960db42a2869106a616f447a8661023a3d7a2dec6c7029e0a3ca0d942311750d0e08c86c7029e005c1b483530686) (q (ReplayFast.packedGroup 6 0x118408f895102ea13a442a41778856255438884a502ee13b4298850f08d2139c489446992ba05dc38884a512aa13b4298850f12c6047c27f86c512a20d64492417792ba05dc08f894c82ef142c1b389550d8a2544275884b0a164e143b487c912ba2554362836712a2139c4ac84690ed620849448177070a24fc48a4959870a24f2234c38306fe19ac234493fa34e24fc4ac88e292bb1c443cf4951829e0e0c1c084bf0eda05ba3e3c5092982123c3b487c9122d1c464aa8711125205e44a8446186fe123c23087c692a31c444a8895d02ea216c19884a50a4e3c14427842f1af625863d1882e92bb25440ba884092b3065c1c2890092a31b14252814f07060e04275833d0f361e143ad87a3101a1d9c98d8d9d0dae443c07c862d12a2256408f932520b624724acd38502de0d64495495181f225449c288fd224e24424a8c13d02760dfc7e183d11d611c46362814f07060e044a884eb067a1c4449983590a120cf44078377088e18b43d2875d070a4c6c07c905b0baa24f23e3c14f07060e04284848f0f0a1f1c48b47118e2224624a8c1751095252e34591889283216c2758940928b173484b494186621b1449bc14f07060e04499c79b2aa124a62858956924b05e4495492189d6139c423491b8baa1ff23e5c50f0e1a14c2230c4610f96535248bc38306fe047c2314913870a251a487c33f2279242e2c881e89213190c2a64907892a336a29fd055103214fa482c29322351eb66ce926b0f5923fe1c083830f09118625884af0cbe118247dc32b02024ca40ac48f7867a42aa47ac4f10dcd23ce27a854487bb13c472388f32296002447a86e3069e0f748b548f58a1e1b2c97b90f091e713c428786cb21421b7c184916b0ca218fc87892310b161714a4a420d86da0d1427c820c91db117422c8f5091cf086404948e180724eea46fc70f2a592376386954691b73d447af84591ea921b62c286b10b5d18ee0fb886c8027004c31d48998026226242bc01310ad21ae009886a841b004c106435380260d4a2a2c0130a891526009854891b3004c4cb43d380260f4a46bc0131621131e00984c68a33004c28c40178026005a337c0130cdd154e009855291ab004ca3840a38026028a057c013015d23460099556919f004c82e48cd80264c7a312c0130c49232e0098fdc809b004c026464d80261932463c0131bd5192e009864a9183004c8f148bd80263792395c0130e55105600984149017004c40548bb802636d245cc013261122d600990ae9167004c95248ab80264a3a453c013230d2296009910c8a9b004c2a6401b8026006a0d7c235035d075e8d286e282330dcc1b881d6802704641428012912b14341d74119912a0464110801291430c5c2688702913f1754223489d885e126423f419d833a36ba31dc63b1131226e1989056913313dc8579336912713e4373488f8346459a446c207005e0802445c2e305ba0c9a0c3c187003608648a2911303b1204602480831021221e14c92d6906f019c41b48838c9e1b0243fc62d21b921ee1a894ac90ef08e411982de90db00bc84945298a520fa48c2486b82a64a949b748678a064c6200cc0190871218e2808b4490bf175489c485da7863e1a42cc36f0d9a1b2c85686cf042609b4842913690af0dbc109826d039e1b241a78857254a054c9e04857869e1b241b7821326de43bc57d48518a2219dc38383730e01213619787a30f4a41543ae8521027a0572424cf3102763ac2421c36f06360a6c35d483f86e24d8211ac029046915be27a856e90770c4c7c0483780523d223cfc4ed0f3d081627a8204872b12641ca483386824e6a412c36921cd1abe27c94d68a971574357440d862a152a179c40d05e506fe2b081be86230c44a9041b98bc637820c0c1810371202e1b78dc08c9b0dbc32647f9862652923a8c33328311cde1958f6c8d230d7ca11400d801a4e22305c297267115e62ad85788c030da4a1f455986be487a2a5c3231d0115262888b110e0115162888353868a0db41064225853618aa106c70b162653420dbc707024506369da87a283170db4387827483131c8c88840c9a3420bc2021c4e31695005e384860a8027005c2a485450312062c0c68187041a004c1a0949d047e173400080c900860844300836906f206dc06c81e58ea23c6c1298fbe836f0d04a4e85cd000203240c58187047e15142a588db119619a407181e529021a440db40c983160634365836d064d010e1a080c88027005c009949d069e0d3402189168027083400b818b030e173448b822506120d4c11f809500261564334828111a2196441942258b9a00040c5818d00260846364940e802703241a388e70502061c0c586690026212446c88d5236e205439b8224841b083400b81890316061c10883410d331a647094211830e062c334883f0422249440587f90ec6244c40b80b9280e46da108c86d03160634364834f293a1734000832706de0dcc47f892902f645cc10889208ff30cf43fc880b89d6062c0c385751b3a025483788de841b005c0c581870cd221240c3818b0cd20624197887706b2199499287a30f4a1eac82a875d23361f44405820d09ca14142909047027a146a405c18b031a061c364834f0ab2527411f85cd012a000432c832706e625123fbc373064d1a6606c823e8cd30d34a994017802e22ac08c82891115) (ReplayFast.packedGroup 6 0x13d4430843907fd218618087c909ca1f1c181947e907b033418087c909ca055c0bb885b0f8e0c0c781817b107a047c4b1485b892a1f2241ec4f50e1620e42248e7c88d719fca9f40cd86021f24272814d07060e043638503019a11ac249883c88d71f24281830107060e04987846a90ab13d445286de909f193c893484b853642ea423c67b0ce215321ccc301029a0e0c1c08398908b0a6c463484189ea1b8c36f830b0bca177c45e88d92292231a41cc3450e161b8a04ec4e9013a0d649fb472b8d961c0c45083090e5613742e090a086030c043e44831869a54923c2c217042a494a1fccd5b09750c06180884a86ff1bd4263430187f220c4180878512a90c0641883f906fe0c044aa47bf8702138421187bf1aed0c062458493107250ac4a6934906020e14438430190de140c36388e9060224ea41cc351221650ac41c8417129a4d241c28840907337bc41c430189c20c046bb4839907221061b3814f0a061b1c1c18381123223a449d94d309c24b92418c953092a0dfa3d4c48b12b51e6e08a927c86030e0c1c0830087f30fe443c43018fb21f943cd87390602534a203c63314750fe627186c507060e040a785050f361e8c41787a886ff212c20387c906fe05cc36384e30f8e36b4437437f86fe0fe44a647118c5a449a1fcc84b02e6255420387c910962464388883107f2109441e4831821e147c3f2873927e223a2388c93b09c21c42231c3150125101e20387c8821f043c2b78222880f2114270893b108210bc425884509be20c4231884702e60d4436484af02a21abc427851109ba0fc446b887912320fcc1a891b9116a03e405b842f0fda045423f8485089a016c030887b080e03aa429c5eb20f5213e444884b1062118c4208845108e05cc4958351095e0d6405b91b91bde03e447e832b29a648ac3d187ab00d641543e881710a3e031420e80ea908f13842578975128605cc4938177108e0624486484786aa211ca69837711f20cb46e488be908f1e8c82a910f11092116425817312320bec282887890830dfc4a6483d927620e61c2892e9063212c3c28830906b257c0c5892690632554231c4630f9305dc4a7446388c621e23e3c3830702053c28280cc8f0b544c38389568eb31c54383892a8e23140c17d44638a0a053c1c083830d8a138c3c287db060d0bee1c183810a36118c3ec82fd05f61e6a244c4e309121eba1bfc37f023e21e2384c45320ed118e1c183811bb20c0418180cc86ff1c441bf83830a02118c3e487dd0a36138c270884b0e121f343ac8885028a03e443a835123710d4e27a83528e131c2442587a982e62462388c17710a605dc43e81770e1205cc48f417782ee05e448c46f187e215321ccd31b09d60e621eec13d26350f1e95385ae82ef0f741e381770de224b43888175085221c442283590f8e0cbc1bb89310f461e94286842f055635ec3d48934855741643ae931b05561dda3d4ce4712711c461ee86f102ee126449887c710e11bc643c87a906b20f7434d81750852212c19784970e12253428684990e220ddc4ab87a51c8e1d743788954905b143444e47a98f52121c1e3849910590f761ee895288d3195483b43dd878e05d423484a707ba13b43e58831128d0f7621483dc906310a4277817508d205dc49c8889106212344b1879f0e2625d44948940906322241ac885b065e1c244b1879f0e2625d4456921c905b1c2449e47c38e261e7a234c879106220b40ba84a7106a1434217879f0e2635ec3d1828712aa1f0c1448f47050211a241ac709129920c6276887902ea20c43e1884a906320b424388310a1a14c43898954906305dc418892e8f87142c27587c2906312344a6482d878e10a449d43dd878e0f7443a4829874e0ea429c80070721207e2748d868f870cc41c083830d8e053c49947c18b2245e23d4c17507b91c5e316887a878f05d41e343ff92c623bc457895a878f0f1c1fc83dd07fe212c24387090a5a13a41ac8d8709321f5c47747098a12245c88294c087ff05dc1e3884b07fe0cbc1fc83dd09323c144af43ff87f2175438b43c7878e05d441443c782ee1c241ff84e902ee0dfc3d48885111221c41ad8d8710d211e44408599092e0f1caa243ff87fe05dc384c42110e10ffe1ff8373050221921ffc7a909d20e0444280170e120d3c3e087c307fe027443047c1865e1ce43b18d75241e22a23d4c38112351c26455828710c10f763e0893b109605dc197895507ba1c2438987a9103e1b1c49c897108421664297837f1c8a467c73047a98e260d640bb837f0a1624e44b884210b320ddc24b83c78f521eec1e3470986b213a43eb87091252207a384c6c71b0e23f21eec82d0e1205dc1ee482d862e0c3c00b481f89d20cbc49b47c192420cc40bb8381103e21144238dc50baa10843e0481f82ee1c5c2ea893a8e2f24bc49d838108421ff20bbc17710f1118617c926282ef05dc25284610856391a230c46112ad1c464a9884b160e551440f894c88d320c441a882d27f220f2230c461070a24ea230c4a502ee11a421584f10a6214340bc817508c24adc388884f1082469c41c47118a160d9c363814f07060e04274879b12a21d6c08f8d9d11dd11a60bb871702ea212c28586c7029e0e0c1c084e90f361e8caa2891888c3118428586c7029e0e0c1c0891d02ea213caa284e925c9118628583670d8e)))) (q (q (ReplayFast.packedGroup 6 0x375a6adca33104e2be25eecbdd183d35662ad93ae9a130fd40494b11a33a2c42677c51123d1320656194f519452f76611930717d52d1696c8e8d13412c5e08987908efb1df458b930c966b06640599070962f15c41038585127126564ca89c6962708540494b119262180a57ec05700b649f257dca7314c24b645384a3f8a2237f41038997a54e24e24cac9c90f5e26e24bac1dd08f91df6853877c92e7462c3be4971848a253c2f643a18742072403448878256221a4b7d0b712711df63be8939840e24e40ff48038a22200c853945692db14ec0d8496ba77a09124b4c56312ad259e75c950f1fc125968ff847a92c7084c1a09287212d257e29c8f8289af135c26a495d86d6084c1a09097129e0f842f6495b8c1e185c811495982a642624abd251048525560cc8e6d20e1254e79e8ec302763da24a8ca472a6e28ca4a7c2450ace08fa4a6c8110bd118a60e7812d2379135626a8629064d251e27184e1182d250e19b833513f90ab61478101055925063a9932a927f14442f085e70f66235c87b45918b2216141f646fd91ae1bf2032c42f08f601948c4493d86b60d5454d493b8a221c1c84749398ac216ba49bc363125924d6018914a9267054c9ab491b923602b400d4931842e09123fbc6cb04261fda497ceaf03ce3ea2496c50528cd24ae3d9808692531714a05492794f22aa43d78aa6924b04b4095801a8cf739b411f467189fa19ec338851892470a4c17a45e98bd2178c2a6491b9236006a342c68d0d0a450a490c02924dd211e04992ff07ea211a48ccc5119de4b6467845a18b42169c2a646718ce21ab448c491f9fc23d8409f8eb8859b0b3426e491da62e06e248dd145240d2466450887a8177005421b9252815302a405d4917a9a6320248ac2990421244e3908d8892234a4496d955a921b08fc121855b249d240621c8c7291ff066483882430db639b247ec13b1e7123e60a888cb1d0e085410848efa5e2104c43d48e98bee5052091c34f0245238e0e7907e8c8b191420a48c3882a538245fc1c3040502ee05d801a915f0a6400d46758e0e191428c9411118e19d4a7048ab81ea4d3a454c4e509c22822450c5e70bc2153244ec6491b7122261b792c28c4f0b7c3139374910b0cd40af420f8a7a47d20c0c20f03011cbe2828ac48a6f1cbc29b48818eba414243ec5d50bae2eb243ccb8920ae295a43ac35b06aa32ca408c6cd21dd1f3e1ad835915a919b630f866d0f9e1e723d4c3590f51027604e8810830302740c04725813a1c9229bc09d0a6d1f9e04e87e68f3b02743ce472f813a1cba438c35906ae29b2437c1c30e5203741034869a21e279a432d017203221862ad83c690b70d5c6c3483d892a34b241ad09b29c91f261c284ad09891f1e19b8ff88f7f139451047a986aa2a4a3c4c77919611db614988088eb3279c6ce8c3e8e57070c70580c51f091c6608a865b2a7e2f72381d3b50fb11b7e271926d0b79131ea9f94bf104912fe0628e1289231d9c3b4872d0f2e509200bc34f002d0ffea1e910e849314cc1249076826b0b74079806302690e6630794a88707012406383818eba416404e833d09d64c6c0af8dc501da00948d7430f8c921c54a7b4303852646b2180c65b2a7d0bf69e68d7682ef1d9c40e8891270a033632d81152a7d027643c83010f921394282809d019a05dc3e3851b0d8a0c0c3ec87db1e0641543ae81150f52249c08f8d9d221e257c47c890d05f71a2ca9f417782ee1b1417d4177813a0c040a6838107061f2427285050f12205417e81770c5a1ddc4aa42fd860205343e4850509ca23fc3ed8381070612fc3b180cd013a03e41cc90470ee2125441a896c82ef0c043e484e50a0a0e041c1814d097e1db404e8177065e0cd419e892711f2449c887890c82ef05dc180814d07020e0c3e484e50a0a1e2440a85cd236e0bee04e895482ef0c043e484e50a0a0e041c1814d097e1d8c0af8095090e131447f87db0a3a10743c48815013a43b40bb91b712a905de18087c909ca14141c08383029a12fc3b1815f11fe1f6c28e83fb02ee245417d835f1202449c21c88e285f70c043e484e50a0a0e041c1814d097e1d8c0ae813d12a105de180814d07020e0c3e484e50a0a24ca066c09d0f921414066830109ca05341c1838112ea1b1419e8399097e1e2447f87c701f21d8c40a87db090e057c3bb86d90a3a0254909862d0b9a10749058946813b1f2428280cd0602139404e87c70a360bf43ec87db20aa1d740ae80f902ee367488788fd12220bec32a9127125505de1ff830109ea15140bb409d87fe10bc27a84870eb2027428884910aca0c3c371863f098e1bf438c872a898f131c1e9847a861f1444184830f0e064c5c2a444918a2210bc27a86c90dbe42843288309061e152498a8702813b1d6427a87c90a0a0334180883d12e2124449c8385128e1efc96a90a112560d3c04e88c28f7f1f242e687be907b0334a15812312560d3c14388c28eb31d643d4c375060205de0ab817702f51d66066875910b6248c385897087ff0ffc41e87c90f520ffc24387c90a0a033418084e5029a0e0c1c0942b10c212fc3b6876310ca24aca60896290cb191c27a83010f92139438381b727a20c24194815d01f211542b284cb0e021c0c2df841490c30c043e484e5060651fc4a643ff907a1f2428280cd0602139428d87db0eba) (q (ReplayFast.packedGroup 6 0x2484025826106312d365668a1b29ea3a34656952718dd0c6618c849509c205cc5ee9527169a54dc5ed8e8d13812d366378e8d14350986490804b04c237aa49bc27b177d098618c849502e6039c1bc8260863313846fb42619c1237f428f87d909c237dc1308a6b184627048d18e8d05262f6a130c51f0fba1ccc27089370bf209845668a1b063209ec7468115177e31bc47f953f169a196c7454e098c0a380e24d8fda9c031384a9b827b14362efc7468c6f11fe09fc5a64dfd89c22f726fdc27f12a137ae49084e11bd612546fbcc1f2a6e34ea6f5c49b1f9524dea9b89371599377e80d82571e252f765ee95371bbd379e5fa94f514e9377e56694f51959256e7dc82531e292486479804a8dc31c2c4508f290dc1159e6948d27158614145b243a1865a0cc45d9407780ee0e820d7c567035d21de0148876909b139442648ef8c32256a156c33505590ad615a8920806b00d447746458e0e19126e9c3472555243e1b4890e85bb0b74a1749438656250a49ec3591279212e339884a9adb084c3944837a44620da15cc36f0571154e1b78552915b0cf4456480f865e203a599c359166530562818e6681b70c5c06d48d5868e23525f8c0b504452f961ab835914e12f561ab835b06b229d25b2c4e327b92d7624a83592a952ba61ac85051bb1251e4178a1891f30cb4202c4951bb1012e0258ddf080923161979318917313941978dd88097108c02548878202465a336cd75172d176e24a8fbc86970d2c45c86e2880b012c194c4231995052e18c811d1951012e22b804b02960ca44438947080a23e428283590a3a1f643ed87e520aa416439c910f29a62ba4a5494690aee2d7434d934917c223145ec84bb23f617462e885db0cd92d76025814b0652221c4a3840511f22ba41ac85050a3a1f9439c94d316ba51dc5f04b5d8a0a14743f2873906b244aca3b8c331bd62db257fc5d509752ba64a385050a3a1f9439c882f186d23e64a38a7529da29ca202c94711f2251c53a840512f523e6282851d0fca1ce4400882f1391221e194814b110e3c9c47c84e1181d23e608783590a0a14743f2873929a62f6a443c3290296012c5348a7509c20d6c281851d0fca1ce4a698a61110e043c4bd4887aa8a29d2194cbf902970a040a5427595be379c570414b82961384665414b8096374a085c8870145012e0858be50a0a0d640258ae9128e14743ec87e520aa1ce40b781150ef2534c0a5882f17e643f45f0414b905e14540c48bf2820b138c689404b80962ba40828275182904160258ae902162f941ac84951bca147c194832d06560cbc3ec8b6517b226fc82a80b50ef2088c0828be88097042c5f283590a0a138428e87d920aa05bc08a8d6d15d22f9428284e10a3a1f6482a810b0ef20d640b781150fca1ce4025814b0d160dc41ac94d3050e479c5ae414b850e2d7a025cae902162f941ac850509c214743f2873929a61f6482a87790fba1ccc288804b23d21a2c1b8834f06b21414270851d0fca1ce4a698bdb1b5a0a2457f404b8a221b2c5f88bd5092a3794144832f15f226ec0cc8151016a052c334822306360c5438288f9009601cc7c94df581da02725f2cae914d509d63838275061206da574c28102151c5e10a821707ed042e085946d0e2e2fdc53285050a3a1f6482a910f17ca44442828c010a2a1c8c7fc87c705ee2f5c0b7811521f91c5e085946d1be614743ec90550e2e4444550836302de332c08a8cdd0a2a1c8c3e390fd18951c5e085946d1be637da085c10b17f1052e32d86870d021a9c45087168217042c13d8b968217332c28885151bf647a41b8868b12760d3c6f984e10a3a1f643ee90550ea62ba427e80b502d203e4550836302de05c44838115029601ac062834f016a1a2c28891e9162203ac2c68df5085904160a883710d1614448f486cb052607c40858105009645142c7812d12452ba66f9851d15d2336c4fa953b189526064c08d9d14f12ba63ef87350bee0d3c6d68cdb15d2166c5934dad8332439c0e58dac9bf7332c6f984e11bef14743ec9055190e443c5504df5893612026f9c505154137c65168bd11b32349a4ffcb9d13fe366466a4ded9e2e094c7dd4deb865a37926f4c3471101379e1988de5892a538a6f0c32d27bd101628184050a39377e1408c0e8ffb0cb490744b7867a17547fc84b70ff9375e28f833d28261f6a6e9d53719bd2ba6574861c9ba312546e7c5031cc5371e2ea8bd29b8303dc6944dbf97f217e466f45cb87ea172a6dec1b3007200d411144d589aa358a6ddc49b2311220682c88808d0b161c23d402d86820a4c4879131228a04b434291e6805700bc01680b3005536e619e8ff89b6b3ecc0f38eb89b673edc7c34881a50622024b6c3410a2224448f4868b0b1e3fdc0ec8dad0c0654fc003896c9b5f17e473c49978a22081c0c589969b5b363430149318a9a22844984d55a1ae355412041d78d924af427e81d69b4b185c81348fd91fa3d826d1c493092a302a0ebc1d711412c3e8a2823e8ac716fc91b42c38ac60b0a1cec5810739267e5878439133d36561a0837c9b1b085c74745b9a61a11ec08a8487063102fe10980bf042616e40e288c7251a246a242c5110dea1212337ce13039e19ba6c5c4951a490b2669d8d3d059232b264bd10f192d1b7636e85e124a5360e02e90b49acf1a2c4124d638d96) (ReplayFast.packedGroup 6 0x14743ed90590096056c02d802d031610f461b86a102e6272a21ec4e10096056c016843d0efa05cc27085050a3a1f6c82c87d920aa1a84497443d89c2141428e87d91032224432d9055270a0454025815b005a54fc0b984e10a0a14743ed9059132a10f44e449958d421f1c4dc49758926299a497d219137500b6025805b031600b42708e1d125d25be2828493192d25a62498ab692b729fc21c8986925f124c67f402d8096016c0ad851f0fb600b4488817320b2062c2dc402d805a012c02d818b02b61c5e4978173067e147c3ed84e112221c5a497c17309c2244430094f517b924462709536834720244c8402d8096056c02d851f0fb61d740c58051122224bc33f836923ce04ac0968293067e062c0b98261225e21ac4598957034600b2497c51f0fb64164270953712432b849f78a889223016c3cdc04b0cfe1384a4b81152a7e14140ad818b2a6e34f43e38c6e8efb53d45f947178e2e53d465f471789c218043ae888129ea37f2300d4f513dd172e24a8493156511be19e8b8c887b3a345f042c989c254dc5a6405b8a2a012c02d84e10592121c6d18e1f085e14441b691092222200c237879b245e10b46f642c980960b2402d836d02e610f40ad837d0a3e1f6c82c833f068224844ba8e248593012c0ad805b02e6172c21e851f0fb2180429f82c88c03147c3ed90590eba138449094f5067e26544dd888117e5172e28f87db20b213846f585b993221a84570457180c604ba21ec51f0fb641643ae87d90096056c1b49111019e1804a93830b068224842f9826123463fcc13d8dc684c32efc6fb405b82b6138402585150e36016c243826128e610f44888571022a11ba2b8c511231249f42169257125d10f621785110d1633bc032843c84c3016c0ad826088df12542498ab31b563252130c5150e361444243804b1b46098437a8065085e10f61ec847a84c310bc38d836d19de200c130895b132d098638d836d0ae1016e025817304c210f40ad804b08de145438d842f0b7224442db851f0b9236cc497802f2302020402d84848b931f6c82c89990d422d2a2dcc5150e361bd428f87db20b20db42e489210b961444270896d234216e471245cb8a3e1f6c82c84e105e246341768115025a04ac18594971c4a0e5c459823f125e4edc12245c986da359c8f3856f8b1e3fda237c51508590e5e52286a112ed09862b7851502b61c6c025843d19de24442db851f0fb641643ae84e104c20e5c759842d01ba1df47e84397933e2d1451a94f5161109862b7851502b61c6c025836d0a221c143438681087a33bc48885b7067e10b4130917508de256c06580510b92172c06c936f12d20c6c38b8e05072e15aa4b4d36f047e0ad43c845cb81d601a445945c98be6456a0d4c657022206a22b7c51502b61c6c21e8cef0b6e147c3ec90551ab615bc2168fcc8adf16742cd8c0a887b012c217815b0ade10f428a871b0a3e1f743a9836d174a121408a9417147d10f602580510a2a056c38d856f087a1bd42e4842f0a2213845d284850b7204b40958e25068222cc58885390a82163c2f6918d048910f637a842f06da144419f8ba5087915be2b7851502b61c6c025836d0a221c142e4842d04c211bc3438cef0b9645544adc0dd10cb256c3bec2571e19052e1b194f50296279461e91511955172e4b78011000e2c5a2b7c51502b61c6c025836d0a221c142e4842d04c211bc3438cef067e032c3be807301ba01e44b4801b0be6172c46b81a1244e165c2b745c9809610bc28f87db20b214540ad871b06da14440288921067e2e9443286f5087b121423d8dad147e01cc07192c9216642d400180151ba60afc193843d0b92087a6d6c33f06da36b40968d670526072c30185c703e2377e0aa949300052196025851502b61c6c1b6851f0fb64164490833f085a144467787050d0e219423780cb1c561df63be8dde9c5701cc03c8969003617cc2e5915b0abe235a6efc96f01d6532c6d8857910d92e964b9807324ae0f64aad4b8d866e25f24bac4e106c64bf428f87df0e6a53d413d8ddf174a25d45c64969833222cc8ef896912a92196288901b0c1e184c4324e27950e3a344c74e2584f6292c7468978974b2e945ba953b135515be28f87df0e6a15bc711861d04ae3c3a711c5d50bb229722b7c51f0fbe1cd4270836329ea4bf42b78ddf8baa17645c74995937635d45af492189c2265474686a117c115c6074899684c3144467787052036377c12a85711f69056e025942b04c22484270815b0846387e6d194b51c3b0d946d48e118926558a6e7c34509c229c45df897b1b9e3a345318a6106d24e0c32a82931c130af42e680010469069e45988a1048a090c10b9145034e1532700c9911d1a2a222dcc3630b7137f64f78d7517212f767468c469663044400d49758b3215be12b861c883f25d423d415b84c2248402584e1083e056c0b9953713823a342b7836917b915be28f87d917ba29acaa98bda82b70984490804b02e6107c2708b4d02b624dc18c415b883e0d1436484e102b6303453a8de713962cc41b48be32706195414985cd0bce449c9c38001021200b20adc4e11436380404a851f0fb61d74746815b01f215bc6374df794be35d44c84debaa6e29c44bd8dcf2a76298ca938a60977f1384281953714920bf44bd431994ea2dbc4e5850505f90986211804b2856))) (q (ReplayFast.packedGroup 6 0x1ccc37080451c0127ae4798ade932f1d743ed94e4925f1384281892f132a201424a930705fa29324cac50309c22b2424a93071aba011453b496d89c22a644cb8adc925f140c2708601100a125428d87db0eba35d452a480585fa296a3ffc2fd14b918061b584e10682084c022860110ae034c4358211051a0a64459823f031e1ffc6ae8a7e8fff50145424601950e357456e400d809e00b4270800d0ffe2014497899513d612544798600925f24bc282836b145e26d48888d770fb20a1482a872b1341201628284e1005a25b44ca89eb092a180428d88050dc127ae27089eb13bb108ca98499593da4ccc515496d943224be9888a1a8fff0034282802d11ee1f6482a910f276a2792006c505009e00b427089dd125e00343ff896d092a53d428d87db0eba54646fe496d8a0a23cc4b647ff8a0a13844ca849529ea061e17e8b8e801b14142708b450d920d149888b4d092a146c3ed87dd0eba1ccc6ba89b90526003448781552926000c09692b2801b0a4c98883450432086c0c387ff057204b4095868d001a006a0c3c293092a0dac57a859b28c21aac32d862d21ce54fc7369387039e04ac0c34b4d85fa2f425a2c50509c22d344ca84950a361f6c3ae8d7517a62dfc3658cef05f6359c19f829300c609946ef888a932b0bf45e7492f8a0a00b42708b45125e265424a851b0fba1ccc370804501c91b861b585110e16534438085fd0cb61a04370499589c2265408e90451b55265665e870b132924be0168b4509c22d8c24a892e96c74114a988cba969b14145a64b4584260d041b584e1008a2d14988885701a621ac108828d053222cc11f818f280a31ba5a2c505168a125463f8b4da68a35da5a2c50509c2146c3ed875d1b3a31b24eec50506d6138447b87d90fb6415440c93f30eba443c9c28891042636746ba81150cb62de4a9f8b8691ef14146bb446f892a285a02aca7724be2a12027c055005a062c47b804f1322140c2118ff90f7211bc0228978809f062c28289dd161241548878b45276a013c4db4b45809e26a24eec50503160dac1098045162e1f1c4ee4b178a0a4fcc584c7d91aed23de0c586d11b32299c5848a5f0a06108c71188f69613299c0c586d1008a36e4281892116c62a224dccd9d1aea2e024cfc11d06be221a072c7d90fb641543ae910f1b3a311a02ac02d133e015424a89b916122c5c4bc842301c92c5e24a86cb06d613842de94f50fb6416425992d91352269c2ea911119de0a4c19f800126c52c2624a84231bad299e19e8c58937328fc1a087db0fe6011451f87db20b24b644e940559372299c4c680551365299e6cc8db90a0a296a4dcc6cb09c20d041098761208a14743ec87db20aa1fcc4c685d50f8e443c00089d9121e27aa4cfc5150da21c6c01684e1133e12544dc87d90fb6416453384b30d422c244bc4a67a0b24b641a087f314ce26444be93072a4e25fa4cfc99f1be2140c6dc804f13652c2624a84e10b7a53d43ec87db20b212cc4db93b51351299e109836b27e601144ee4a3f892a26e6211851e933f285c69d93b31591265e2118dd0932b0db46ca496d997a25b45e8496f80f2080a4b6d38b221d252ea15948a9223139426f948b0a8a2842072cddd01ed03266ce8b768097349c8519111193d00b60168c0f019200b402580e509c60f5a072c0c9005a012c07286e983163452072c04b005a032455c80e507af344c4798d1481cb0d8c6888d15092a16f4a7a8f030fb6326408a90590d160f5a064c02d181e2444016804b0192138c2e440c9805a2ae41b289110dd21814016953d0bf254dc4108fbd1c5203943b58115023a04fc8fe80c919312446016804b181e24442728173140d24461b28d110f3717e42ed477d9aba261238bcbd91b3a26fa2e4d42b1a2511f60b98a1087af54fc96c8c5c82b725bc28d402d8846056c0168a6a82b7012c0b9804b07ae062c016815b09c211f428e84a38a062b3223ec4e10fb64164a9b85b887af012c0b9802d02b60f5c24a8add131a17543b088f687af00b40ad851f0fb641644c386a1159501de713846f1b8900b6016815b00961384282851d0fb6416403b43d589c21df4282910f0d4226ea03bcc210d4205cc4e0402d89c2141428e87d920aa00b40258363125a05bc08a80770316181488783d5027e0324a9b8cac8193128c064807f04ae3ada064c67f019246ea1eac0770096062c0ad879b0e2d01de016815b009601dc27085050a3a1f6482a8363125a03140b781151222252c24383d500b614441b6842f2312200c432914d1bd90f5627085050a3a1f6482a836302de0454488894b090e016c288836d085e11f440183d507ae1384282851d02e6081c75985c89297121c02d82c98a22252a0a5c4e1125e12cc1644077805a056c025807702e6052c19f84e10a0a14743ed90590fb2415449784b312da0b220a5c04b02b600b403b84e1029525b6440910f13c924bea7a8caa859353d45c3407785921414270851d0fb241541b1816f022a24b4345953f04f601dc5bc87c7177901de3458cef018a0db41a082f105de163c4b68299162201dc45942c98a2a1c6c0b982c8887b1254564405b892a34ea016c02d00b625d402d804b02b600b428f87db20b229cc350817312f5016e025805b005a062c21e892f09263032497c4e10a0a14743ec88191c224b4221ec4e10a0a) (q (ReplayFast.packedGroup 6 0x3428a87232222159c281835b192a0e8457a8c97a08a2d946894af5801a012c5ec85150e46444457a8566992b00b462cc151127600a43d08916989f042c3d14af586b6140c57a8de527a62afa623d46d29ea3212605c32f09ca14141ac884d1bb12f86364836f04260d3c46a895902252f66025800d19952efe6ce8c4896ff20ac40e4b63822a44ea488cccb107f0a1c5d546e9a0b203da35ac4e529e9159e66a8ac306b2159a2e4c04b1e4d0f5e38a92b68097003402586e902e6003455c804b1296140c016800d140e0f5c35a8c99221e04742e487671c520cf482c860c8d6b4fa468993b5276620343e98baa87af140c28e87410fb62eac82c87d30b9107c62de812da13603da025c173177e012c8228495001a2ae448894f51932411424a800d12222ae4282851b0fb6416401683d7140e41d40968c5c80972efc0068ab9001a00b428289110a3a1f643ed9055221e326482c875d00961ad4503812d808a549c3ae8911025a1c2c5ec8bb4825b0114a93833f0eba145438d8b6319de0beca67883f025a025400181f08d6b416448886b51422274498887af141d1ad682c953b18ca4c4463187d30d6a2dda025c91100962dfc07b804517612f765298bd986722f625dfc02d001a2efc55c904502e645cc64c84950a06281c27287030a352efe0068173177e2ae25ecc15d17a303e432a9126977f344424a851f0fb2415440c9385112204545df91730cb654fc64c4bbf940e54ec62e4ba5957e201c5474b8d987610e44f14b87930a367453e4b7f941a367463040c9819226b25b1d059176626b45d892d90eda2dda57ac51d0a3e138c6c5477d94fa1df455f49cf939e1a84627419f833e0822494c92915ea0fda5a6c5c10be12d162598a18962f01fc0754997aa8a26ca49fc50306b610123dac723286a17ec2f6817a886b10d485d443d8baa2ef21f7c1c325de0bb408a8e7f107501561b7913c801b265c270802d0f6a003458b8055127e108c28f843d1c9a214454885fb0bda0d545a64055962e00343da899709c200b43ed905900aa0fbc4288aff159517b61a680b520f609d42f643ef8fca1ce41f7496d850e292a497c289033229121f7c93d29a64d2453f40558fca1ce43ed90590f7a1f6440c8b17001a1ed44cb84e1005a108c02a892f07de0ff40879515241e0cb452543fd850e29321f7c35109fa0dcc3658151042602d483d892b09aa17341f783fc84eb0d3410980b5129d0156211893d04ea534c02a4275821e09d249dc2130cd109d649e84e104ea2bfc4b6492f95223d1c565405580aa2a22006c7b5132e00b45a2800d125e24fc9a4893b050e245c52a4b4d959629542ee934907f229fa497cb45084635dca728760801b2d14006892e968b2c5c3ed905909c22bfc3da8997005a2d1447b828714a92d164578b19850e2972457c36f02a20d3410980b50cd241ec48c88af04692c5e00687b515412bd610d826e95cb0434083892381a2034c00d47b58a0a35dc3da8505132e00b43ec87e520aa1ce4887892306b20a1ca698289170e14143ec9055221e084c05a8c3d20e22c624f5c0d3038a09c2491c5050fb24154887800d190e1ed628287b51aed23e647b89168f6b1ed41ac8505132e00b43ec87e520aa1ce4290817129a60454062891911f219fc977913b050e0a2457248f9805a265c28287b506b21f6482a8171018a2464290811506de0544006851513d61b241a888f9052615fc193834b0e421a2c6778265124523e601689970fb21ed4085850506b241540b880c51232148408a87e50e72534c27088f90d160a1c1b7828915ca070c901872893d714141ac87d920aa05c406289190fb6416427085150e46444408589ea8f6b265c3da800d15e92c260e1807f27952bd62828af51aed0d2e27e92bd07be0d2a57ac02d0fb2042c27e8151085e23dc66f8b97222233bc6b18929050a382c59348f786de05441098857042222be68080d101a622ba3dac997001a1ed4282934911ed245e1a68213016a3404334907b129e4a142f685bf26e123de66e87c718951ed64cb800d005a1454391911111ee1f643ed90590f6a00b48618cdd01ee2e5a47cc35929a6141448b88f9170127ae4f5840516ca0cb45e949eb9aa212cc5e8491986de05441a68213016a48fc408894f0d751ed61b7815119e224642598b9d04261ed415a866882170dbc27b905510324fcc3db830d0432073c45a810b02d1265e0068f26927f128c6bb492f9be635da426c32f109a4c920cec3730a224b8c2fd85490e021a042fe86c904260d3c49588a1033a4ffa495c34f06e6084c87c892b099200049b785cd0162412c3738087034a1904463492b86e6084c49f90bd209602c40d2892a830f261c5658d9914a900360b9800c809f36746ba8b7e801b00340c5804f005a061c497942b15c124be0c3892f100b140ca1587ff1aee01143ed882b150d061e0c58187100a1414a1584e105fa35dc5e987db008a1d746ce8c82830f0dac0c38b17063650ac2828d770fb241548d1910f13d9061ea15850506d6265c82a93f3221e0c6c10991a3030d265e2828b08925f50ac4c74805a85628ba370c7d90fb641543ae910f1bf90036027802d001a261c49786e1132e201421194e50fb61d74a8c8df6900b1d84402499795ba297421189971ae91b864978acb13d6125421194e50fba) (ReplayFast.packedGroup 6 0x3438c850309c2201424585f11cde19ac54c83311ff11c662e8829306320d1c270800d100a122c2f88e6f0cbe212c05a871915ba44bc49789569097138424587e90fca1ce42f8884a91d7122c6d74805900a140c3db484b86b655141bb8331131d2016895835b2a8a0ddc1988a208ba30c6400685d1100a212c27085f112da13842458e6f0cd617c44758a77084654dc47b8a6091d723ac19789d291d70d6c270848b29d1212e63388058a064fc43dbc7ab0e831f446bb45d18632138400685d109161fa43f2873927e217c454384e10e330d6ca7545d188460d6c28184e128d21474a5485770fb61f9482c873927e223ac63a833116ca3d1c36c85d10dad1c0e2448c008dc3192448246a3823e0522300c3fb1d25172633592ac8a2f54fc412917b00c645749b3440383a254d218cc00d01ca0c640b9930519ca122c27084230a2e1f743a987db0f7a1f643e290550b922aaca3f811f29ea367c17b8c8f018a3fe448c8cf1173a13f41a885d9064a03e40b4809508060a1425e8b2d08ca196ca1c432589164f6a18cc00d06320c9428184e10846180424585f10a2e2a2c347d2cb0fb11806551953119110c9618c800d09c20c942f88aa08b73073c03981fe864b108c28184e115460d9ca838d772a6e24b46d4865b0fb22fec06285f720aa430c9c28b99022a4f3c1428b28863305cc072430f896630a2072c5150e0603940bd426183322554a8e82c081cb003450d84e1298e1a3c245851b0fb61d74130830f01ca01143708df681cb1f6c3ae8d9d01ca2a22187c13309c2531c347848b0a361f6c82c875d1bce09dc2118e011bee16e418c830f033237ea18cc48b1bce09dc54d81210d2644a4192426189c2531c347848b0a361f6c3ae8d9d1aea4164130824b0d422a4c1a2831913721d046fb4319a7d21384245851b0fb2415442b86a30c01098627094c70d1e122c28d87db0eba108c38c831904ee098238cc4e1298e1a3c245851b0fb64164350875d1b3a35d41a0871914ea2f8c5498741a8fe0bdc0ae80f90caa4a8238cc4e10846531c245851b0fb6416413b8e010b720a4c13f89510caa206a347d4c709c22b545118d7705fa1f643ed8bc720aa1d7482c910f1b3a1a846598c771a920da4022829327d230ac1928363092a3c0c08a8ef905de164c3478641103609fc5a94703801a14540bd850309c21c0c24585f10a361f643ed88190eba41643fa87190c5235d421195370d422934531880513291c6627085f1130e1384281848b0a361f6c82c875d0be235d43508719100a180452a471989c2140c245851b0fb641642f886a1084654dc53993e91b9d1c0e28184e10e0626242118d772a6e1f644e1905510321d0488787b71362279c0e1828513351c0e28184e10e06240424a84231aee54dc17e87d90fb6415482c87190d422ddc3a0910f17111c66536892b13b91c0e28184e10e3235dc17e87db0e06295c3ae804510951c6628184e1084635dca9b87d90fb629b482a875d2a0e4e146ce871895eb1454aa74a93990630dc0228bd293bb13844ee8af49203138448086d1167e262454984232a6e4c1c5368b77900a2b4259fc4e10a361f6440c836729ea4bf496889e7018a17dc211953705fa2fb48a98b889203138428d87db20b22bd4a7a890095eb32c46dc89e6925750ac613490193121a8456948998d422a62428c98910973674540484799ba12cc5cb478b80ea03aa1cdc121023e0e6c32f8a9a8c5317c43fa897e8be30d9ca3f45c99556300c13b8ce48acf50ac0bd43dd8fb61d743ec9055221e4e141ee8cb089ab271c50f827713190c9656f8c351a8e09de1b1947e821b2b4c6f48a8082171d744808de91a89012e460832511a900b61ad83551945003602585c9005a003433b8e4d0a2210bc27b849d0c96115423d810d237e1b0a006c4d5005a17240258bd9001a042c13b8bb5065a20fa13bc00d0b922f6402584d504ee4d240874277801a17245ec802d09aa012c2b3810b84ee042a26bc4250a3d09de1a886c906de0544217849d0c8e0814885884b020e0f7c2b285f1081a16fc5728277039e222c44c80a3108d042e314810b1a521e2c5da410b9572135c0858c4f27e120fe3148ac3194619362828df88c530d6c1ac8ac289af19fc1b781510692154c1498e59227618a42bf854d025619342b5937700360af410c82b48217318c53e810b12c1135601685c9009613544288e4d0bf617b226ac02d0b922f6400684d511ee135c195800d0b92012c9a48c5c89af34441bb87a320aa135c2b3cc9920ae2ae226ac213016a0d3412285cd18b234446d384d50656318c1449071168113566508ac120ae34a2087c32d06562dda025cbd90b92012c006802d0a2a2bd42b3883f092a1354495832d0656043c5bb492b9a220ddc3d19055157214148878c9889af328c3bc8ac289ab0d4427e86c902a2084c05a8275048a088c2f08b3f0a220dcc0ce892b09aa235c4ac84d707ee43dc007812f090a36ec1ec4b3f816a088c3908913089a3f8241fccbd0f6a0cac10980b518c20a248388b3e8f6b2ec41968cbc8acf00345ec8af5009600b428a8ba50ace1ed441f4d1186aa0d645474cbd957e327c2828c9586b237e25d2c50306b63254271833116ca2e946fc8c9e992b3494650917315812bd65ec85c9001a00b457a88f7107d2bd65ec85c90096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bca1eacaa109c20e5e13b8bf885fb01dc085804f02e609f627085010916146c3ed9059108d01de006804f02e6335a027c51502f6042c0729519001a09f428084e100ee51fc17b848b0a361f6c3ae9059009e3fe450c404f809e367424191b684fb1cbc5db82fd1425061ea7a89e4829725e4259898e821b052c0c3410b84fa44ac085827d1e4e05cc02280e5063203941b6834706fa0434270848b0a02146c3ed905907aa1354090800d02661f743a984230c920e5c0a48f551ea601ac2948db08c9305247aa8f5303e614a47ab44d5913225fa086c0e5001a043418cc70b0fad043618c8989021a2b4a13ec10b001a09f426a8cd709c21404245851b0fba1d4c3ed9059016a321c09094f514f21ff4830822289ab138466b85010916146c3ed875d09aa53d44c041238e0e048a26acc390872277a13ec10b04fa05cc26a80e52a321384280848b0a361f6c3ae87d920aa01dca3f94f51b3e0bdc062895d012a057c7fc89ec89ab0034397817309c235dc3ec87db20aa1d743ac910f10a109f60b9810b01ca5464006827d07aa01de270848b0a02146c3ed905900ed0f56270848b0a02146c3ed90590fb2415413b83d484fb05cc13e84b78e5e35da18cc50513b9042e07286cb0a2a1c0c08580451cea1e82085c7032256042c793410d884612da085c1730e06042c270848b0a02146c3ed9059052603941419519021a0c644bd898f0baa09fc369910712ed0c66270848b0a02146c3ed90590eba0a4c1a3888114e609fc1cb819910360aec32b80f92a36255a086c4e10916140428d87dd0e661f6ca3f827705ee0434130cff9139104363ae8293068e22040ae8c3301f2449c15d862d03324b34582410b8e060394006828302e6546408583190a0a1922085c2a109c200343ed90590f3a042c24a8261292e04344c44261801a1f6c085849501ca0dc408a91e70cb60982085c10b143d09863ed90590f3a1f74399875d05260d1c27084d51102042c353827f0c5a09845a844d589c21354353827f0c5a206c4cd479d93861a8461447038e0623e4381800d0f3a335c270848b0a02146c3ed875d0fb241543db80c51b3e26023dbd0590eba215c3fd479d8e060394006879d01ca5464270848b0a02146c3ed90590fb24154109834106e201dc6cf80c504da25740e788b310d60a643fb4077884601da381c0e5001a1edc0b98cd7069a1c0c2708805036e1f1a402ca7904ee2f5a3e3c4e10a02122c28d87db20b21ff413b87c718011ff69f78aa88e0702d427085010916146c3ee87530e06088c07c832515411c0e280848b0a361f6c82c892704ee2f5c3818bfe8f6f039400687b68ff7273c21c93ef13f91ede3ce84e10a02122c28d87db0eba256c27085010916146c3ee8753064a09dc5ed810113811e7613e872f0631192651f8ad08633138428d883d19ae0a0e1a094ba84fb1f6c3ae84e11426367463340e581ca0a0c18c84e1001a09f4324879d0a02122c28d87d90fca415439c94c114be1ff454d479d978e0cb443a8cb306ee1e8c82a877915a91d062458dd88c9344ac49e84e11a621404245947f1bb20cac544427d801a0c6414180e504fa138469885010916146c3ec9055298218a61438a5e84fb138469885010916146c3ec9055298218a41a588af14ea09f452346299a621384280848b0a361f6482a94c10fb6416431488f7124118a669884e10a02122c28d87d920aa53043f28739151217465ea94d2869702d40cc907101660854465807303924a8a187cd73178d0a0e18c82830c520c3c14384e1091639bc33585f114990c3e18c828309c2122c3f487e50e7237842e88293063218a4141830f06920544270848b0fd21f9439c8e6f0cb617c41ad83750a2a1d043ce84fd14920dbc15c857f0c920d2a3cec377066229723a0c4e11b5d0c3e270848b0fd21f9439c8e6f0cd60c3c6f084e10fd21f9439c954513511c6618d830d057d0c3e14384e109161fa43ed875d0be20c3c38c86e101f20bac4bc471989c2122c3f487e50e7239bc32f8996861f138424587e90fca1ce4a3a93de85230a443ce42838c520c64281800d05061edc6f08503171235dc3ec9055221e295a141c319001a1fec2e88319001a0a0c24a8287061d0a0e14983490e821c641b781510afe0dd427085151cde0a0c32d84fd06960ae4324c7210c924d0a187c19717850a0e27087e90fb64164737865b061e0ae440284b305062d42402c35b0a0655245e2430f861e2d9a3fdc5030f6e551414389b08e330a1c5b346298ba20c64270800d0e321fec402848b0be239bc3f4866b0fb2206431482892a7a212e1a380b514c628dc0cc90da8c532014270848b1cde19ac3f487db0eba1f6440c85f110d20a2442582130c5228dc1978b0b02bd212e8a089bb10962be2434c4e111d5212e3248260900b44ac28187b70a0635dc3ec90552a8a21a44c447fb8e321b242e8831909c200343fd848b0be239bc3f4865f0fb2206440281510f42138414484232a7a254444e8a70900b13843fd848b0fd21f6c3ae87d910320a4c1a38375051254f457a8649113a1b849c380f905d62f844c947fba2561b2427087fb092a1d04144880505261b241a3955d113a309a3a0c5032a7a1d0441047fb8d920d6c3f48fbd0fb217dc40c953d051220149b8889d13861fec613480591aa2c0238cc5d10632) (ReplayFast.packedGroup 6 0xf54508431199aa122c2808d29060e1f6482a94c1158509f6006804f019a347413e8ca30242122c1888ca3001a34745618c8109621caca158d268623003402780cd1a3a09f42458d2909c6320213ec00d009e033413e8ac31a3a11f4272877128fe1f6c17b875d1b3a05745e88c6484fb003402780cd1a3a34a427186950fb641646e08bb515860d0427186950fb641643ec90550916047c3a3827725f60bdc60c80c50db217343f983110cde2842066c0cd009e00346868105009e3262082c48b0a060d8433585c909621cf2066c105019a09f425b804f19960f540278c5d009e469c55c44b7801a03340278ccd04fa04141408c1111ee0a1c5d6427d87ba12dc0668105009e122c281866d0dc203e413e84e5130a047c1b386ea84fb09f42f886950e962a7a336c66d09ca26144f991a713a119b613e85f1153e393c53e44b7819a0414027800d0a2a1c843eb84b709ca27cc50690d913a112de34a866d213a12da1eec04f001a343217ec4f50caa4d0a066c105009e003406682fd009e122c28183dd09621a3c2e48a8e8d1f50ac38143dd8be21a543478a8e85fb2aec64d917328563462066c173020a013c06683dd09ca252c17e43dd84fa17c434a87d90fb620643ae953d170e29a40228bdc819b013c281800d11522aec50480cd27d23462082c04f020a013c1ee8749091617c434a8ac10fb641640b98a9f06b612ec3078fbc8e93013c281800d1a362aec1b38749199a0cc414082871bf230441448bad19364fe459d474982e60f76a45804f07ba09f42f8869515821f643ed88190eba41643fa8b870fa62a3c52983470ed90f76a458503009e00345048d1b15760cf46058ccd019a34643a4860d1b3a4c6c62f80f9027a213c1ee8e290c2a1472306c5030eb61d743b188190fb6205c968860d0a391d2619e951f01ae17e443e93b318211cae1af86630e911c0e93b933d193d17263fa81210b9119b6336848b0d2a39bc3f2865f0e724fc4630466d98be3464195893e89c305cc66644b7977e27ca259ca0f0912274217eca0d267a261213eca110be22612066c367092a4c1c6ae873d1e06326c0668c5e824704043af410d8682033a085c66d13e90396282899e809f0034072804f04fa0bf408684e102461a543ec87db20aa4164a60848302162c62091c4e1096e1f6c82c8aff09060a1c5e2410d84fa0bf402780e5001a12cc091810c89671eac3e884b70a0235da086c0b5069a0544270810d0a02122c28d87d90fb6415482c94c1050212cc3fb85ed127641ec2fd92a90b9a1c0c06980d10976223c5439515153112ce57f8a72821b02d41a684e10e5e35dc3ec87db20aa4164086872b0bda41ec2fd85cd097612cc381c6cb06e219e448c80d30e051cae57f8c28821b092c08646958a022c5225ec287051228c2259c78915a50bf602784e1001a039413e84b3097a1404245851b0fb20bf414386948e230a1c52442fd801a0394027827d096612f427085010916146c3ec905529821f9439c87db0f1a1e4c1a8815115920a0438882fd14c60a2410987f70cd20a3405a884b031e088c53b80f906560aa2388c04f04fa23dc27085010916146c3ec905529820a0453544bd897a0a1c5db44bd8e5e0d440a880b51aee088c3ec87e520aa1ce408688f70fee1ea474394d315021de461f44b3809e003425e84e10e221404245851b0fb21f6c82a9059298212cc5654711865a13843978d2d080a19261ac8ac4897b12f4027800d1e32138432485010a361f6434ad05529822952324cbc51786295c3978b5c897b12f402784e10916140428d87d920aa53043ed905904fa0dd4072800d0a2a1c8c1408649115e17b42fd869529c11c0e87b84c104260d3405a893b01a205a401c8959003519268958afa897b09f402780e5001a1cbc1a6815106ea1b2c28a8723050212f410985ed0fee17ec89f862729c112f6614887116ca309a230c287135d108e1448af285fb0d54230920e84fb013c1ba8f26821b0a0460d410b89c22bfa03bd2350c06163c412404f89c2003403b80e5021a013c13e935b28be0bf4280851b0fba1d4c3ed87bd0fb21f1482a810b0c92108c38185d90e222a2c55381211d0a198c07c8465044612f4970471181ca4d6c270800d28be140428d87d920aa372c6434703949e1a5e6e58b828c93013c086827d07ab0a4c34b42fd801a01dc66b427d80ee3c9a086c0770216003413e8cd680ef0394027810b00ee0c640b9810c84c30db4395939a821b03941b6810d02971c3ca62410d89c2122c280851b0fb64164086814b1b721ffa086c4e10916140428d87db20b2098408684e10916140428d87db20b21d743ec905506da549c39582fd1aea2d1217ec4e128fe0bdc24585010a361f7439987db0eba3fe44da8bcf15e605742cd80f90e221aaa130c4e128fe0bdc13b848b0a02146c3ed875d04c23fe46ba8b6c80ef013c08580e5063200340b9872f1aee1f6c3ae905900ee0bf46ba84b314410bf64d88a67178901de4c48d7514ad013e085804f02e601dc17e800d06520f52241c351036d0f5655084e10a02122c28d87dd0ea60f5408f848302663d4c19280f922fd120e27085010916146c3ec90551b3e03143ee87530fbe1cd45cb85d9050a120a294c22309ab03e41924483823e122c59381c3064a052413880f900d617dc111861d006a)) (q (ReplayFast.packedGroup 6 0x1c2c067464589c228540b98cd88bcb168c2a645998b3221042ef85e50c7e231c46c4639884e2c5a31bc38f1c9118c610d908c8c3b12342478d068b930644520459995da210442a86510bfa23622c0c41b071e0fcc00d45098a1234aa1bfc4f906fe2c8c45e404d86e61c1c9ea8581009a0c2c2cc88c7164615322ccc7070c7244022c0c5410bfa230a2b3cd2b1b96329a294c285168d148654a8acf1d0a06dc56b44f594de015454144e1850e2ee226fd1b505e913261a884fd257e36f2189c31309830c6c14b86ba831b06341bb44b983222c7204dc14f065e0d6c36395450f4a33cc285832f09d20d6caa293f716661e0c3d1809b01da415404e8170834b1c1c25c4087869e084c120907b06e61b2c87c81a5010e17f42fd87b30992233225dc0d1003512e61b9867509824b8c38085fb0c8912de1098373069e215c06c80d3037a41ec4a788111142231c0e8913e830b2ee46958185194d12ce5dc827b183912c625c816e88fb0a241408b02830b4e4c6ba4183830606143cc44218842166430e44678bf25122232c36f038622ec9fd443589da1152202d401105d0f7619e86b28743066483889550c6e02ca157d06d055d0c46189843485c322f438242d78a5e3f32161c6151fe909f6109836f1229098600380d483d7255c18d82c282fb05441a687f6826f19dc46e4123822a20b2072c2e11c35033608f804f8246367201ac02d019a039409b810f006a013c006817d091614049ad832903d609846f780b50f6a198c13e84b10e56119452987cd065a234a13ec35529ea37641968a5284c3122c54f83d519a107ae6428a8f1e0a485c19680f917e22e120becc9b199a0d5455d85051bf20cb46f780b517590526258873a826f3c9c087c0cd01ca0c6401640e5819a00d4027800d01ca04dc1a481490a02122c0878d1102fa552c56094f51bf2485c26f83a101f254920becca102fa2a3a0a4cd1b1936333455d87a90662193209bc3dd2916039401a804f0d2a1f643f290550e72122c0878329062214847a38a8e81cb039406694f30059039601a804f001a04dc07281eb0242122c0a484b109c651bc3958d2483d73284271814881cb346c64d8d1909c6039209bc173009e00d4a458137001a34340a4c6950fb2415424585010622098408783311a22101209bd48b001a013c01a81370d2a1f7439987530fb641643ae87d90f8a1e4c2458501065209f4a7a88731582261455f833d26361b5c8db866301fe18bc31882d708ce51840a4858100a60ef40f580710e7e173c3f3427da9161a543ed90590eba328454789e3193e46dc13b85750b9a2fa404a909703e22e1209bcc9b1a32039624a94f5157503360668035005a013c006813301ca05cc13e8707026e0ca47b0427d809e00d4006813709160ca413e8c3b14fa31841eac72b096253d213ec27d1a22469ca698a8f157e1e8c147879324c509f654f8c8521a6334209bcc9b1576317c666811d0a0a0cac59940e5806a003402785150ace0394280848b0efa09f409b82c713c6357464f427d98761ad44e841378202278c8698a0c81cb282455d8c5f1a3214146ae40cd819a00d4006804f01ca122c13e8173021e344409b43298242047c547427d987629f4a888c62826f122c28091a7065651bc6ec410f988e2a7a072cd1b19362aec62f8337023a141459984e0819b00d4027800d2916033424586950fb61d745c394f51719033668d8c9b14122aec0728c5e8193138c25d4035806a03241ea80cd006a03240a8802d0d96013c006810f15762a7c560946f0d2a1f6c82c80f70502294c3d08a68821f00d406481970a0a0334027800d021e122c66583592982325c980410f9a3633345ae8d18806b013c55c802d019209f41a880350c8e04da01ac00d009e032413e80cd1a1a047c2458501065200d447b810f0a3d0ca6006804f019209f40668d0d023e122c280847d0ed241543a987d90a3e12cc087c329021e2cca259c0b50a5111f6a60947d0e8d00d6006804f019209f40668d0d0fb24154a608c49023e1f74399875309160984192814901f201ac11180b501ce00d45ca83291f0e0a9c0c886ab164a165c45f427d8192013c00681731a1a12cc006804f019234340b986950fb21f6c82a9059062203dc13e8a9f14a60a0448b8a6884fb1a543ed90590fb24154064804f298209f447c847c8967138ca37946d234e318a066c1730193032428a80cd02f600b43859526819b013c503804f001a139425984b70d2a1f643ed90550eba367406644b7999a302c55d44b389ca032401683710d96013c006870b068a343434a87d90fb641543ae8b8704ee367c38b80c506a613d4268883925aa18fc328885710860f7c70c447d81ee2e52064c0c91e4d0c4656094c119a509f6a60827717ed098666894c1157d033662494c1170d0326a45800d009e343434a87db20b203240668a0f130a03dc13b89ad008a26fa066c293067e1a543ed87d920aa1404016804f10122b0413b8c17008a09845d9828516810326a45800d009e343434a87db20b21d745c3947f04ee0bdc38b80cd1b3a057c631809501ee1b644a280c8819b00b40278a0f096603dc5068283135900b6066804f001a3474280848b04fa3354188802d11722844561883f234e0cb4632912b17690c46066804f001a347413e8cd506222b0c8d38c0b18ca) (q (ReplayFast.packedGroup 6 0x523203bc0770b8e243a336c3851401136626c8e208ca71094328c385198119161b2879b1775190624983851741180e301858d08f518763ed84930a35172607b89a48acf122c24983851811156634a8a1289af124c26b4529842a481a27ac493070a342a270c4e309ca276a25bc32d135d12c61438b78892303e4718447d8c9e4d7a210c38519f90d4e1c28be6849f14041aa833109c61d020b5c14f023a12440b58253049e1e52199d44321210c460e1836f0cf251e4a1c92ef25d60bb446380d101a603cc2d4888d00350a96288849d1c9a19dc2fe8065002509f687f91a2844f0a3c19987a5044e1e349604261881a09ba113c6c50f461e943cc9059044d097e876838d0de104e600580070271096602e90e300410846762947b07723aea0d3c03b0721061652c85c9150501ee004826080eb01ec03a801a8253061409485eb2706061409481a7069e02e42f5907b2a464f9c302817318d208442b38a1484230614384812883af3f6c79a81411d6d073630e825f1a7d069e0c28129017241dc0bd81a588a6088a0a2d381198904a60948185028a011409487d7030a05140d28129034e1c5438581d7039a29ba0ebc1d709c230c413f8b5883af2fbc13f8b1c839b09fc52041a7839a0a540d341cd91fe066440d92810c82194c10b854d01c646a495141b7862a085c2a441a7a706195447f881b11660a5c03988a1039a4a8a0d2c18502520a4c0a28369069e19547049382833b11f45fe827f165505160bd812922560612094c145285605140c281a5069e069c0db8c4118f22a0c8b98c7d0e160674638866302520a341a984d10fed06de0db81a7028a06941b58185042605cc0eb8d3704220a3c12c8d1f15ae13a49d693a684b31a445634211993a2a5427493f3274d075e4f48675145106de0d381a5030a05140b9870b033a39940eb8ac70422347c65a81b71a7d08463368c9d0c8a32ba0ebca2513d2262c8698a1c834f05140d2836b030a084c125834f0d92215c25b80d310d609f440881a703a2075c27a924518f9075e0c2814502e6069425b836b0426215c069886b04220a341a7827d116608fc0c782591022069c0e892451316075c55e42599452348c0ebc4e9280906960a2942b034906de274835f29e106960eb81a5036e310463e84e1150506de0eb814502e609640db8311054a34ca188c52914dd0a961528335060a1a443ad944d15790a9664e82a5152909660eb81a5028a05cc6188a291a4632e499684e9051e28a419a8adb1b3a04743ad9055096209620dbc67513d106960eb814502e623cc7328a1518d204040db84e9034a013c56b848f159d075e0eb8c68854b13a49f092d283af343c563814502e6075c50a84e9054a075c69b42a59b3a1d6c40c93e725a107de003811283af05140b99311142a31a408081b7034a2b1a0dbcd1f18262af4a288d16834b13a469986511a55051666c817b028a06dc0c280b50446084c334803904ea06c447b834f20f606946348185016a084c334818f044603e4195828f05521e349d441a5834a38541098c41152a32e4195866506ee469c0e387a3195e22849f98671062106de0c28145042619a40c788f71c2a02d411180f9036e075c489862d084219bc54141d7830a02d411182130cd200e413a81b111ee05441a786c91af20dcc3fb81d712b250cc57290ad04da1be40da81f705ba03ac2168dbb26fa1cdc7af944118f106de0a8834f18820cac1bb84210f4a18b43c6891305520a343fb4145828a3362048c4dd0dba02420a2cc69028a06dc1524145828a06dc0c280b5044603e41958e0d29a61e943c68ca7099e18b46c48707158e0a04618905717dd05160db8145054b383415244fd80fe081a0a2cac7030a06dc05a822301f23834a6987a30f4a1e9c3c9878d0ea6329c08e84cf0ab234cc34f814488430cac1578376836f06dc56342a5850213f460941b7836e336428593e505024c641958bde836f0a940c2834f036e34da152cac719b234cc15284211a1d13f64e2881f17bd10866348359103e2852152c185016a088c07c82a51a5613f40a886b30a224444677868b0bee343c21793170c061634242847b022a121c24d844d028a21ec3aa85cd0e6a108467c46b3850230c2322c4e90c891a3e068930a8ceb262c3488a248cdf31e48b98c7c8cd704cc7b0464d815e16020a4c10102920512290c293229e16c48d585851049052602781490e9d12ce232854c830b2ee4563866b030a19341b584b30e2a5312259c4b30a4219bc699464d8cd650ac2598521194e138690c876b104245cc9698c2c830b12cc3358185285619346908173066619bc65a8a2524324e8408087670eba1382337d173194d193665c8c7d02e628a4326942b1a9919360808b3707ff443c1ff82c70ece1a7c337456782023cd2294cbef17be1a4461644bbaa4e0a4c1a286552706449c9c38d5301de4db425d82708a43061469b44b3830a12cc69b93530a5113861158158830b061418c866a830b0614270864d18d213e466c8173068a151441c862d0ace262c54a8101055a1d5c290456789f220e4316854502e6159c50a466f8f1a0ab2336d0d31a55159e2b387670f1a0ab4653466b89c23362328c11f0c8b123c027418589c21914634864d19b21c2c1b68ac71a1e13a40c28ca70a220d7c08e92ed0f5919362708cd9068a) (ReplayFast.packedGroup 6 0x39b413640b38432481a02dc05b0d6a01dc0cb836304ee1d1c3b5882109ca138c01a80b307ae53cc0b9953d145d065e35a807700b602cc10f83c9052600d41eb848b067e115c4278197098e159c32d86950c72455c0d187da87930cfca5d421f806a1ad403b805b01660f5c10f82f909c61a543ed905909160cfc6d780f714be3724440899085f32a640828ae0843f53cc059412d81ee2932059c03509160cfc059827709c61394096846b254219548ed8a18825b02cc13b84e509c600d409687d70e160be41b187470ed6208413b84e52a7a27bc1ea8a2c825b05cc4f683d5145502ce01a8515025a02cc10f84690791087e059812d006a115c28a821f07931c6ca93421f852613cc19f86c92706195435793430b9a177c8939387057a042426383c91df24574007821f0002243a1e4c1c90396006c99883f30a261892059c12d006a122c22b851502661a4c2ce83c90e3602cc2718daf153604843318f7c879300d423482f90791167654b810515bd0f2624583c9020a36bc272897e879309ec52f42f99bde10649c1412d8b3a138c34a812d05260cfc3ed8809006a0c6482c82f9006a3724149833f0fb620244c342f9a3b60e02096c4e30d2a1f7c3dd87db20b21d7401a848b08ae14540968dc905f2263433891b7263615d43bb841d0b9a03e404a862d1b6e0e1452183c915650be601a8dc909c61a543ee87330fb641643ec8793091602e413f82f912fe0e8451b42f986ba198c93186a905f2185c36c412d89c61a543ed9059025a03dc52d412d89c61a543ee87330fb6416424591db025a29344bc866328aa46da096c4e3025a1a522cec319159502ce22b81331532048413d827f14ba291405c819920e225547aa844d016511be895817a879301bc2ce83c888d703e41b18501023e1baa180cf03022a3524a7a873d060232c202dc0770d6a016c2378603158a0cfc01a817308d6284c698953d0c8a2072235d4f308d615146978949009119164408d2e8c0711a401a446f80ee016c2374545870a521a237c27b176d11ae0b98a12884328bc4db877f1409016e35a854500ee05cc301805b084200341b18505092611bc39a816f221e0e1408a846b19211906306815c88df124c3b3848709c610bc27983dd0cd9108627185050a361f643ed8707067e0da414991a31012286a02dc00d02e6016c2378469084111be0b9805b0d2211a4006405b801a1be402d84218926108202dc487001a0f5c320846f00b62074217865509ca1d748e880f902ba0ce432246919a7a1a4450c46f98df2139438ac27b135d1be66d789368c8300341eb838525a652d2301c00d02e6144432080b926de1be430184e306c63c0c08a82fb0e0f53d4481804913c9180e243842f09e6247430146f9801a14441068363085e13cc48e8603090e286427286f88c0710bc288838d11ae180caad4641801a1c1c38a89af1162190402447158e0e00340c587150e6b1254395c4930e2f0e1467d471589c61414096851a8e0f0034288820d0e0e139450c4707801a1444106818b06c634e424a86f99e0653d408a82fb19551aee2fc8acc8a8b1ad403b8545031600341eb86f902e61aec38095370e070e1426a4701801a2644380838512d11c0627988ad0946448a37cc6bb001a18e4249838515691aee9a485668a8b1ad403b85450d761be40068acb070a172c26a851f0fb60cfc4408a548df305cc4c346bb8a8a00345658ac901ee0e1424a881509aa518a2a2c27b0a891a462728dae8a8b003427c854502e60e1423484d512f2550452f46399b5e2b822e4c0f7148916f6853841e8acf138c272898e88cf138c3df438192f203dc4c740c78bae0cec233404989ca0d8c2828f0325fa146c02480c70fb641643e9838089ab10945574353850209ec52742f78c2a1864a24412786be1414271851b1e064bf43ed81270eba0e040418574846f138c07b842524e90236282954a80ef2f6c03b86b5021e0f5ca798a6b02e602342b38493021e0f5c0b98c21067e135417b823711021d9c0bb882706a50bde249810f067e0bdc1a9829302ee416440485c889ab0e1460642f78926209c3b384f3115a08da046cc2109c6141428d808d0fb61f6419f836905261db48d189ca811b1414271851b0fb653d419f808d110226ea046c4e30a0a53d428d808d16be43d43ed4237870a26f20afc76d0fb502364bd89c92a2226ea03bc6b5183e14545358077011a1c6ca93849502e60bdc27294f517d5023608784690d92141424a81730caa4e0c2e685df02be0da4149912705fa03e4000890f011a08dc31c84d509ca146c3ec87db23461d74a598b6e89ab272c4de91a3084a4d320afc505092a0bdc27294f50a361a444648bf50fb60ce41b3875d02ba057c78192fd01f603fc04e42f7937645cc4e54077821e29ac24a8173067e1b2c18c870109c616f4a7a87db0d7602e49b78beb11020bdc03b89c285ef16f43ee87530fb64164271947f05ee1b5c31684d5224d1aee2de87db092a138ca7a833f0d760a4c37c47018632308237cc80903e22692378c3392a5d0f5608f849507a91b86980882680ef01dc67746bb97e607c45af46b5806a476c79346b3850e26921ebc4f907ad1a465b78b6b100e2d7a2a1c543274519d64d7952b143119c6279875d20b24c6c2ba8777236e03e404a862d0b9a1f2420d466f8342)))) (q (q (ReplayFast.packedGroup 6 0x13661a684f702d102fe13580be898f1b2436e44c18636189a05dc153017512ee77a8f8689470c349f940df81be490a237c6bb14d51086210822f1dc910867038f9c87bb1414383851a87af4ed440643c986ae29ca18cc5d71a510bde27182f684e709cc0e8840c81331414272851b1b5e0262076c425198102663ec9055270a1f6c3ae84e506721894a67809901da41540a7809d8d8e0d9c0c1809c86030d4c38842f586e20bd2085c10b19950bf6981815c85f73dac80e845b20010be614086b2827304e4a6590c501850a4626d84d884f3109450042378b9a00041f5421f86aa2a620d4cdc71769067e2d086c2832f1a5c5cc409da70a02748fe417780ba4dca0afc5050945056e0fc869282971b2c1b990f9068e02e40a5936f0fed052e1a382130172029c0d18245129e065c00d40438a2a0a8402d80430213011423741058aee41643bb861f20b21b1419e91b70eee33cc3cc85550b760a42021c03523b614540bd82a100b6010c082836b0295041619f81090086057c0ad810502ee2f1c5e989b709161dc427194f50fb61db45c8417786ce05dc27185f1136206f407c884f070a2e2431a8ba282ef2f144da84e528fd04160ad815f0212010c082817709c603dc40a87d10d2a34c20bbca2f1a9213d4272869529ea1f6c65f875d033e213a082c15b02be010c08482a100b604149a98177109e145c3ae905901f2196c07b862522ee047c510410586ce1414150805b06d6041427180f70efe0ceca3f880d05960e14649410583521394233810513d906a61b3947f0602124c1c28d04833f03e4312415b82be1414084804302b6067c5e989b709c613cc1c2842f093a0f74a5b9122833f0a8402d8043067e067c14981a926a6087a0cfc04302120e1423e80f9033e138c0de89a90c6a26aa0dec4e3067a19020cfc9b5171e2e9c272863482b7010c72c815f0542016c084819f037a14141c2847d084203e427286250eb61d7482a87db02b5067e0218e590542016c0cf81bd8aa619fc0d4854d0d9e1d1a0cfc505008604241c2847d01f2067c271877f067618340ae8a00833f067c27294a713da124c21286e0833f067c3ad82370c4a124c501419fa0aa209c655415f867e04240218567033e09e40de8a5712f229740af8694837b531c2b381bd15a6263c34a87db109e1d743784279833e0a4c021833f0542016c33f82b90352087e3278e56835319fc149833f229e1274875419f8212159c0cf94c7035206f452b8a4d020a297a0dec0f70efe20543e88695070a2ac20d4c2f915a5067e08485670086067c28181a912f229742798385085e12741ee861d14a106a6281804302120e1423e80f909aa159c28e87b90fb6263c3ae94b2833f04242b380430e022b82084c03523b6010c1eb8f268087010c01a40e58266032a021c2a100b6010c28a91db08d605ea059c4270f15010e8ed85150a9e0a8402d817b008602cc084829306d60cfc0cf81c305724bd4705866f01ca068606981bc833f0a4c1b5833f014e528c28b86f50d061a249b680af0006006c0d48e1882131454150805b23b605ec021829306d61c6c17e81c3057212ec97a40b385260dac19f80a7021233bc17d87490bf6167449240438a2a476c0bd82a100b6010c2a2836b067e153c084838d0c6e067c05940a7843203441f980a70125065e06984c08087476c150805b0a2a05ec19f836b04f204cc06581a10086087c26381a9032e071413586a8843f1a3c4f5838f0035010e1c6804283a7140439740438a2a476c0bd82a100b60cfc1b582790266068418c84c70d1e0e1425685b70086395c1c785130ff2074c8b340438266032c150805b0a2a476c0bd836b09e618b432180432936037407180e90e76087c2c0404390c62664021851b0fb21f6c82a90590b921ddc5a88dcb163d0686065854f0e364e0c32a81a10b9a0bf49c382bf057a000415a82190036034c1e4873684f314548ed817b0542016c1b5833f09e6153c21781090e921ad4059819f0a7a06a433781970c8a0c740e28e4907e6358a0cfc74904f102ce3a4836b067e067c3a580dd00e6038c06d80b31c92006c30586448d6b0a8402d851523b605ec19f836b02120e3431b42378a0a52cca7a89ed046e278231bc7490d6a522439e41098a9e1c6c9c186550b9a177c00081a105fa4e1c15f83270212086400d80d300e607146ed41a1a706173400086af0636130406880d30c6d065e0d0820103fe157406e81968a2f0a4c19f85168eab45ec9b3474f8bae44e23a5c33f06e6067c6e18207038a036c3a5829722ce231c347474b8e920dcc70c83270d020994aad46b586e61bd434086b48e9317f4343955a8e8f0a4c1b5833f104a54fc0e881cf0256386405780028e833a740f98f568e7b231caad45c98b9228c239dd26704e2074c20640558526015401482bc8e6f01cc0e280688e0f4a4c3ed46a98d52006a37cc3b720091bae26192988d6b103471646a9815e02ca0cfc079033d1a4e138826d0b061032348c8fd1d71065e74481fd032d19c601792288cc73da422f8ffa8c8b0c6c337840c8c734394a354625867213940ae46038b4a16ac2a643c988ea0f24138459da70e06a448444c7918e10c4263451386360a5c463826e898f1d34a5e88c688d70cfc9cd43c984da421c842858d0819087e1f093788347084c1a39346832f) (q (ReplayFast.packedGroup 6 0x416415494090db101360838035009a004e33b851102a21b2c21790df093a11ec1f883f300ca004c45a858d290a46e2026c04d0032049c66b801909c61a543ec87db0fba415482c8753041a03dc01a81070032293c0cb831115ce17c403783851725083627186950fb6416407b8a4f04ee2d82093c04d0032335c00c8035016e0cdc1a684e30d2a1f6c82c86d90b9a41ec1cb8aa0809b041c241804c820f049c01a820d020e0abc2a9828717750abe10682af020e285c60f84e510b50abe0938107006a0d4405b91b9041a0abc16482f5850e296a164c107041a0cac17a8761192a2ccc08a8307090e34b41648ca8860f083419593250f561f440838127006a1d841ac946506a246e407c922b0a3e01ac19242f59e0a2b22157c32b01f217ac83b88530c5a2f9412194d3031e0aba106c107041907c61c28278820f145400c817b024e0d4401a91b9060e0dfc17a832b020e03e435780bd016e0e640538ae5003607c405984d483e30d4424a80351bca147c1aa83fd0fba25040f8439980320c021bfc70900690bd617a8306864b00d420e80b721a10c1e183801915410c1e093803506a200646f991b901f212541638307020e0d4435780bd02a200643658cd70a2210bc86f83f107e6235c00d8065089a21ec6c48c8719de24947cb83d309090c1e01a8019064a1d4c3ee865324e50bd61958035024e02dc1a891b901f212541ac83991bca48ac062841d0af507c61bf81cf20fe211417a412783e2049c02480190a2a0c1c1f7841506b20d540c48a96882b00d405b833709c613ec1bb83f90f5617343e887612a961474243841d0836134c20a83850b9510562888b33022a11fc343868104bd0fbe2718035003214545538189191a53d42498385198d0c1e0f88127041a074c1f780350a8a0c1a1f7c7e50e7220bc56441f183e2049e1f78add00320fbc676832b0a2a14148d38c95024e35121f7c3ef009a0cac01a80190a2a062410f84151bc9087e1ac821e88af00d420ac3850a910f261ac83c8880720c4572891887df01341eacacb234e34ba106c01919b507c624a863325b2204c40a87330fa21aac30d851e824f062465d404d80323372024cf270033012401a817300320d0405c814b2a4601346b5812709c207c410687f312fa276499989cc841b1d9c53f8827187907c663f8c4526662a1a093c173024e189401a80192a46115a093c019009200d405c8213068209142e6952309ca0cd421c919307dd01361b6810f0bfa100a00cc035009205cc02181270e1608340268511003207c44be89d913aa0f542cc89cc83e3012401a81270e16013410685110032010c27281f118e62a0424a94f50b3230fa0f8c4e5009200d409383450e160134372801909f220e42ef804309161dc43ee873303e22a14a7a8599188500660938035041a144427f8049009a05cc00c8a13006a0124026820d09fe144400c8049006a013438581730b32261c50b83d513c907c6316870b0d4e196ca7085fd1149006600c8488824f010c0b981f10316153c2708467082a1a5409387db0dd2269a20ac04318cd049e024803503e2153c0b9804308ce0cf4270870f1642122c34a87db20b203dc36c86d71146292c2e6862d024e2bb41c68b71082a3e5c2a6446788ce153e0f8818b02e6115c27183370a9e156427181f10e1e00d40b980490fb21f6c82a905901ee1b6436b83810b9a18b44138aed135252ec33c830b1f2e1afc2af880a8a9f006421c8763102e03dc5db43ef803218720f8c04307de29fc5bc8c6d03e2010c6354467808631b21f7c03502e60fbc22b84250c4a454438b445782e6115c30e8a1888af006450c43ef82e60fbc271854f0ec214749a2860a87df119c22b804902e60db430e89b5131e28ac28294e50fb2415441389ed0d160a141f7899888cf05cc0e9861f08ce14743ed875d0872189c510461f83a605cc24580190ce9182e2a787b91365043e1098341212e4dbc4a640498092043c03b803502e6016c106851118ce29fc13b84e513a5043e0248173021e1c2c299860b0e2a2702305c049285601240878019041a13fc28884899aba34b2024c05b02e6122403b89d302e61384024818b0c16319c13b87710fb6416407b8d6b1495182e543827718e901266368c6b092a29fc4728048891305cc244861f0c16062c509460b8c3e182c0b986248c4f287c36f89888c4b285c36f89868c3f187c30584390ec6205c24487d3031635ac5db461f8c16043c21c875d0fb6454427187610e56146a305c4890c16187630e818b1a5d187656585051aba34e2244c61d09c61a540b980190c3a138c244870f09161f6c82c80f70c3e25ec4d294f5021a26ea30fc7db20b2006413b8d6b0701122630e81730911187600c860b82e628622a7c83525b1122627180190912153a2f8c48b0d4517262c482f08b431d74442459d80ae04c22c0c0dd000915de18594cc86af0d5caa54553817217ac1a7907a8a9f263413b89c68a93109467e453d94e6545c5344529a86a17ec2a443998a0a0d64a3242f78662138c28282f7073242aa043c6cb06e6068c87c8087124617342f3831300024192289c3730a25056e2b0815a8a4313cc326451786de4ba2284c33f0a41130673584c081a7034c39b44658a7a11920d1c0b1034513d6282850889b701dc5ef405b8542016a056c0ad0a51) (ReplayFast.packedGroup 6 0x54541438b90811b0124009808c805b00d400c8553005a124c055884d017a00640098969161212f205ec013070a52d2055c013070a3322016c049002600b4046c493070a2812026c0ab0a06013408380c90092023407e80bd034a035c07ec505029e006412584e5066a0f7428d810301fa1f643ed809d0b4102f604680c9017a50ac024812722e6285a093c04913c9035e0248186811b0234272833502020f72064c0ab0a060134064409da0aa0272064c0ab032e03240938503006a012400c898f0ace0cdc06b851b0b9a1f6c82c838103a702e484b41278032065c055850300924ed43ec81a50a3503260cb80ab0092032409381a589c628620cbc107006a00642a980ab00324d4c0248999031b0a144d741078092261a064c04913e902f60248f268157023419a84e5002604041ee8acc811b004c0248a1a809b13949a2851a8093004c016804300920134249838518a5016e1c28b74809b016c0268049008612c202dc05b017a004c01680b70032029c02484fb008620c449d84031a02074c57288b5250a17340e2808d04e2138c2fb8a872442311202dc0bd0092010c0098c8309c602ac05e804d002600b427d8019080624f402d40bd8092010c53f80bd0032010c024804d01920cb482b8c3d0a06004c01680a7016e088c45a8ae501f20d4435781730a2a065c0e787212216177c45d886711d21fb2064c013005a154c5bc40bd8032004c0168553009a01240218287170102ae0b9804300922dcc026801315d22a22046c04d0092010c3f487db20b2032454394f51889016e02680490086004c544808d19050136021817318960126055804d002600b402d80490a064fc43d587d1070a1c0c28e851f09c6124c55a40498156012202dc0ab009a0dd4009802d00b60e1438180bd27e21eac3e8851f09262aba05ec0130c5102ae026832b264a1e8c009802d003202f40558385020e127460a918b0cc9041e009802d070a01341958505017a006464a81071952324424a842529b902ae026832b0a0a32548d38ca5002600b4026832b264a1e8c40c8505017a4abc32d93190bee0d6400c9465018a02ac599811506de238c45a84a32371041e1ac818c817b0134195850506b251940628b33022a32548d38013005a006405e8107195a12741c2836f0cfe46ec8c584de817b004c01680b70a0a01341958359264a1eac3e883750a2a1c841c294b52a96147c0d28548809b05cc009802d009a124c328404d809a02f419b8503002600b400c80d70b9a02dc1c280ed03a61ee45cb41d3869a41ea05ec0bd19ba004c01680b7044603e41c28aa103a6124c66041d3809a140c1638c86833f124c1c28cc2817b067c009802d0032074c66e80b7014e0d4405e86af0446191c88588b50bbe22ec7cb854d19ae127449283a52375074e009802d0a2a1c840cb8cdc834b06946c4419f809a53bc0e9819f1515074e245804d002600b427d80430032029c05b8403033e2aa4264822301f222d42dc8a39070a2a74212806f21f6147a0cfc013005a194caa141979b120d4422991b8825b12a40cf412786563a0a03bc38513e1016e00985150491006600980350032016c03b8a750a06049c4bd84e508721d743ed851b070a25d2093c0190026016c53a850300ee05cc532832b2632004c237405b8032016c53f812d024e0d9400c801308de094440e882b130d04b60b9805b003204b41408a78825b049c2818019002604b40b98aa0825b0cac2379318824f0064024c0131599006601a801900ee049c2718337009204041ee8493070a301a093c01900ee14140248c0b1aba2fe460f942b1841012602480191381012600c804900ee141401a8013070a049c19585d10f564c643e8801309ae558a093c17317f104168d38bf8809300640098c22803314140a7805b006a0d8c09384e3009204b419e8019070a314c24983dd1f7a146ca7a915725fa03ec3ec87db04ba041200cc049025a049c28284e318160cf43628363029e00d421c81010eb6465c1ee90551032047424991fd25a20e14648825d00323302096c1270092138c01a812d03e254da096c4e3006a05cc1c282f701da54da024c12709c6016c01a801300920cf4096810107ba124c1c28cfe8093004c0248a1a825b004c6374127824e04b4282805b032e36845bf8c6c832f302c2728363032e312ca1585f90bb631aa0cbc4390a7e1d6a096c127002634f4282805b0026302c66f942b002631bc6ae8d3a824f065c09681271432016c00986052a7a284c4e985f91042208c3e887390ba227d4a158a17092a53947018278832f04b40098a1a825b01241408173006a0e142fc80ed19824b4424994d8824f047c123404982e6016c009804918de00d400985d10f561f441c284d719fd041e0098d30809b05cc024c01319bd00661b4827c8027010c0098049003229fc60589d28093004c0248035017e12c400cc0190026312a024c04900260a0403b40498026006402d8c4a802701240268197006a041c00981d3024e0e1467b84930c92552a093c107006a065c00981d3009a138c8d381270916093c34a83570fb641640968711062212f205fc37309f602dc1a688311a0224ec109907b15ca4a1413680bf2551065e01a804d020e120c00983d482c7058c193412789c61404195803509161a5471880c12a961f6c07c82ff0f1a))) (q (ReplayFast.packedGroup 6 0xdbc3478ef903a21aec0658b308d770a4c1b786b9857641a415f856b2662190c70c46b581c6027226fc36f09bd1ace7c48f45027e3a9a357cfc31ea204fc75641eb868e090c0f5823e8d5717542a846a98e620fca353c44702ea27ea336c33d0cda05c204dc281013517e64c294c114110e0e2fc92d31c5249c41c1881c82e3142c36381708d473ddc768813b1e811a5e7a98eaf027e3f2a31ec347052e18f415e46958b8a106a349c687076a3b22343c2110d060efc1d98ebe8d070f0c1e086f88d0322f41764211842251ec1e283bb1ff919d64768fc685c30dc4170466f88b2116c7ba466d8a16513a333c329023a2aea32fc56911e9194e68a85f9181d0c8619087848ca30854052809307ea25c209bc4ed0a1e04dc33b87cb00ca2cbc1ca464f81f21a72326c65f06b6470a0a4c149095e013a324c64f20b50cb61968289050a0e92322c12904f1190622b828109f518de2eb869c8c4b18942808281074918d6021862785020922312c27b050e08ea30fc099050e010a30ec1fb0d25182e13f827b06ad108e30c902882e305342ea81708607182c3068479178a2974306847905022db493b8b8f0606108a306c12907b9182e30589af0c1a05d41ea460d8c1626bc14082890c1a05d4280830306ad18360ba84ab24ee0fba305c60b0c3a183452a461d94ae0a045b3830305122bba305c33110f2182c526860d823e530471487670c1e5432305c33115c61fd22fec3990322100a2f8c3570bb2175c15188930649179629c931c8bbf3d64799813b1d690c6674e8f5502823c7a0d4c1a90bb20c622edc9ad0bae283a18fce2314a6175c56042bb863e00a415d45d1a4aa1b4a2e5c12902e6074c10284890b9a13ac02286ef090516e62448483040a454423345a98d863e5c2d485e4865b0cb414383568b4304a43914599868e0c9c724888f016215620c1c5d50d3905c619e86a10d3a44e4406802520aa060c0b78df502e115ee477915b0c2a186c81d4567840a122435084868ab30c2c94d40bf829602fa2a7c371118e4b0a0e6c4db0476469c27e400d801a07320a2c00d0289152600693e6833b00340ce4129801a04a22a2c00d1cc914fe006945a8a3f0034a18451d801a507228dc00d175d14660068e148a2b00347064505801a4292281c00d116d14060068b6889fb003453744fb801a30ba27cc00d1a9513960068a2689c7003468744e1801a2fba26bc00d13d113560068c408993003464544bd801a32d225cc00d196d12c60068cb8895700345e044a9801a2b3a251c00d143912560068ce0892700346a0448b801a350a244c00d1315121e0068abc890b003454a4483801a2a0a23fc00d1549119e0068ad688af0034674444d801a333a223c00d19cd10e600688f0884b00345be4415801a31c2203c00d1899100e0068c7887fb003463d43f3801a31f21f7c00d17150f760068bca87ab003452c43a5801a2e6a1ccc00d17910e5e0068896870300345a7437f801a2c321b2c00d16050d5e0068af086ab00345204351801a2c72196c00d16550c960068b56860f00344fc42fd801a28a217bc00d14150b2600689d6858f003451242af801a2d62154c00d13390a8e0068b3c84fb00345aa4279801a34d213bc00d142909760068ca684b700345a34251801a2712127c00d184909260068c1c847700345fe4229801a30b2111c00d18d108360068d32840b003456c41f1801a33aa0dec00d15b506960068d22833f00346a74197801a35320c3c00d186106160068bcc82bf003467c412386ce142c155881d0ece22440b7865b024501f60c281c302be066c03e81fe82bf0dbc0e1815f26e2049c18582ed22be06145848d6d030e356446880d1124a07020c3c1c309f906160af8185030e35641c8418782be4dc40938d6d0386061c11d8228830f057c86b8242830b4dc40af819b0486070c8f6855b12dd057e06c8d6c824f084ca06907a820f002400381a301a9040e34391d881fb024c03a40f78ab647b2076c4f10e2614c206bc6cd0d9e1532064cf4b03ce3a7205ec4ab08561ae201ac4f1006902ae2b08e68814324e42db409d8cce08b41178ee0810b13ac19886c510024fdc40784470f461e942e785d50eba4c6c08182a30f320214050874305021c9a04cc00d177102360068ac680ef160c28b405b80b6364c7f3405b8c5a1f8c6c98fe8809b00340c24049801a136c6168c1317de30bc27384068087003466c40358e26146200cc00d003100b62eb85d51729006625c8b8a802734dc006c0430026003453f4013802601240168019009a4ecc0168503067a13940a68035001a006412581bd0c1a03fc07d8575013a1f64406851b01ee124c02d404d801a31b4024800d009a1254a158c6a809b004c026802d001a02645bc404d806a003400c855318d9004e009800d18dd01260068a7f005a00346058c4a805b003402489d2801b003403b84e5006a01340098493087204043ae87db070a057c28e84d5037a004c67f400d80ee003427284390eba1f6c016850308ae1472016c0131a790036006942b006a1cd4026400d805a00341ad825b00ef013401a8049092619b2006c035005a140c0268049001a139419a8907091601dc102838501f203b417e4077833e00d2006c48b13ee00342498076805b013400c8013006a154c016808d0872124c3ae80ab0f4a) (q (ReplayFast.packedGroup 6 0x43e44918087029642b42fd85ed04ed0b7e435859885b304f459942c786620cec1d242b98572101c19782c885730cac19a83068033006426a42ad89ae0b1c33082fc85534254156421187e645cc20141f5833e12e48b984f8829f0d7c0a7879904164eb20e9c373118e09820d5c4f30899068610886870d061a4c75e410f9fe2183c21140db823e048454840cd8cce0ca464d400582f2001202ac26d0c6209c2026c0d71c3100be1a09130800b05cc0d08005005e015402682fd07e6040434e85cd0baa074c0d2404d809a2074066865b11220232026c0050682084c1b5811110d6204401780cd00aa416402682c9066e4fbc17b81d30b9a17a436a867d0c660b1a026c3410fe600ba002c1a1021e00bc066865b000a0aa41ab82af067a13ac2eb86d91abe0d52002c055019a043c06d80270cfe06840178d8f18ae0374074800510ba01341428619135e0ccc0c240db821e01540fa802f00aa036c11141a1821e00bc09480cd0cb6015433c81a102e620cc0d5829a83eb04a40c6829a83570a144d78425073241d4319859b0d49068606686f70dea1a2c33c86cb021e00bc02a836b02e60dec0d581f50426422c95481a105bd07d66c0817302520a6c62b80e90b0221742fe859b03c718547f241ab8252152c95d85610ab64efc14d81ab1fda53fc07481cf8c2a3f3a0d5c1490356078c21241ab8c6645441a189ae8293175c1cc410f8356052408741ab838601541b5837d10660c3439480dd05b1043e0e18129019a0154087871b0d6236041004149838603341b59479209e1a240a480cf1c161bd406e826f040e07fc2b0840c8293070ca3c830d0e52153c43780dd0b560282017c129005e0c940e1817309ca01541fe80cd0cb608149a9819f209e1a2c27c8493091e047c0a4402f825205cc272805507fa033408082b9005e07d4087c0cd06d60d041098e13211603642c59097129e043c8f6402f8052073c998802f07ba0d0410982de805f077c11092c52482491c8b681ab005e08bc76c42b98252077c1a282b9019a073c1a08213047e21ac20882de868b04a41a283dd06820f5e1098698868b04a40ef828506490aee278812883a3454411140db8202454431b8398819b01540bc822302f204a406680db03a20aea199c3d7236d0aee97582b927561d6c3b1881720ea1f4c1ea8399276a237c0c242b9864a07d614283dc83a305e409491530682036483d85cd02021a7413c40db82f204a4066851703a24bac1b7817300aa1394154848901b60bf4365952d19de1c1446f837b0946134414282c7023e26bc2cd86330426222c4088f571c6e3d7206dc36f02e605e424482a9025213949da880d27de0bdc0c680b9021d033602a836f02e6036c0bc837d068a0c2c17782b902220bb40e180cd03e90a9e1ee89af07aa10940c290c706ce221a0fac11510660c941ab82a906fe0d549d581010eb61d8c82a8817270a0abc888915d0bae41d413e83331e6503361b780db106601541be830b05de0bb41a2817902e6360408a8dff03ea444423a8223273e0f744d783d5095613ac08080cd1e6e116479641f58bee07bc9cf81f483df0f54714818483c7175c1fe40db857204441bd80da825b04b4a7c8b40825b175c2ea8aea82230dbc94540db82f204a415c817300aa036c0058111025a17cc0f181c305760a9c28d802f9fc607bc0f98f8d005e3ad2153c2bb0be6088c91992410a363e347f78191054e0f7434e89ae83c705e4094805506de05cc15c826d01ba078c16ccd8103fd078e2f982bb1d66490428d81e285770c941ab82a91b320a8a15cc265231904b606d800b015e044402a812d1b021ca40b98055006205e409480eb084e0a6c62b85b70e1e497214dc32506ae0aa4a23837e825b036c005811102f204a407091590a4104460bc81290bee0dbc0b98055042621ac459881120f608fc4a78af70b9a556446891ed018a172c93882770d52067a06dc36f02e6015406d831b05360a64089801b1246029c136883b0e52044409688b312c504b60bc81290356088c2f982b901c6020435a809307ea04b215cc5f30a36177a096c3dd135e45440968398822305e40948e3723220b64120811101c6020404984cd02f204a48c8811101c603a428d8fe31b7616040f7861b1dea0d5a088cc570bbe0c941ab85dd0545036e06d8179025217dc1b7817300aa0bb417781c304d6099408a85f5064e2044365802910b207d46c8862d1c6e04440718c570552040436641f5890638a41f941118c5a0b646b883dd135e4e64212405586de0cfc14981732a4e05e409482bb01f207d441282b9039e044413280550c5a489491986cd18ae038c001857f1022195c89b411183ea20940e881112a7d07d60fa82e90d7e07d415d81790252549c19f86f504ca0154356871a80ab073c14982bd239a01520fac2bb02f204a4a938293067e0dbc97a80ef0b261bd434681f524720af413685c70e3615b445d468d8dea04a433f871a8b270a4c15d81110b161a349b6915c85770cfc022836f0d720aec2c5859304e203742c286ce85770cfc14986b9057e18842b582bb06de386420686bb03424f12367c2930d1a164c97a82070ea91ae619f906905762094a9f81cf03a24cc4487826502230a4c9b6833f06de1ae4149936d06de1a3c8ae811112491b3619290e905511afe149936d067e) (ReplayFast.packedGroup 6 0x2c3a03ac0ab00e901ee1f382fe80eb04a4723807b036201d42f5855329f6181423481bf03c501d6094807b069e06b403a81b10252149c03d80e326de0aec1a786c915fa10bc1908031048a08fc04086db276e0f4482d927d072a0ad417390b280eb04a4723807501f2024403d812902f201ac1f68175142e336c56482d702862002048c12900f6024432a81b11c8e0fb43bd805b0382078a03ac1290362149c03d80dd01c601d2048c07b01c606c40948527012203740ba93a500eb00c403a4091a6de0aec1a786c9002a10cc04841b1825201ec1a78533036206b603c807f035906c609482bb069e42842f38e4700f6038c01887d7036208fc109860505863f5203ac129069e06b412084d308662c4c03a424185760d3c364845506421b6c12241d78632073e424813d027e3a5a0cdc953080a04f40a08ea0820f3adc7ad813b1e690306237811f2ac902c600a801101a901ee03d80ab8892109a03dc3ed02520aec1a786c91c8e01ec07580a5017202c40d681070a4e066c47a9383088218fc229832104824e441288541071202ac0e780c104da09c418b93168183181406041cf8576000498b81cf03ad0e260af820724464c5c2bd425187ee180c26e815f2446081a0cdc42300f604a4083852701d60d3c05880b9035a0e2404a82bb1c8e1b242e685e105e6000426e9165085e10cc21888b30a9a0e8c0cd815e820f108c03d80eb069e04a405880b9035a0e2404a82bb1c8e0fb485086e30f3e17342f0823d0c7e114c4528591020e066c0af847507a63acc5a482511fa5066e2c4858304e2075c6df86532aca11bca6087670f7a185420041078c060822060c60f03ad01ee03d810700f64e0c2e68001025211a432a87d71c8e0d3c29380c1057e241482d82950266248c34b860503350306364844322ca023c263407b818203641a78129245a01ec7238175047e084c10a860501aa008400886970226066e30a81d680f702c403d40c1869e0304058819a8183036415d83ed073e17ac2a9838523d6005c4b9802101810e7e094834f035a0e24247863f126216940af8207073e11d2247c34f025206b415d8e470dce1b8c2f08527091e115482d8433086248e449186030f221814128419b833601ee86d807a891f1734000812902ea00ec0898443002a131a213c2bb069e1b8c2968128884705e409444059e7a3c8409f8e9a87db4a7c09443339ed218547b942d7823e3464671809b1a8d078e19981e305ad0cce30d86131fa10bfe0fe85b684a3185430d8fe4835b452c32f8390832311d48eb826c831b0fb44d7416d86fe267c1a84019a9b60834111818b03be05cc128800516421514099816d03b6004400381131ad6077c0d682ff09ea063400c8191133e26ba0c6cf1d020206320b6c18b04a200142a281731ad605b417fc28507a905b60ef84f504ee13ac9d5899f110e1d6c17f9055280a05b425f801884a3062c0ef8173066609fc27e84e104a213d44cf43ed86c6221a199d16f209e15bca61430d87e604041af811d166e465a0d0c1a11dc608b477841a1845608bc7cc406f80de005a0afc3ed0342005a0a6c3eb2295046e3b2816e822f0de41bd832681831abc34b83b3076e3ac200bc0c1002e3302060c17902bd021621791d2802f0a04603801704420cca00bc11b02be005c5d48ab702ea084c1ac8a01010a342c2a98cf50182316c32c809520e20a2459c40c182be05d41ac811b010a342c2a98cf5103e2802042c15f02ea28041ac811b010a1fbc62d408582be05d41868a00802f057c0ba837302be021400b8ba0810b02143d28aaf10022802042ca0119fa05341b986cb0666021c10980c1022e0d6404241178d960dcc199808704260304197815f0556045a1b0c14d0109030682c95170f1a1d7455680c114f5046e08d828706c22abc202809b173d1016557811b065e101482b8c90880b1014557811b065e10461ad90c323f1101608d8aaf05020d8404d8c0486c30a1c08d832f17422abc82b82811922301c2a990c312c233f208dc36102bd045e7828c54804b0cc41ad83770f462064968850b20aa375459987a520b21d7498d91b70eee15d42aa862f004a051c08d8117010619742dd85368807130ca8143f5823e047458d436182ea28021a2c5070c990cce1438ba081830cc49d5898302a238c41a680c101f20c9c11f828d284d0ca630d903c860b42e41c842f787120bda169c3732569089e2b488a721e20fc41c841cd9faa186c7f540498da20a8434d82d3060a07341278189060a08ec28a84e122a20944319869b066e1b44150920f147601243d284b50f1a089c26784910a010b4e169817309fa061c28583370476152498c430582e60b4e8a88250841719841b086c7051e20643c983050f321bb416984fd04164b7a17bc6f52912231a16fc33f20d1052e0cc863c818f13ac0638382810f0d1c36581a306e6052c109808721f2248c856826d0ca217ec16f85ed038a0bdc0bc832906650d0e27684dc866727d4144899886530bdc0bc808702960ca46898ab9061a332a194c2f702f2068c365837321f2248c109826d010e052c1a3865105be07141948cdd05122d2a194c1a30d960dcc87c8923010e052c1a390ad0d56049a186c34708090bde0d186cb06e643e4491808702960d1c8568127012a0bdc271885f04f10bde0d186cb06e6))))) (q (q (q (ReplayFast.packedGroup 6 0xc4677b902f07f6405a184cec30c023b2a09cc32f02710c1e33f90e6860b549c0bd41a3816a0d2c0d143019df620020d1c1a303390bfe38780650cd50bf6046811d04b90bee102811d09710bce2a883a0854336c42bc80450332077c11082a10252081425c84fb023a0bcc6b58247033d0bce2d78f451d3a008c8658070841b48042b841d1841a09e40e8827685cb151c91d91308593057c29782c905ca0864112903485cf186419442e59d82400c807852b0382402a171c30923650b66147833702c10b5e17d866308ba11647b142c99d9e3b441088ec08587416ca5084348093012411442b980ea257a15ac50d21bd0ab60748f8684af1514129c2ad04ae094c7a642ad9dfa095477f41af91b606bc7e1845f1fbd06be22d867483470a4c1a3936f0426068c85e836f035e08fa152c2a51b6a0aa613e82af22e60d42152cdb506a909ae1aa92d3055d0226044927e84d30cf419d89ae84cf09ec281818507060f52132c48b037a51640c342638abe4452128c031060909362769210834312ec21081dd034109061a38244847b248c4734239885e47443bd4071876201c200bc497002d01b60368016846b0f0400b4233891a005a112c3bd002d08661dd801684230ee400b420b876e005a0fbc3b5002d07761d9801683830f1400b41b38786005a0d8c3bf002d022e19a878e807b022c01e41ad868e19ea0c8d0cd032106ae1918320832f0dc4340418980ca06220c5c0750bd905ae18e84c082cf151c23241038a22040a0b2c2bb2961058e23c812882c30d740b54151811e24a20a1c0d71c0904e628584eb05b21e0a07ac55f034d004600881f681e309ec1438bfa80cb03c403240d18906050c102406581ea14440c5867702723934322806501a2101c1838101093a192c8c4842f0d3a15cc2ea81aa81a304e4068831102a20a241aa415181ea1914032822306b209dc143836081a3062c07a80650572191409c83730086088c28c8377028603443f784d681a30a3c06841438fde1222068c7a30d8a053a032c13901a239342fd85110cee12748c4806521820a92068c13901a212740a88e4d0bf60dcc28886770d96192c8c4842f054a13dc41d821902c61152068c1391c9a17ec06882a482730924140818b008503d69a480f4826f4154863910f07dd03d60c580f502f504ae8c4842f12c903d633b870d0942220a079c35306022992078c4a1026d013e080835f023a013c25783fe809f0aa4027869f0f5903968c690e705da0c2c4b540c38e2604a205dc5611ca102ae1ea800504f613f2054c51f01520cf427580ab08ce12140de84830f5e082c40640ab8156065c8a883f28157142c05584bd22a21352055c99f042102a626b848905920ab412682fc811719bc7b7845f206502262c28d02808f084c1a0836b064d00f67b3900508ba4032017c03d0052019c2ca9223231607a41e5802f008e429c0758089046621dc05a82391166222c14c82ef293205ec41683ae811302a40448029007a488c8c583cb005e16540f480eb008e429c6c0808b02e6243c10e80c28117011c6c0803d005e00a48c583cb244616540f480eb214e019c23a842f0176006c051808b01560d0c0bd40bb8256032a054c029007a488c8c583cb005e16540f480eb008e429c0338837016e02e405784191b0215ec783890f015210dc1d740a98156102a044c03d2446462c1e5802f0ada16540f480eb008e429c1e6854d01123604a448edb03ba0b9407881d6811310c4014823310ee08e4112888b08a6075a023c02f007a488c8c583cb079a011c2ca81e900ce070c05480f50112099413480f2811315b401e802923160f2c01780a901ea011c0e1859503d2019c0758413047a0c4c0a1808901ca028a044c3cb244616540f480eb03860f3403381390186032c04480bb24ce02aa0a1c3cb01d6488c03382f30286030c044868f24ce0c24055916521e20afa055c0ab02f5050e0518167019611dc49940f58b2a07a420c80ea81e703ac078803d01e6075a078c03d0ada00a415a81610366044c11c89588153462c01783cb0b2a07a407580f5005215b401e88372446462c078826904ca0f342ca81e900ce075c15a81b304722564054811281eb00a401e88372446462c02381c301e2366c07a8143081611cc4554143a31600bc1e5859503d203aa07ac03d106e488c8c58047005e070c078826904ca0f2c2ca81e900ce03ce01480eb216a04bc193801504720592078c3cb0af502ee00d812f011645940eb405b88e611dc1f5402f817600f4911918b079615b441b802f04d6099c13182b50366248c07882350af500be0338029007a488c01780bb0886114c8c583cd106e03542ca8067075e023c26e847101561b0c02d820c8177462c1e6859503d2075c014803d23160e1401783cb106e03cc05d80b081e7488c033801b2472023c21791988177488c2ca8067124609ac1d780f508ee02ec26e85c10af500be014803d2446462c1e6859503d213b427b8451005e248c133826303ae03cc0bd832706820cfc6c0402f8b2a07a48c583cd08a213b422784f70986075c853803d244616542b682dd028607740bd862b224e153401781b28287099c17190a681571654033889480f301e4039801a80eb04a403a82bb069e35bc09480750a4a11040948075085610a415d834f0d920c846aa40919166) (ReplayFast.packedGroup 6 0x175c2d081811da60a1c32285d708fe101c22381f1079a1d441b3850b027e046a0c2c645058e06141d2866507a9060697a8ff3022a183c2eb81ee81cb02240bd808b016a3564072836f01fe0ecc845835722490396044817b0116068c044812907860122045c08901ca1684050808901ca05ec2d0808b076a18941a680b51ab206dc33482450302178c6bf86fc830304a41f691ed0332095402440e581120ed4032808b0a8a04cc0ce85ad01ca05167b086bd1ea903960a282330502093a045c089076a022c13b80ff01ca02dc2ad83fe816f0ed403281330a8a04a47ac851b016e05b67b08edd0d7a0cb41178f550b5a08cc25540ff82520ecc05f913f04ea47b2072c5a1076a03942af840481cb1684050c5450cd5022e1c3808982520224050808b000a0bf407280ff033e01943878133298a3d3c752818103ce0c9207fc0890142022c002817304ee0bf407280ff02da12c40c386bd0d6e0dec0c783f3008a06142eb869d01f21c6415f81d71b0609b20c7c33d0d8a0a3c1db93aa830f5314186416d800a1a6c032870f003204cca6284f5030205b207fc69b025208140de80650e1e006409994c503020d52072c17304ee0234063c129248a4e143b3905904f21f4c04c408b82e609dc04480ff209e061c35882f1022a02c4063882503da028417681010d3a173404580e52481022e0ff818f051a022c13b41ed89060fcc12384da816304a4058820481170404275808a830f413c0a040ff8112028409480ff00ca1c3c2a281331bc653147a78ea503ce06041bf836506aa0d4416c832483031c3c6b583c50d2103fe0b982770192060413380fe818f07fc0f680c68303032413b82fd030e06040c781ff03da0eea0c3c0c91bd21d9c04693850025060613b84eb05fa0e240c0850b048e0f4c26d418189624ae41f940c786aa0e5c0638364828318142a48ff4814305cc13b836b06da0da41bc80c9014203ec07fc4fd030e138428092190eca1f4a07dc26704ed031e06382ae819304a410282fb0163067c12384fa814336d413b80a1031e07fc8cd80b106c9028613b84eb1b6a02841aa92a3071102866da827701420d940c384e125464e8426d40b1903a09aa050c5490c0a0794058933b05fa3dea044c17301120dac1b6836906f202ac15280a1254602a2055c12903ea0812050c27704ce0ec2044c0a102e60324044844125ea04540ff8199015603ec6b3800504ee13d407f80f90c8a465c34e83630bae140207fc0a102e6110441283050abe21b4149833f057e18b41c280a1088205cc064808903fe03ec0cc82770b2e04a428d85f30c8a1a74275814101fd05260b981d081f704a438d952703a102860b980c9011207fc09480a10e360df41a0833f25ce0f148be869081430bf40508440809f04a402784f88143191419f8173019202240ff81990abe09dc07f80a107aa09ec2eb84fd000203ec34e40ff867e157c1cc814904f6000434e822901f703e428983ff0802111402640a1867e05cc064808903fe06642af80a10bae174c2e783ef218e0d7c13b833d0d8a147c88791970ece1da407f80fb20b220243cb8777051a144c317872d05a2060428040a182e6032404481ff033204a413e85f30bca0e14050427d82e609dc8db880d0f261a7407c9139012a13ac19f85970bbe04cc28883b904fa18b40a0ceb50282174213ec5df057e0a346c180eb04ba0fa41af82b105a9022613b8129064a0d5413e915106fe0cfc28482a905fa02242bc855d0ab64dfc2f8864e811309f41a8912501124dac1c081332251032609481df1b6a07b41bc871b0ac24aec0448511089e151409980c8889f1424178917b277511060b9842782520742211c4050a89013e25c804f07f9104e094860d04f613ea202c3730a51100600285a50e9212b42a2800d02663dc21ffc1290bca083c0e943579f2a4dc20ddc1290bca04a40dd9365041e170c0e98889076909567fa82551f650a8e09483250baa175c15194fb06ad0fde1f7827b09c10fb6094895f1e010f4e443899f06c613821ddc35506a20abc1dd837e87a319cc9fd42658a8a09949c284850de612a20d8cf531eae06c47aa42f3a0e6173417943cd8c66495488b43cb89ee42b45728830876b010c322833107690f1e003812484bf3b4c813820b202100e6071825e806725640898039006615621e2c1ff040e00e497343c38502010a1e0c2310b9216ba1dfcfd703ee3f0a118c55f2111070611883bf1cbe07046b043bf846a06c46b44231846235921dec3670cd90eee285899e8773157c1e343b7829e1d6a0b0c28f02c10ed6009804304ba415c04643b3a47e05ea1d8c4e10452061c8b984fc87470d9427084db030e4d0427e439f842e22ec8c6439d885e16f21c4c4852572120a12bc257049105c61b38170809313ec02484da866f0cac19b845686ef13bc8f5435d8b06486a1a9c14909f10d3e171939a80a7014c1ce43438bae0262181c303178d0c6629c8319001e0eaa19dc47b0d62057a118ce5b036639c20bfd3830caa493204bc17f046226bc04b80fb0e490cd627384eb13e50ca6766901b0366082c818919f20110c8e1918eca864f3d947b4820b1d450c8e105900686431c4c9e8431da0563b5481f820b29be404a108d019204208447ff43198a760e341fb4317935e17642ed402d805a3372189c32f096d)) (q (ReplayFast.packedGroup 6 0x5cc13b81fb057a53dc03185ad0d7a0eb435780b19d3a08640a2406380661514006816b1eba018c0518f550d3e3d7a051c12909f20d4c34e4063801a16243ea40338066018c00c817304ee00340fc82df01f20a4c19f82bd0c5a43a432240638066006400681c300c60c141a5862480c700cc149800d003207e42d086b7209a05ea019c019001a070c0198625003200340e481f90252018c1a680b50cd2243410a88b52371018e0bd8033825205cc0e8801902e60da400681c30b12157c06b81fb0252018c35e86b10e1e028c05884fb04f604540e783dd0aee0bbc18d8032814700640b982770146120c08080630d621adc35e800d03f21a741bd85d70baa16a41ea84871b1a06e2051c01902e6018c387800d0386092413b8019001a07e407d919b103a0226969801280c7018c08a801902e6043413b800d038607e420980892792046c27f80a307aa14040c684248147175c0c38fa28113104c13b800d003207e409486050a920a9c0c38fa480c7033c0138576803300342c480890146006400294fd03b23fdc0b9806300221a442c48ff729fa0322031d5270d6254fa00cc0a3011200342c48e8924b6383c84f81db06d6001c03180c71f3e05cc0728019298a1af4358870f090215143598f590c1e08b40f740e58252156c1f085ee803300342c481db018e018c74480a30d36022409480110536032414282fd07ba006415340c98d7a075a063c00d0b12076c0038e0f24b602240948341008a454c4b193bf017203da051c00d0b12157c2d84089801a16240ce80890b6205ec13a832c8113067400685890252009c051832d02f60d3405a8089017e049c08c86fe811302240ce832d02f624ec47081bf069a084c7208e3f001a0ed444586908147009c0ce800d02521af438f806508ea0cb405181af026a05f40bd40a3892a0a241c04089814602240ce40a3801a16242d8857906590226196804b010e0ed203bc0650b421012006c00d0146031c03b817b076a03fc0ce407782e609dc051808901ba384c1a080c700ee038c00680c9048608fc18a837d0e1e1af435b8563035a056c1d182fd04a503260b982770146022406e8e130682031c03b806b037e039418d8315298a1c3c35b80c9057e03e417e925881cb022405180dd1c260d04071824501ca0df41b6856303ca0922072c0a30112038c77381bf005205cc13b80dd1c26031c03b936f0e1e1af4358811701920a546f492c9103a1d9c2a4848104c9031e03b808901c6028c0638341019e0da4358918d21ce06fc11f40c78146022406e800d02f624640ce407781120524006c089001a01dc0a080650266028c6b585a301ba038c0bd80ff069a2c4412b4077801a02240fe855f014601ac03b83b5068205cc13b80e307ae032417e83a102cd01de1cf866902f60d046be400d811207f403f855f014604a42d782310b06003438d81a300ee46343348305009203740f2400d8abe022403f85af0b0615041188185095a0034063816d0302065a063c545026603a419940a3811204a405180c701ca157c03f85af046215042c185e5034606142a28133095a00347b8860f1ee5068e094871b076a03741a781e50761061637e955b0b41031e04480a3018e05b41968129000a3be4305804882db157c03f83c0818f02240518129018e1c6c2d0837101ca157c03f91150462556c0c2414987ce16da063c0a3018e052419680778112157c03f85af046201da0a4c625018f04a4a9381488147028c063816d019e0da4185802705d905b6063816d06de18920b6c08901ca031c2af83d10c4a037430e41418cf20dc4032818505e1031e0518141018e0ed20a0c0a3011203741a78141018f019405040a3818e05cc07285a30abe04a438f862503a60dcc05186b12771028e04480e50d62031c0d181290e3e0194099854500e6168c2af81b7014606ec107816d1eb106ee6f7829e836f0c6c185928d03a618920d1c12905e205cc38f837100ca0616176818185321672063c6b101ca168c044855f018e46340bd836905da0f4414c854d00f203740718d08818f022435e86b104ee361435b815b030204a417e8185018e08140c383d4818f0bf413b812903461834209828719ba14141b580c7033d068e0448d850d621af435b815b04ee060417e8185030e068c34e80f902020b0421241a385fa183c0f7870f02f5061e2eb822b227106168fb8f42830309dc24283ef07ee0a1c26482fd0e1e0dac06384b082cf4ec40f6415b80ae04cc859823881cb182c19680891b0a04a40ad80e51f1a096c2ad943b0bde0a142e192dd0a01056e0448d8502b6173430c82a303c203a47d4415b8c1604a412d828503c214047d7836b0ab60602072c6190559022e1a1864481130224072832d01ca0224045819c823735fc8b7408b811205ec045836f01fe0ecc7ca908a81cb02240bd80e50116157c08d834d016a0e7c122815b01fe0d5a0adc11b011205ec05a834d011603942af839f048a168c2d6812902b61c7c2b1862704aa08ea0adc129031219e4a3c82f10bd2096421680ea82370224312808b01ca07fc2d185ad0abe02241b78167096606ec0ad840d01c2036444485c521da435a072c08901ca1894044808b023616842af88d106de09bc10d88d88237022c1b780e50112165c094855f030a046c0c0c5e52876083c130411b8c8a) (q (ReplayFast.packedGroup 6 0x541400241179c2e001208ac24d0009043615a800482130b0c002410783c6001207fc649000903ee21a800481db100c00240e58f86001205ec0bd00090386076800481bf048c0024035806a0012068d5470009033e1558004818f1f2c00240bf905a001205bc79f000902d61ca8004816715f400240b19c8e0012056d05b000902ae3f580048153143400240a589320012051c4a7000902862528004813f127c002409989da0012048c50f000902362158004811710a400240898e1a0012041c531000901de297800480e3149c00240678a4a0012031c4ef0009017e2858d30809f0ae41ef404d85ce369481240498a460012023c2d300090116002858f09de4d4434a854c808716340f44041800a14343cf86b1025500fe81c902b03ba404a019ced50c2a3b1a014c1790009008e7198004803f05d400240198a5a001200ac52b0009004e002852d001b00140af841d05910016009817304ee007c0098015003204a400282050906172c9cb8566800b004c00f800506d6003400a80190252008c1fe819f0972491414781b526d1008e009801f000a0dac006801500324ecc1f9818f0961007e1248645011a004c0b98277001a005400c8221003e004c0b98277001a4eac3ad88190111007e21c838307e5004e0218635001a14fc1da8015003204a400988af01a1004e00686450662004c1da841100310036011801f00ca00640068283002a04a41028cdd07fa469c24940238032003400f828302f6008c23f88af0c4d008e00c800d003e0a0c0bd80b5069a01940948023066e00a41b18281092a516427b876702d2416407c8dc5089a514c1c2823280530064006801f050605ec05a834d06e204a412483cb017e049a011c01f00ca00640068283002a101c89a8414803f00a40b9800d0252062400c80b5069a055c00a84f7115e05a402480f905021a9c23f94510929003600c8221001a008c01f85a102f63fac27b8157069a02d430d81691dda3f5407480e11d7200cc78881f3003e010445a8083013e1d0c3a286070e7e365c0388fb3044a019c7e4403f802a008c2204029802a109a011c0191ad60194099854500320034011821306e600a47ab861b1ea6037c3a0825a80530064011821300ca0dcc0c8813301a621ac0bd8373003200541a680b5017e062c17284d88047189c09486410d8a005423f823b0992101c19b8160802b005400c8347001a008c0cc8db100f2480406540238046096c13f8248802b0114007801500320d1c00480910052055410a890f0046029483881d50066003401f40458032085405290710046067201fc25b01ba3aca019c019025202b43284023821200660948279011a006430f800500660dac01f802304ee022c00081290d8a09a48db869d101a03e482a81d104ba0cfc0a7910f051a13d42b582bf0e92013201fc61f011600640068129000a00cc38780650a8a04cc7bc8f770c2645647bd4033811a008c17e8277011604a459b851d02de1d9c82c91b704f1006600c8248804705cc30f401984f60262006c05f02e600340228222801b00fc01982fd04ee008c02f8129020200349d5869d0eb61d8c40b85d520aa00649c2851b1ad60692006c03f00660bf4011805f001a06d409484b9051e4da417f819e803309dc080803f00660bf4006801903f206d49d5869d0fa61d6c2e6879329f60fbc1af92ce807f09dc022800d003207e4094820509064eac08087630d3a205c2e685d70ace53ec1ea4023801a00640fc803300c6011c0998545008a017c7a281fb1d3a008c0b982770b1245c41ba81df025216e4027818700ee1dcc3ba878723060a2c038824b007e42da03bc5570e62064a031c05f008a00cc0b980a90155011e006858922e2017c01980190abe035c0fd812906da126c2178803038a018c16e812f2166054c1c280470a3617cca804063801a16248b8849b0a22467c93e405f806600342af8589076a017c8b8806300ee144424d839c80c7017c2d080330141017e01983b5001a00640fd85ad00ca0eb42a2813301623d42022c033001a162400c855f01ae04a402283b500be05ec0318625038a0dcc05b85f30bde029c10d863880c7003400c81f9006601140bd8349041a017c1da855f0b423d84211862480bf00342c48033008a0ed404390b700be0d1c00c81f90abe04a473a817b016a19a42ac890d01660c540a1814b0b5d0116019800d003207e40fd8589067e08340b9806304ee011485b803f05420e84179809510fd018e03180a301f200cc0b98277018e1a7498d85d70eb604dc1ea40c7801a00640fc833f018e0af414a829729ee52bc7368063014603e4019820d0abe04a43068413019e1c6c4639267058a248a067c17304ee0ce4019812909720814006801903f207eca0186bd033e1acc165822b0eb60562063c063014603e40b982770c5a43a4063846b0825031e0b9827700c6028c07c862d21d200cc15982fd001a00640fc833f041a157c2c483791b9a104c026c6430099028e006801903f200cc19f820d03f6162416d82c103ae126c9024063801a00640fc8033067e08340fd858900c60b6c16081d7240a0fa43c8800d003207ec09486150c32177ca1d810680c705cc13b8033025203e4031862d21d2081425c84130926372c23587690d6e1d4c74280a280c7003400c81f900660cfc10680f90a8a) (ReplayFast.packedGroup 6 0x21842318078804700343bd812901c600742af886d002610cc2ce843109a600c406e802907b600dc03980791236024c10e854d0b46008c0d780f0806f06bc5fd8289160100ae006801307b600c4033800f1e12219412981dd01823f1200ec00d0ef6014411b800d0ef6474409486b700f600343bd812923a21adc071800f00260f6c0d082430b6e00343bd91d1003a150409486b704c601440a0855f002601e401182e1077204cca414023801a007c01880dd00ce098c1388029002600847848233176d00865b5806116cd0076006877b240a04a2009c00d0152004c3bd8afd085e4a74028810d004204ac26283f10039004e009800d006202a457e8081040210bc01b811b0252014494e83eb008205041c68135124a42d403184dd07e202b4014800f004600ac23e8643056e1c742a6810305221bec2bd4023801a004c01880a915fa0204100842f006e046c0948051253a0fac02080ad001e16d4011404180ea4e0c6c040238046010c2bd4037802602a40068031085e2bf404080510042435c100402181522bf40188141026a24948594013885e003401880590102004c0e180212166071c8e781168043003401880590102004c0e181c70152046c03180a70036014421b893307e2473c0118117114e0422009c00d0062016404080a9085e16f420f81cb239d0036006804129be003c00980eb006e01a41c6805b013200840638417046601742c1835d210e18142068729151a04cc16b86190645017602d800f002608cc006804129be0174075803700d20e3420b8021024602e404a801f005201dc13885890b66070c09980db064d01de07982f929821d9c3ae85750502308202ec00f002603ac01b806901720172034c143024a057a02ec00f002603ac20b80210246025400f802919ba2e5c3a789f480b700340148cd7001a003c00980eb0132008406387cf003e00dc02081250172025414389af060623ec5bd4041801e004c075800d082e0102010c00d001e004c0758417004201060af91f30af50086006800f29be008402d901f1d9e082c8054021801a537c007801301d600dc092855f00e2098c0288021015e01040698e7b04e10106006805d008101864e08c23160e2fe202ec05d04c6003c009807101d600dc09280b90abe007c014917106521504170956508de36fc1898f0480bb003c00980eb006e049405c80290466005c0788bc28083003c00980eb006e04940388051004202bc00694df026601a42c491708043054c219840a801b003c00980eb015210bc0068041026d0036028800d0382102c0a14013801e0364009922f00c2000c0a190cf081e02a402890df081215ea00ec585114d004e02e80d90026003c0af801d0042022c03b855f0266096428b8589038616ca02ec09901b2003c0af8013003a00840458585011a0174099915d026209641b782e9086609bc22a821b114d0236007801300ef1a5c0ee86ae80df559401f405b80b608d410c900280b73b040ee8ec68043057c2af839101ea002c8bd806f046a077474c813d1d3d0076007815f0abe03640548099016a0464217858500ba035c00184dd011e008400e800b071e45f483382e902a100760548099085e1374047805d124a089c46781088027004c007807702be157c05a886d016d004e007807702be016c07a855f072245ec00e80131d9d0076064801c80b7003c03b815f00263b0c06c805b0117160c031855f001e45c407380c708360fc42ff40778026003c761922f00b71854766401380ee004c0d9808b081e0364030922f0006003c0a190cf206239cc307805b205d022e03b840f0f8202fa009c0d900ee0184001922f001e397480d860f20321594009819b034e1024086840e8027003c80c8e5d01b20184001840f016e016c0094077801e01dc1058fca80ef003c7fd80770646057c2af808d0116039e00785830b7e3e542a68091011202c40949248811b098c045c615201101de00786191ff5019e02c91ca801f0234007808b01d2005403b80f512cd003e090801f01d2019c00a809901ce022c046918b029247cc30483d9085e003c00381152206004426e90d702fe00049b78d57040604b20a4c06700ee0264045808d0292053c000804f07560e9c0078085085e4bdc36484dc829f05540a4814e82ab052481e414f8c2641020a4c6170c1e40fa090c08d002a03a400640d382ee034a08ec121023a262204bd1710b12160c13881e5183501ae0358f3f03661a8a036c0b70751004e03680130ab621b405a806d0026052403680972296492c009814ba2f6032204bc06d0ef6004a015c34700560204a2e801a80db01dc00c806d028501be91c819a80db013c8e74013926a004a00ec0770032007c0a5815f21ae049407a8149003a00dc210824317560c24036806f029e3bcc7c38f3d2032065404b876e829f0c8c10583fb1ddd052e03b8019028b038c0a2877b21ae00c48a5842104862eac18881f71dde0fec803414580ee00643bd81448293013c8b84145a02e00c48a586170421050e0a183c7219d050e4148051085e02a404c81c109ba0c641c881a7000e026408a81c100120b320a0c06302aa41e2042c0a9010904de054917104621a1209ac119121602fa017c207005e0822042c099010900161bb800482531fc400241278f020012091c3210009046e12880048233)))) (q (q (ReplayFast.packedGroup 6 0x25c1cd810e802b00241c94013809a0012006c005002a004c00e8597001a02dc1d3401d8026165c002805d0b2e00342c68ec70c223b52009c0051ec20074768805f0b12161c2c28eab1d8200e422f82cf0026077c029405f803a3b4402f8004803b001400e844b1e7d017e05187d4803b017c1058f61000a112c051813b003a3cea02fc00500bb112c035402f8146001403f85ad005d016e1de8c50805f003c017815e809b014421d8013002a012400c800d006201cc94e814d0099014e8ca918f00a5016600c800480ab033c3d2404583560902021c27106de09ca01fc0130009009e01a80a506564c943d180350152512c0028359007e003c6938a11004e23ec6c38075012a12bc5d58301018a03ac03f8285168500fe01a800f01ca019400f8943007e0d640208a110fde34a2020d3250f46142c82b93190ca624448618c98807f27cc66a80df19a500d666591a71a1900b605080b0804f454469440258462098c068401d8b0e45c200dc01b129234c466b8d2f158a0094509401b8036337c99e8aa08037002c69e91351599002e99e834506622b2a004c00f016d001e0038035238a048a003c01f006a006c18f8035238a006c01380a3003a16b4016803d07ce028c00e85ad001e53fc9208f9f0176002400580070ce2052c0eb812f087e03541b78306807b25dc5228a3d1b3228c2016cff1014600742d6903707ce0f3c6c78ed320221ec47d1401b8146007405e8029006a17dc016801f003606a401f8316803700f4285801a807b34f4189803d20be1b62016c5f7005a337400f826913fe0cd4a244035814600741f380410146003c021803501520cec05b4035814600742c1803500820e2c04c85a701ae02f402a86b10d6e0164a44854d003e181412588d5026601c40228dcd262d016607d8099003e044c0a9829d0a9a01c498b40558146259c051801d0b0602f404c800f0106134430285a701ae114c02a87a1151a1b0202ac0a3001e007c05980a3123d010e05183cf00390106051801d0b0600d407b80bd0b4e16b421984310a9a085c02180411165011606680db1a62284c56281711a5d010626980a30866010421784430c0a075c08881328087090c120922c8083038c06e80fc807f142c462403d89d6139c5084039a02a40b41058ed6806f195407c80ac8057028c07040238862188407d40218152027c041400d80460034010820b1da1008e8129003044a3b1a010c1f70019005e00781cc8027003c00980190399004e05180a10b6d003680781b31d810016007800d006200740028391126a02640098083012242140a74013801a003c0028013241a0514009800d000a08cc00f800f013224d486b920d0052038c0d08243135e2e6452b8017018e048c5e38139178900160028071001e00740e6401b86264c62002c00f003a00140838128800b04a4007800d0026483401880dd01c6018c0108081253a010c3758005262e006c01e802b018e421484386050bfe01142c582e3287241ec09980230196360401b402b801e003407186eb0056004c3a6838d0071005e1198017178500e600680e301ba0074009800f0402011484391c1053a188c7058453291d00ae009874d001e003400e920d003e00a42b6863b00821c7437d803f1b020154110813300461ea40d880390056005c6a28ad106c231ca02ac299032d00fe06590e7026500f6007800d0052004c906801d007a00fc01c4043801a008494e80310102014407180dd001e10241f5843300f2246c11e91590162181201fc233002e338a01ec00d00424a740188081001e004c06e802900c6031c30280a7003610cc98b85ff0b1650e4099802319ad00e61df8fca806f06845db402b823a279a010c00d00b217dc09480dd00c6004c0078021018e18140158a8d06de0152015c00d00b2015c06e84df0056008e0068013241a0074011402b80262b140068073003e00a4009805f00563b7c01480131c520a24672402b96520fd44cd832f16650086009874d001a015c906801d001e008401583bf1fa500ae6968023801e00f430d82d68043005c1198d2c803b003400e85830ef6003c0318263018e42fc8438038803b003406e800d004208c4009801d0a6a0f6c0d7800d0062019c13880210026008c78480171a59008e0098c1a804300343bd8013003a14d403183db0062019c00780c70042008c13880372aca00a4015803e806f003401880670026007429a8021004609c4007823314d6047c199402b81861ac417881af18522fb46158bfb113629b2011c0dd0019008600680dd04960034007877b00c6031c009801d0a6a00aa00ec00d0ef600742668063001e3e6c006877b003a132c8e88023006e0244031801307b600c4033800f0832016c01480dd00421f8403782331e1229ac0828bda80430034018877b003a132c8e8841900b6037401180370122019c2db9171008601d40f2801f0052004c01080f1050e01845ff405b8d6e481436d85b70087179459a8542806f0034018806701ba09c2011c583001a1dec00e8091099a018c00790bf1f3500762af800d0ef6003c071801d08621bac0118d7f118e3e52011c00d001e007400984330b3a00c406e83db00ce09c40118f0910ca094c0ee813d1e59008e009800d0ef60074219859d0252003c07186eb0abe21b426980dd00520f6c01180370112) (q (ReplayFast.packedGroup 5 0x76008800706b20cbc782801d00ea008404d830e8043001c0098029006a1f5c62f401d800e0cbc0098f05003a026c686401b800e0cbc782802100360072010c007065e4c943d1905500263c140148281028e026c82b93850cb600d464d8c5f16c6304200ec00706b2004c68e889f1a91006e0038359002601d40b1801b061e347200dc00706b2004c1438bb51c962e02008c00d000e0cbc7828d2f000e0cbc99287a500263c141ac82870fde227c5d68de918bd0036001800f0059002e38e80b6800f003400180a10026007c007801b003a048c07281630056030c323804f0996002c07d8011075e001a00ec0131572006c011801d004255143d2875d06b60cbc1a28075050e207c1758a57006e292a011c0030142003c00d80b100ea18a400e4021803601d417a801c8037026400780030052008c012871d004200a400f801b1591009600e8013003e0094144802f00790096565801d00262ae400186a10306205c080873905123d1c1408025006229dc5848a34806300bc0258a36804b00bc5194023803a009458c80030142004c012831f001e02640488083003a007c8db91390d3a205c04a80f902021ce41448f47050200f4388802305ee29fa011c00300fe004c05085f3001e011c2bd85910046157c0e981c303f202745264025800602840078099018e00740098025157e2b048a88a7d010e0a045344025803a0cbc00984e9004a03e40c1815d00621d743b18a870f4a205c04391210a79009600e802500622a1c043828114e500c6009881f043e0f24144807d1489009600e80130baa1a8489c869d102e0254080873905123d1c1408025146a29dc03e8a60804b004c0f58087033228ca00ec0291541005e01489f4802b007c4c7859f0502276c04389c880270e14001400d803e261a002c075169a0592001c003001a004a001c00508da000a006c005014601248cf826300a210ec8b8800d014a165c007805900160c74307825e801b08dc02740038032000a005c00b000a0f9c00b400b87ca000c005800d0025002e001805700a2028c06e803108924a74004855f07c604c4099802908760124844829d0156098c04b814d008607940938bf9183e002c611400d80ae0032003c015000e007200ac15f0abe407c30a9039002a186481b40079faa04fc7b0815f0abe007c002896701de00ec30a80b7070a114c09881131fea04cca648007052603ac892881b299500760af855f1d8e00cc30c8ed3002b005415d806323d9005604180911f290036007806c8007003c05b800d00a2005400280a3001e00c47b0803f0876012406e807301c60134001855f0462098c1e08025029a) (ReplayFast.packedGroup 4 0x1e9482c8a192a2e281a002c0110016001400380130052332c66f84e906ce0ef499e94f119ba336c0b18c4a8023002c0028007002600a4001800f001a337419e8ccb013202840638cdb1b8a36648a8880d172e312c82a808728b22fe2005c00b000a004c0148cca8017002c0488005002600a4001800f19ae027c03280b119b633748a885d51b32312c0009139172e02642178085012a0112005c005002201c400c800b0036001c00980050052007c03a8cdf085e35ec3ad810a8037001400380130052337438e801b19aa060c07c810101fe016a00dc0df000d0046002800f016e002e0148cd6800b0044003801b0006004404f800f000a02c40098d13000e0d640018011013e003c00280b11ae6196440f8095003a002c636401d8006027c00780b100024dbc21e400b8006027c00780b1002602145de842f013202a40098044800b00740088029001e002c003832f00224c943d180130006027c0548029003e0084013944b0d92000c04f80a90026319421793830caa03ec2e68565000200148b2402180ea001c19793250f4a1d741ac809b1ae6207c175803717010076008800f01ca0194144802f000e004c00e8b5b01362d0200ec00700370cbc02a93248023004400d801d0022001c19780290e3a01d47828287000e004c5e3809b1755))) (q (ReplayFast.packedGroup 3 0x274c4e089e5118226ba005c01f001e000c00480e5000a2862004c003000a007c00c8287135e01d401782891341000e004801900050026014800b00061b4438e80088007001400f8003050e26bc03a80108007002c3d1800d002a000c04f80a9000a001c014801f001e1c7451780ed1af5005603a801f000a1182006c0070f464154a608005003e288403a846080170014003801f0016003400d8a211e0a530418990550f46005200dc00b00330014009801f00321e8c3d2905520b2545c2fc400b800a007c0078003013e02c40058287135e005400cc82f000d0046003801f128d002e0078003013e02c40028013003e) (q (ReplayFast.packedGroup 1 0x7c001800900ca0004144802f134500060058331000600240328007002600a4020800700160cc4140801f0006001482b835909ce175414383f90002) (ReplayFast.packedGroup 0 0x1f0002001400b4001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35862 : (runProg 6 (evenMask 217) (s35862,get4 s35862 0) p35862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h28 h39 h56 h64 h72 h76 h79 h80 h88 h92 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35862 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,Z7774,(R u1 Z4 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5149 u39 39) u103 103),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z1947 u34 34),Z5540,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R Z2835 u120 120),(R (R Z6406 u28 28) u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4243 u79 79),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5241 u79 79),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2239,Z5651,Z2239,Z2239⟩,⟨Z3037,Z6658,Z3037,Z3037⟩⟩,⟨⟨(R u12 Z471 12),Z4479,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1475 29),Z5334,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2383 45),Z5774,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3260,Z7082,Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5062 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5442,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),(R (R Z6058 u28 28) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3514,Z7492,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,Z7803,(R u1 Z37 1)⟩,⟨Z1095,Z5181,Z1095,Z1095⟩,⟨(R u56 Z2042 56),(R (R Z5564 u39 39) u103 103),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2921 113),(R (R Z6502 u28 28) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4314,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1307,(R (R (R Z5260 u39 39) u79 79) u103 103),Z1307,Z1307⟩,⟨Z2274,Z5678,Z2274,Z2274⟩,⟨Z3060,Z6771,Z3060,Z3060⟩⟩,⟨⟨(R u12 Z522 12),Z4542,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1496 93),Z5362,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5809,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3315 u120 120),Z7180,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z924,Z5086,Z924,Z924⟩,⟨Z1800,(R (R Z5465 u39 39) u103 103),Z1800,Z1800⟩,⟨Z2662,Z6118,Z2662,Z2662⟩,⟨Z3613,Z7555,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4147,(R Z7845 u64 64),(R u1 Z89 1)⟩,⟨(R Z1143 u88 88),(R Z5203 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5593,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z2979,(R (R (R Z6532 u28 28) u64 64) u92 92),Z2979,Z2979⟩⟩,⟨⟨Z293,Z4366,Z293,Z293⟩,⟨(R Z1357 u92 92),(R Z5283 u79 79),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2313 109),(R (R Z5709 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3101 u92 92),(R Z6855 u64 64),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u12 Z580 12),Z4614,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1528 93),Z5388,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),Z5855,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,(R Z7282 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z962,(R (R Z5107 u39 39) u103 103),Z962,Z962⟩,⟨Z1836,Z5494,Z1836,Z1836⟩,⟨(R u113 Z2713 113),Z6198,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3677,Z7630,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4195 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,(R Z5222 u79 79),Z1168,Z1168⟩,⟨Z2210,Z5622,Z2210,Z2210⟩,⟨Z3006,Z6607,Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4430,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1402,(R Z5312 u79 79),Z1402,Z1402⟩,⟨(R u45 Z2331 45),Z5738,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3206,(R (R Z6948 u28 28) u92 92),Z3206,Z3206⟩⟩,⟨⟨(R u80 Z708 80),Z4690,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1566 29),Z5420,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2552 113),Z5998,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3456,(R (R (R Z7352 u28 28) u64 64) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u24 Z990 24),Z5128,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u98 Z1857 98),Z5519,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2769,(R Z6290 u64 64),Z2769,Z2769⟩,⟨Z3762,(R (R (R Z7717 u28 28) u64 64) u92 92),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,Z7778,(R u65 Z20 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5159,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u98 Z1956 98),Z5545,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z2839 u103 103),Z6418,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4251 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5246 u79 79),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2248,Z5657,Z2248,Z2248⟩,⟨Z3043,Z6676,Z3043,Z3043⟩⟩,⟨⟨(R u106 Z495 106),Z4502,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1484 93),Z5340,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z5787,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3293,Z7100,Z3293,Z3293⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5067 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5448,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u113 Z2605 113),Z6070,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3559,(R (R Z7515 u28 28) u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4123 u79 79),Z7813,(R u1 Z43 1)⟩,⟨(R u24 Z1106 24),Z5186,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u72 Z2071 72),Z5575,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u113 Z2939 113),(R (R Z6510 u28 28) u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z281,Z4323,Z281,Z281⟩,⟨(R Z1328 u28 28),(R Z5266 u79 79),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2282 106),(R (R Z5684 u39 39) u103 103),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z6807 u28 28) u92 92),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z531,Z4550,Z531,Z531⟩,⟨Z1500,Z5367,Z1500,Z1500⟩,⟨Z2478,Z5816,Z2478,Z2478⟩,⟨Z3319,Z7209,Z3319,Z3319⟩⟩,⟨⟨Z929,Z5090,Z929,Z929⟩,⟨(R (R Z1813 u97 97) u103 103),Z5472,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2669,Z6138,Z2669,Z2669⟩,⟨Z3617,(R (R Z7580 u28 28) u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4158 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1147 u88 88),(R Z5208 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 (R u98 Z2176 98) 106),Z5599,(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,⟨Z2985,Z6574,Z2985,Z2985⟩⟩,⟨⟨(R Z321 u8 8),Z4373,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1375,(R (R (R Z5289 u39 39) u79 79) u103 103),Z1375,Z1375⟩,⟨(R u109 Z2317 109),Z5716,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6863,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z4625 u39 39) u103 103),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1532 93),(R (R Z5394 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2517 113),Z5862,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3382,Z7314,Z3382,Z3382⟩⟩,⟨⟨Z970,Z5113,Z970,Z970⟩,⟨(R Z1844 u34 34),Z5500,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2726 113),Z6238,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3719,(R (R (R Z7704 u28 28) u64 64) u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z139,(R Z4203 u79 79),Z139,Z139⟩,⟨Z1192,(R Z5226 u79 79),Z1192,Z1192⟩,⟨Z2215,(R (R Z5627 u39 39) u103 103),Z2215,Z2215⟩,⟨Z3016,Z6618,Z3016,Z3016⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4439 u39 39) u103 103),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1406,Z5317,Z1406,Z1406⟩,⟨(R u45 Z2338 45),Z5745,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3211,(R Z6958 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z722,Z4706,Z722,Z722⟩,⟨(R u93 Z1580 93),Z5426,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6006,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3463,Z7370,Z3463,Z3463⟩⟩,⟨⟨(R u24 Z996 24),Z5133,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1861,Z5523,Z1861,Z1861⟩,⟨Z2779,(R (R Z6360 u28 28) u92 92),Z2779,Z2779⟩,⟨Z3771,(R (R Z7721 u28 28) u92 92),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R Z7790 u64 64),(R u65 Z25 65)⟩,⟨Z1065,Z5164,Z1065,Z1065⟩,⟨(R u98 Z1963 98),Z5553,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u56 Z2846 56),Z6428,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z239 65),Z4265,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1278,(R (R (R Z5250 u39 39) u79 79) u103 103),Z1278,Z1278⟩,⟨Z2259,(R (R Z5664 u39 39) u103 103),Z2259,Z2259⟩,⟨Z3047,Z6696,Z3047,Z3047⟩⟩,⟨⟨(R u106 Z505 106),Z4511,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1488 93),Z5350,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2420 109),(R (R Z5793 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3300,(R (R (R Z7127 u28 28) u64 64) u92 92),Z3300,Z3300⟩⟩,⟨⟨Z894,(R Z5072 u79 79),Z894,Z894⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5453,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2615 113),Z6080,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3569,(R (R Z7520 u28 28) u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4131,Z7819,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1114,(R Z5193 u79 79),Z1114,Z1114⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5580,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2957,(R (R Z6518 u28 28) u92 92),Z2957,Z2957⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4337 u39 39) u103 103),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1341,(R Z5271 u79 79),Z1341,Z1341⟩,⟨(R u45 Z2298 45),Z5696,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3083,(R (R Z6832 u28 28) u92 92),Z3083,Z3083⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4567,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1504 29),Z5376,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2482,(R (R Z5827 u39 39) u103 103),Z2482,Z2482⟩,⟨Z3331,(R (R Z7241 u28 28) u92 92),Z3331,Z3331⟩⟩,⟨⟨Z933,Z5096,Z933,Z933⟩,⟨Z1818,Z5478,Z1818,Z1818⟩,⟨(R Z2676 u120 120),Z6154,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3642,(R (R Z7586 u28 28) u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4170,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1152 24),(R Z5212 u79 79),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u106 (R u98 Z2180 98) 106),Z5607,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R u106 Z2989 106),Z6586,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u72 Z329 72),Z4386,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1381 u28 28),(R Z5300 u79 79),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2321 109),Z5722,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,(R Z6873 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4638 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1536 93),Z5406,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2524 49),Z5872,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3433,(R (R Z7344 u28 28) u92 92),Z3433,Z3433⟩⟩,⟨⟨Z980,Z5118,Z980,Z980⟩,⟨(R u98 Z1848 98),Z5507,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2742,(R (R Z6252 u28 28) u92 92),Z2742,Z2742⟩,⟨Z3735,(R (R Z7708 u28 28) u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4215 u79 79),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1197 u88 88),(R Z5232 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2229,Z5638,Z2229,Z2229⟩,⟨Z3028,Z6630,Z3028,Z3028⟩⟩,⟨⟨(R u65 Z440 65),Z4449,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1410 u92 92),Z5322,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2358 109),Z5752,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3235 u64 64),Z7004,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4727,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1592 93),Z5431,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2577 49),Z6016,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3489,Z7378,Z3489,Z3489⟩⟩,⟨⟨Z1005,Z5138,Z1005,Z1005⟩,⟨(R u109 Z1905 109),Z5529,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2783 u120 120),Z6378,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3823,(R (R Z7725 u28 28) u92 92),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3880,Z7798,(R u65 Z31 65)⟩,⟨(R u93 Z1082 93),(R (R Z5170 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 Z1969 98),Z5558,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6442,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z264,Z4294,Z264,Z264⟩,⟨(R u93 Z1292 93),(R Z5256 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2269 106),(R (R Z5672 u39 39) u103 103),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3051,Z6755,Z3051,Z3051⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4523 u39 39) u103 103),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1492 93),(R (R Z5355 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2457 u16 16),Z5804,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3309,Z7154,Z3309,Z3309⟩⟩,⟨⟨Z920,(R (R Z5080 u39 39) u103 103),Z920,Z920⟩,⟨(R Z1788 u39 39),Z5458,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u56 Z2645 56),Z6088,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3589,Z7534,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4139,(R Z7829 u64 64),(R u65 Z69 65)⟩,⟨Z1138,(R Z5197 u79 79),Z1138,Z1138⟩,⟨(R u109 Z2128 109),Z5587,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2973,(R (R Z6525 u28 28) u92 92),Z2973,Z2973⟩⟩,⟨⟨(R u72 Z289 72),Z4350,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1353,(R (R (R Z5277 u39 39) u79 79) u103 103),Z1353,Z1353⟩,⟨(R u45 Z2304 45),Z5701,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3090,(R (R (R Z6838 u28 28) u64 64) u92 92),Z3090,Z3090⟩⟩,⟨⟨(R Z564 u79 79),Z4587,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1508 29),Z5381,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2506 113),(R (R Z5835 u39 39) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3339,(R (R (R Z7247 u28 28) u64 64) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z953,Z5102,Z953,Z953⟩,⟨Z1826,(R (R Z5483 u39 39) u103 103),Z1826,Z1826⟩,⟨(R Z2680 u120 120),Z6178,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3651,Z7608,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4186,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1160,(R Z5217 u79 79),Z1160,Z1160⟩,⟨Z2197,Z5615,Z2197,Z2197⟩,⟨Z2994,(R Z6598 u64 64),Z2994,Z2994⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4414,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1385 u28 28),(R Z5305 u79 79),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2325 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3182 u64 64),(R (R Z6906 u28 28) u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4682,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1556 29),Z5411,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2531 49),(R (R Z5986 u28 28) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3439,(R (R Z7348 u28 28) u92 92),Z3439,Z3439⟩⟩,⟨⟨Z985,Z5124,Z985,Z985⟩,⟨Z1853,Z5512,Z1853,Z1853⟩,⟨(R u56 Z2750 56),Z6270,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3758,(R (R Z7713 u28 28) u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R (R Z4223 u39 39) u79 79) u103 103),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u24 Z1202 24),(R Z5236 u79 79),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2235,Z5644,Z2235,Z2235⟩,⟨Z3032,Z6648,Z3032,Z3032⟩⟩,⟨⟨Z459,Z4463,Z459,Z459⟩,⟨(R u29 Z1469 29),Z5328,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2363 109),(R (R Z5763 u39 39) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3245,Z7017,Z3245,Z3245⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5058 u79 79),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u80 Z1642 80),(R (R Z5435 u39 39) u103 103),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2587 49),Z6038,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3500,(R Z7391 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z1019,Z5143,Z1019,Z1019⟩,⟨Z1924,(R (R Z5534 u39 39) u103 103),Z1924,Z1924⟩,⟨(R u56 Z2796 56),Z6386,(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3843,(R (R (R Z7731 u28 28) u64 64) u92 92),Z3843,Z3843⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R Z7775 u64 64),(R u1 Z8 1)⟩,⟨(R Z1038 u88 88),Z5155,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1948,Z5541,Z1948,Z1948⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6408 u28 28) u92 92),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4246 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1212 24),(R Z5242 u79 79),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2240,Z5652,Z2240,Z2240⟩,⟨Z3038,Z6660,Z3038,Z3038⟩⟩,⟨⟨Z476,(R (R Z4481 u39 39) u103 103),Z476,Z476⟩,⟨(R u29 Z1476 29),Z5335,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2385 45),Z5776,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3261,(R (R Z7084 u28 28) u92 92),Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5063 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5443,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z6060 u28 28) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3517,Z7495,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,Z7804,(R u1 Z38 1)⟩,⟨(R u24 Z1096 24),Z5182,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u56 Z2044 56),(R (R Z5565 u39 39) u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2928 113),(R (R Z6504 u28 28) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4317,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1317,(R Z5262 u79 79),Z1317,Z1317⟩,⟨Z2276,Z5679,Z2276,Z2276⟩,⟨Z3066,Z6772,Z3066,Z3066⟩⟩,⟨⟨Z525,Z4543,Z525,Z525⟩,⟨(R u93 Z1497 93),Z5363,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2468 80),Z5810,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3316 u120 120),Z7181,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z926,Z5087,Z926,Z926⟩,⟨Z1801,Z5467,Z1801,Z1801⟩,⟨Z2663,(R (R Z6126 u28 28) u92 92),Z2663,Z2663⟩,⟨Z3614,(R Z7560 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4150,Z7849,(R u1 Z90 1)⟩,⟨(R Z1144 u88 88),(R Z5205 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5595,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u106 Z2982 106),Z6570,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z298,Z4367,Z298,Z298⟩,⟨Z1358,(R Z5284 u79 79),Z1358,Z1358⟩,⟨(R u109 Z2314 109),Z5711,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3102 u92 92),Z6856,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4615,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1529 93),Z5389,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2512 113),Z5856,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3372,Z7307,Z3372,Z3372⟩⟩,⟨⟨Z967,Z5109,Z967,Z967⟩,⟨Z1837,Z5496,Z1837,Z1837⟩,⟨(R u113 Z2714 113),Z6202,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3679,(R (R Z7698 u28 28) u92 92),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4198 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,(R Z5223 u79 79),Z1186,Z1186⟩,⟨Z2211,Z5623,Z2211,Z2211⟩,⟨Z3009,Z6608,Z3009,Z3009⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4435,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1403,Z5313,Z1403,Z1403⟩,⟨(R u45 Z2332 45),Z5740,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3207,Z6950,Z3207,Z3207⟩⟩,⟨⟨(R u80 Z709 80),Z4691,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1567 29),Z5421,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2553 113),Z6000,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3458,Z7362,Z3458,Z3458⟩⟩,⟨⟨Z992,Z5129,Z992,Z992⟩,⟨(R u98 Z1858 98),Z5520,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2770,(R Z6291 u64 64),Z2770,Z2770⟩,⟨Z3763,(R (R Z7718 u28 28) u92 92),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R Z7781 u64 64),(R u65 Z21 65)⟩,⟨Z1042,Z5160,Z1042,Z1042⟩,⟨(R u98 Z1957 98),Z5548,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u56 Z2841 56),Z6420,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4254,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z5247 u79 79),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u12 Z2249 12),Z5658,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3044,Z6680,Z3044,Z3044⟩⟩,⟨⟨Z502,Z4506,Z502,Z502⟩,⟨(R u93 Z1485 93),Z5342,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),Z5788,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3294,(R Z7106 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5068 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5449,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u113 Z2612 113),Z6072,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3563,(R (R Z7516 u28 28) u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4126,(R Z7814 u64 64),(R u65 Z62 65)⟩,⟨(R u24 Z1107 24),Z5190,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u72 Z2074 72),Z5576,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2942,(R (R Z6512 u28 28) u92 92),Z2942,Z2942⟩⟩,⟨⟨Z282,Z4326,Z282,Z282⟩,⟨(R Z1329 u28 28),(R Z5267 u79 79),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2285,(R (R Z5685 u39 39) u103 103),Z2285,Z2285⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6817 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z554,Z4551,Z554,Z554⟩,⟨(R u29 Z1501 29),Z5368,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2479 80),(R (R Z5823 u39 39) u103 103),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3320,(R (R Z7216 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z930,Z5092,Z930,Z930⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z5473 u39 39) u103 103),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2670,Z6140,Z2670,Z2670⟩,⟨Z3618,(R (R Z7581 u28 28) u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4159 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,(R Z5209 u79 79),Z1148,Z1148⟩,⟨(R u106 (R u98 Z2177 98) 106),(R (R Z5600 u39 39) u103 103),(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨(R u106 Z2986 106),Z6576,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4374,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1376,(R (R (R Z5290 u39 39) u79 79) u103 103),Z1376,Z1376⟩,⟨(R u109 Z2318 109),(R (R Z5717 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6864,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z4626 u39 39) u103 103),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1533 93),(R (R Z5395 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),Z5866,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3384,(R (R Z7321 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨Z971,Z5114,Z971,Z971⟩,⟨(R u98 Z1845 98),Z5501,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2731,Z6242,Z2731,Z2731⟩,⟨Z3722,(R (R Z7705 u28 28) u92 92),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,(R Z4206 u79 79),Z141,Z141⟩,⟨Z1193,(R (R (R Z5227 u39 39) u79 79) u103 103),Z1193,Z1193⟩,⟨Z2223,(R (R Z5629 u39 39) u103 103),Z2223,Z2223⟩,⟨Z3018,Z6620,Z3018,Z3018⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4445,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1407 u92 92),Z5318,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2339 45),Z5746,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3232 u64 64),(R (R Z6987 u28 28) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4722,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1581 93),Z5428,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2557 113),Z6008,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3465,Z7375,Z3465,Z3465⟩⟩,⟨⟨Z999,Z5135,Z999,Z999⟩,⟨Z1864,(R (R Z5524 u39 39) u103 103),Z1864,Z1864⟩,⟨Z2780,Z6366,Z2780,Z2780⟩,⟨Z3773,(R (R (R Z7722 u28 28) u64 64) u92 92),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R Z7793 u64 64),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1966,Z5554,Z1966,Z1966⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6432,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z244,Z4266,Z244,Z244⟩,⟨(R u93 Z1281 93),(R Z5252 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u12 Z2260 12),Z5666,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3048,Z6724,Z3048,Z3048⟩⟩,⟨⟨(R Z506 u76 76),Z4518,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1489 93),Z5351,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z5794 u39 39) u103 103),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3302,Z7145,Z3302,Z3302⟩⟩,⟨⟨Z904,Z5074,Z904,Z904⟩,⟨Z1765,Z5454,Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z6082,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3572,(R (R (R Z7521 u28 28) u64 64) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4134,Z7821,(R u65 Z66 65)⟩,⟨Z1127,(R Z5194 u79 79),Z1127,Z1127⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5584,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2959,(R (R Z6520 u28 28) u92 92),Z2959,Z2959⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4338 u39 39) u103 103),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1343,(R Z5274 u79 79),Z1343,Z1343⟩,⟨(R u45 Z2299 45),Z5697,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3084,(R (R Z6833 u28 28) u92 92),Z3084,Z3084⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4582,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1505 29),Z5377,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),(R (R Z5829 u39 39) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3333,(R (R Z7243 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z934,Z5099,Z934,Z934⟩,⟨Z1823,Z5479,Z1823,Z1823⟩,⟨(R Z2677 u120 120),Z6156,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3644,(R (R (R Z7587 u28 28) u64 64) u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4171,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1154 24),(R Z5213 u79 79),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u106 (R u98 Z2182 98) 106),(R (R Z5609 u39 39) u103 103),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z2990,Z6588,Z2990,Z2990⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4390 u39 39) u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1382 u28 28),(R Z5301 u79 79),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2322 109),Z5723,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3179 u64 64),(R Z6877 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4639 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,Z5407,Z1553,Z1553⟩,⟨(R u49 Z2526 49),Z5954,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3434,(R (R Z7345 u28 28) u92 92),Z3434,Z3434⟩⟩,⟨⟨Z981,(R (R Z5119 u39 39) u103 103),Z981,Z981⟩,⟨Z1849,Z5508,Z1849,Z1849⟩,⟨(R u56 Z2745 56),Z6258,(R u56 Z2745 56),(R u56 Z2745 56)⟩,⟨Z3739,(R (R Z7710 u28 28) u92 92),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4217 u79 79),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1198 u88 88),(R Z5233 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2230,Z5640,Z2230,Z2230⟩,⟨Z3029,Z6632,Z3029,Z3029⟩⟩,⟨⟨(R u65 Z446 65),Z4450,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1411 u92 92),Z5325,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z5753 u39 39) u103 103),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3237,Z7009,Z3237,Z3237⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4730,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1594 93),Z5432,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2578 49),Z6018,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3491,Z7379,Z3491,Z3491⟩⟩,⟨⟨(R u24 Z1008 24),Z5139,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 Z1906 109),Z5530,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2784 u120 120),Z6380,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3829,(R (R (R Z7726 u28 28) u64 64) u92 92),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3881,Z7799,(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1083 93),(R (R Z5171 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1974,(R (R Z5560 u39 39) u103 103),Z1974,Z1974⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z6446 u64 64),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z265,Z4302,Z265,Z265⟩,⟨(R u93 Z1293 93),(R Z5257 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2270 106),Z5674,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3052,Z6756,Z3052,Z3052⟩⟩,⟨⟨(R u12 Z517 12),Z4530,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1493 93),Z5357,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5805,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3311 u120 120),(R Z7169 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z921,Z5082,Z921,Z921⟩,⟨Z1789,Z5459,Z1789,Z1789⟩,⟨(R u56 Z2646 56),Z6094,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3591,Z7546,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4142,Z7833,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1139,(R Z5198 u79 79),Z1139,Z1139⟩,⟨(R u106 (R u98 Z2164 98) 106),Z5589,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨(R u106 Z2975 106),(R (R Z6526 u28 28) u92 92),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z290,Z4358,Z290,Z290⟩,⟨(R Z1354 u92 92),(R Z5279 u79 79),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2305 45),Z5705,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3092,Z6848,Z3092,Z3092⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4591 u39 39) u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1509 29),Z5384,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2507 113),(R (R Z5836 u39 39) u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3341,(R Z7264 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z954,Z5103,Z954,Z954⟩,⟨Z1827,(R (R Z5485 u39 39) u103 103),Z1827,Z1827⟩,⟨(R u49 Z2682 49),(R (R Z6190 u28 28) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3656,(R Z7611 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4187,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1161,(R Z5219 u79 79),Z1161,Z1161⟩,⟨Z2198,Z5616,Z2198,Z2198⟩,⟨Z2999,Z6602,Z2999,Z2999⟩⟩,⟨⟨(R u72 Z383 72),Z4418,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1386,(R Z5306 u79 79),Z1386,Z1386⟩,⟨(R u109 Z2326 109),(R (R Z5729 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3195,Z6918,Z3195,Z3195⟩⟩,⟨⟨(R Z693 u16 16),Z4683,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1557 29),Z5417,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2549 113),(R (R Z5988 u28 28) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3451,(R (R Z7349 u28 28) u92 92),Z3451,Z3451⟩⟩,⟨⟨Z986,Z5125,Z986,Z986⟩,⟨Z1854,(R (R Z5513 u39 39) u103 103),Z1854,Z1854⟩,⟨Z2751,Z6278,Z2751,Z2751⟩,⟨Z3759,(R (R Z7714 u28 28) u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4234 u79 79),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5237 u79 79),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2236,Z5645,Z2236,Z2236⟩,⟨Z3033,(R Z6650 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R u12 Z460 12),Z4466,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1471 29),Z5329,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2364 109),(R (R Z5765 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3246,Z7054,Z3246,Z3246⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z5059 u79 79),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u80 Z1648 80),Z5437,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2588 49),Z6046,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3501,(R Z7394 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z1025,Z5145,Z1025,Z1025⟩,⟨Z1940,Z5536,Z1940,Z1940⟩,⟨Z2828,Z6388,Z2828,Z2828⟩,⟨Z3847,Z7769,Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3863,Z7776,(R u1 Z18 1)⟩,⟨(R Z1039 u92 92),Z5156,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1950 u34 34),Z5542,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6414,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4247 u79 79),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z5244 u79 79),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2241,Z5654,Z2241,Z2241⟩,⟨Z3041,Z6662,Z3041,Z3041⟩⟩,⟨⟨Z491,Z4490,Z491,Z491⟩,⟨(R u29 Z1477 29),Z5338,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),Z5777,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3263,Z7086,Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5064 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5445,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u113 Z2603 113),Z6066,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3522,(R (R Z7513 u28 28) u92 92),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3963,(R Z7807 u64 64),(R u1 Z40 1)⟩,⟨Z1101,Z5184,Z1101,Z1101⟩,⟨(R u56 Z2047 56),Z5572,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2933 113),(R (R Z6506 u28 28) u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4318,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1324,(R Z5263 u79 79),Z1324,Z1324⟩,⟨(R u106 Z2279 106),(R (R Z5681 u39 39) u103 103),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6778 u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z528,Z4546,Z528,Z528⟩,⟨(R u93 Z1498 93),Z5364,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2470 80),Z5814,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3317,(R (R Z7204 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z927,Z5088,Z927,Z927⟩,⟨Z1811,Z5470,Z1811,Z1811⟩,⟨Z2664,(R (R Z6128 u28 28) u92 92),Z2664,Z2664⟩,⟨Z3615,(R Z7563 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4151,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1145 u88 88),(R Z5206 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 Z2174 106),Z5596,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2983,Z6571,Z2983,Z2983⟩⟩,⟨⟨Z300,Z4369,Z300,Z300⟩,⟨(R Z1359 u92 92),(R (R (R Z5286 u39 39) u79 79) u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2315 109),Z5712,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6857,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4618,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1530 93),(R (R Z5391 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2514 113),Z5860,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3373,(R (R Z7309 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z968,Z5110,Z968,Z968⟩,⟨Z1838,Z5497,Z1838,Z1838⟩,⟨(R u113 Z2719 113),Z6210,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3716,(R (R Z7701 u28 28) u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4199 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1187,(R Z5224 u79 79),Z1187,Z1187⟩,⟨Z2212,Z5624,Z2212,Z2212⟩,⟨Z3011,Z6614,Z3011,Z3011⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4437 u39 39) u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1404,Z5314,Z1404,Z1404⟩,⟨(R u45 Z2333 45),Z5742,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3208,Z6952,Z3208,Z3208⟩⟩,⟨⟨(R u80 Z711 80),Z4698,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1568 29),Z5422,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6002,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3460,Z7363,Z3460,Z3460⟩⟩,⟨⟨Z993,(R (R Z5130 u39 39) u103 103),Z993,Z993⟩,⟨(R u98 Z1859 98),Z5521,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2777,Z6350,Z2777,Z2777⟩,⟨Z3764,(R (R Z7719 u28 28) u92 92),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,Z7785,(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),Z5162,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1960,Z5550,Z1960,Z1960⟩,⟨(R u56 Z2843 56),Z6422,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z232 65),Z4258,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,(R Z5248 u79 79),Z1254,Z1254⟩,⟨(R u12 Z2251 12),Z5660,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3045,Z6692,Z3045,Z3045⟩⟩,⟨⟨(R u106 Z503 106),Z4507,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1486 93),Z5347,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),(R (R Z5790 u39 39) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3296,(R (R Z7120 u28 28) u92 92),Z3296,Z3296⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5070 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5451,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u113 Z2613 113),Z6074,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3564,(R (R Z7517 u28 28) u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4127,(R Z7817 u64 64),(R u65 Z63 65)⟩,⟨(R u24 Z1108 24),Z5191,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5578,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2946,(R (R Z6514 u28 28) u92 92),Z2946,Z2946⟩⟩,⟨⟨Z283,Z4330,Z283,Z283⟩,⟨(R Z1330 u28 28),(R Z5268 u79 79),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2293 u76 76),(R (R Z5686 u39 39) u103 103),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3079,(R (R Z6830 u28 28) u92 92),Z3079,Z3079⟩⟩,⟨⟨Z558,Z4555,Z558,Z558⟩,⟨(R u29 Z1502 29),Z5372,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2480 80),(R (R Z5825 u39 39) u103 103),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3321,(R (R Z7239 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z931,Z5093,Z931,Z931⟩,⟨(R Z1815 u97 97),Z5475,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2674,Z6142,Z2674,Z2674⟩,⟨Z3619,(R (R Z7582 u28 28) u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4166,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1149 24),(R Z5210 u79 79),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u106 Z2178 106),Z5603,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2987,Z6578,Z2987,Z2987⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4378,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1378,(R (R (R Z5291 u39 39) u79 79) u103 103),Z1378,Z1378⟩,⟨(R u109 Z2319 109),Z5719,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6865,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4627 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),(R (R Z5396 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z5867,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3385,Z7328,Z3385,Z3385⟩⟩,⟨⟨Z972,Z5115,Z972,Z972⟩,⟨(R u98 Z1846 98),Z5502,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2734,(R (R Z6250 u28 28) u92 92),Z2734,Z2734⟩,⟨Z3724,(R (R Z7706 u28 28) u92 92),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4210 u79 79),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R Z1195 u88 88),(R Z5229 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2224,(R (R Z5630 u39 39) u103 103),Z2224,Z2224⟩,⟨Z3023,Z6622,Z3023,Z3023⟩⟩,⟨⟨(R u1 Z408 1),Z4446,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1408 u92 92),(R (R Z5319 u39 39) u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5750,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3233 u64 64),(R (R (R Z6991 u28 28) u64 64) u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4723,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1583 93),Z5429,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6012,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3467,(R Z7376 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u24 Z1001 24),Z5136,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1869,Z5526,Z1869,Z1869⟩,⟨(R Z2781 u120 120),Z6368,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3793,(R (R Z7723 u28 28) u92 92),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R Z7796 u64 64),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),(R (R Z5167 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1967 98),Z5556,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6434,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z247,(R (R Z4282 u39 39) u103 103),Z247,Z247⟩,⟨(R u93 Z1286 93),(R Z5253 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u12 Z2261 12),Z5669,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3049,Z6751,Z3049,Z3049⟩⟩,⟨⟨Z512,Z4519,Z512,Z512⟩,⟨(R u93 Z1490 93),Z5353,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R (R Z5795 u39 39) u103 103),Z2435,Z2435⟩,⟨Z3303,Z7148,Z3303,Z3303⟩⟩,⟨⟨Z906,Z5078,Z906,Z906⟩,⟨(R Z1786 u39 39),Z5455,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2617 113),Z6084,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3574,Z7532,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4135,(R Z7822 u64 64),(R u65 Z67 65)⟩,⟨Z1128,(R Z5195 u79 79),Z1128,Z1128⟩,⟨(R u109 Z2121 109),Z5585,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2967 u42 42),(R (R Z6522 u28 28) u92 92),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R u72 Z287 72),Z4346,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1350,(R Z5275 u79 79),Z1350,Z1350⟩,⟨(R u45 Z2301 45),Z5699,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3086,(R (R Z6834 u28 28) u92 92),Z3086,Z3086⟩⟩,⟨⟨(R Z562 u76 76),Z4583,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1506 29),Z5379,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2498 49),(R (R Z5830 u39 39) u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3335,(R (R Z7244 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z936,Z5100,Z936,Z936⟩,⟨Z1824,Z5480,Z1824,Z1824⟩,⟨Z2678,Z6162,Z2678,Z2678⟩,⟨Z3645,Z7605,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4179,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1155 24),(R (R (R Z5214 u39 39) u79 79) u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u106 Z2185 106),Z5611,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u106 Z2991 106),Z6592,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4402,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R Z1383 u28 28),(R Z5302 u79 79),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2323 109),Z5724,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3180 u64 64),(R Z6880 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4643 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),Z5409,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2527 49),Z5974,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3436,(R (R Z7346 u28 28) u92 92),Z3436,Z3436⟩⟩,⟨⟨Z983,Z5121,Z983,Z983⟩,⟨Z1850,Z5509,Z1850,Z1850⟩,⟨(R u56 Z2748 56),Z6262,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3741,(R (R (R Z7711 u28 28) u64 64) u92 92),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4219 u79 79),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1199 u88 88),(R Z5234 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2232,Z5641,Z2232,Z2232⟩,⟨Z3030,Z6638,Z3030,Z3030⟩⟩,⟨⟨(R u65 Z447 65),Z4458,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,Z5326,Z1412,Z1412⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5760,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3242,Z7011,Z3242,Z3242⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4731,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R u49 Z2579 49),(R Z6026 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3495,Z7386,Z3495,Z3495⟩⟩,⟨⟨(R Z1013 u28 28),(R (R Z5140 u39 39) u103 103),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u109 Z1917 109),Z5531,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2786 u120 120),Z6382,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3830,(R (R (R Z7729 u28 28) u64 64) u92 92),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3882,Z7801,Z35⟩,⟨(R u93 Z1088 93),Z5178,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2030,(R (R Z5561 u39 39) u103 103),Z2030,Z2030⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z6498 u28 28) u92 92),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z267,Z4306,Z267,Z267⟩,⟨(R u93 Z1299 93),(R Z5258 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2271 106),Z5675,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3054,(R (R Z6768 u28 28) u92 92),Z3054,Z3054⟩⟩,⟨⟨(R u12 Z518 12),Z4531,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1494 93),Z5358,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5806,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3312 u120 120),Z7174,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z922,Z5083,Z922,Z922⟩,⟨(R Z1791 u39 39),Z5463,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u56 Z2647 56),Z6106,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3593,Z7547,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4143,(R Z7836 u64 64),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1140,(R Z5199 u79 79),Z1140,Z1140⟩,⟨(R u106 Z2165 106),(R (R Z5590 u39 39) u103 103),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2976,(R (R Z6528 u28 28) u92 92),Z2976,Z2976⟩⟩,⟨⟨Z291,Z4362,Z291,Z291⟩,⟨(R Z1355 u92 92),(R Z5280 u79 79),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2306 45),Z5706,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3095,Z6849,Z3095,Z3095⟩⟩,⟨⟨(R u12 Z569 12),Z4599,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1510 29),Z5385,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2508 113),(R (R Z5837 u39 39) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3351,Z7265,Z3351,Z3351⟩⟩,⟨⟨Z959,Z5105,Z959,Z959⟩,⟨Z1828,(R (R Z5486 u39 39) u103 103),Z1828,Z1828⟩,⟨(R u49 Z2694 49),(R (R Z6191 u28 28) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3672,Z7614,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4190 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1164,(R Z5220 u79 79),Z1164,Z1164⟩,⟨Z2199,(R (R Z5617 u39 39) u103 103),Z2199,Z2199⟩,⟨Z3004,Z6604,Z3004,Z3004⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4422,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1400,(R Z5310 u79 79),Z1400,Z1400⟩,⟨(R u109 Z2328 109),(R (R Z5730 u39 39) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3198,(R (R Z6921 u28 28) u92 92),Z3198,Z3198⟩⟩,⟨⟨(R Z694 u16 16),Z4686,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1564 29),Z5418,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),Z5994,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3452,(R (R Z7350 u28 28) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z988,Z5126,Z988,Z988⟩,⟨(R u98 Z1855 98),Z5515,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2754,Z6280,Z2754,Z2754⟩,⟨Z3760,(R (R Z7715 u28 28) u92 92),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z183,(R Z4235 u79 79),Z183,Z183⟩,⟨(R u24 Z1206 24),(R Z5238 u79 79),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2237,Z5646,Z2237,Z2237⟩,⟨Z3034,(R Z6651 u64 64),Z3034,Z3034⟩⟩,⟨⟨Z465,Z4467,Z465,Z465⟩,⟨(R u29 Z1472 29),Z5330,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2365 109),(R (R Z5766 u39 39) u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3258,Z7055,Z3258,Z3258⟩⟩,⟨⟨Z830,(R Z5060 u79 79),Z830,Z830⟩,⟨(R (R Z1654 u88 88) u92 92),Z5438,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2589 49),Z6048,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3505,(R Z7397 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z1031,Z5146,Z1031,Z1031⟩,⟨(R Z1945 u34 34),Z5537,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2831,Z6390,Z2831,Z2831⟩,⟨Z3854,Z7770,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3864,Z7777,(R u65 Z19 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5157 u39 39) u103 103),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1953,(R (R Z5543 u39 39) u103 103),Z1953,Z1953⟩,⟨(R (R Z2838 u103 103) u120 120),Z6416,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4250 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5245 u79 79),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2242,(R (R Z5655 u39 39) u103 103),Z2242,Z2242⟩,⟨Z3042,Z6666,Z3042,Z3042⟩⟩,⟨⟨(R u106 Z492 106),Z4494,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1483 29),Z5339,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),Z5780,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3291,Z7089,Z3291,Z3291⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5065 u39 39) u79 79) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u98 Z1751 98),(R (R Z5446 u39 39) u103 103),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2604 113),Z6068,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3547,(R (R Z7514 u28 28) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4122 u79 79),(R Z7811 u64 64),(R u1 Z41 1)⟩,⟨Z1102,Z5185,Z1102,Z1102⟩,⟨(R u72 Z2069 72),Z5574,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u113 Z2934 113),(R (R Z6508 u28 28) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4322,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1327,(R Z5265 u79 79),Z1327,Z1327⟩,⟨(R u106 Z2280 106),(R (R Z5682 u39 39) u103 103),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z6795 u28 28) u92 92),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z529,Z4547,Z529,Z529⟩,⟨(R u93 Z1499 93),(R (R Z5365 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2471 80),Z5815,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3318,Z7206,Z3318,Z3318⟩⟩,⟨⟨Z928,Z5089,Z928,Z928⟩,⟨(R (R Z1812 u97 97) u103 103),Z5471,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2668,Z6134,Z2668,Z2668⟩,⟨Z3616,Z7564,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4155,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1146,(R Z5207 u79 79),Z1146,Z1146⟩,⟨(R u106 Z2175 106),Z5597,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u106 Z2984 106),Z6572,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z314,Z4370,Z314,Z314⟩,⟨Z1360,(R (R (R Z5287 u39 39) u79 79) u103 103),Z1360,Z1360⟩,⟨(R u109 Z2316 109),Z5714,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6862 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z4619,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u93 Z1531 93),(R (R Z5392 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),Z5861,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3375,Z7311,Z3375,Z3375⟩⟩,⟨⟨Z969,Z5112,Z969,Z969⟩,⟨(R Z1839 u34 34),Z5498,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2720 113),Z6224,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3718,(R (R Z7703 u28 28) u92 92),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4202 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1191,(R Z5225 u79 79),Z1191,Z1191⟩,⟨Z2214,(R (R Z5626 u39 39) u103 103),Z2214,Z2214⟩,⟨Z3012,Z6616,Z3012,Z3012⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4438 u39 39) u103 103),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1405,Z5316,Z1405,Z1405⟩,⟨(R u45 Z2337 45),Z5744,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3209,Z6953,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z712 80),Z4702,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1569 29),Z5425,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2555 113),Z6004,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3462,Z7364,Z3462,Z3462⟩⟩,⟨⟨(R u24 Z995 24),Z5132,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u98 Z1860 98),Z5522,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2778,(R (R Z6358 u28 28) u92 92),Z2778,Z2778⟩,⟨Z3767,(R (R Z7720 u28 28) u92 92),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R Z7786 u64 64),(R u65 Z24 65)⟩,⟨(R u29 Z1056 29),Z5163,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u98 Z1962 98),(R (R Z5551 u39 39) u103 103),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6426,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u65 Z233 65),Z4262,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),(R Z5249 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u12 Z2252 12),Z5662,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3046,Z6694,Z3046,Z3046⟩⟩,⟨⟨(R u106 Z504 106),Z4510,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1487 93),Z5349,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2411 109),(R (R Z5791 u39 39) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3297,(R (R Z7123 u28 28) u92 92),Z3297,Z3297⟩⟩,⟨⟨Z883,(R Z5071 u79 79),Z883,Z883⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5452,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u113 Z2614 113),Z6078,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3566,(R (R Z7519 u28 28) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4130,Z7818,(R u65 Z64 65)⟩,⟨(R u24 Z1111 24),Z5192,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5579,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2947,(R (R Z6516 u28 28) u92 92),Z2947,Z2947⟩⟩,⟨⟨(R u72 Z284 72),Z4334,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1333 u28 28),(R (R (R Z5269 u39 39) u79 79) u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2297 45),Z5693,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3080,(R (R Z6831 u28 28) u92 92),Z3080,Z3080⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4559 u39 39) u103 103),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1503 29),(R (R Z5374 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2481 80),(R (R Z5826 u39 39) u103 103),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3325,(R (R Z7240 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z932,(R (R Z5094 u39 39) u103 103),Z932,Z932⟩,⟨(R (R Z1817 u97 97) u103 103),Z5476,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R Z2675 u120 120),Z6146,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3620,(R (R Z7583 u28 28) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4167,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1151 24),(R Z5211 u79 79),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u106 (R u98 Z2179 98) 106),Z5606,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R u106 Z2988 106),Z6580,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4382,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1380,(R Z5298 u79 79),Z1380,Z1380⟩,⟨(R u109 Z2320 109),Z5720,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6868 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4631 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1535 93),Z5403,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),Z5868,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3432,(R Z7331 u64 64),Z3432,Z3432⟩⟩,⟨⟨Z979,Z5116,Z979,Z979⟩,⟨(R u98 Z1847 98),Z5506,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u56 Z2736 56),(R (R Z6251 u28 28) u92 92),(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3733,(R (R Z7707 u28 28) u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4211 u79 79),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1196 u88 88),(R Z5230 u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2225,(R (R Z5631 u39 39) u103 103),Z2225,Z2225⟩,⟨Z3026,Z6624,Z3026,Z3026⟩⟩,⟨⟨(R u65 Z434 65),Z4447,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1409 u92 92),Z5321,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2357 109),Z5751,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3234 u64 64),Z7002,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4726,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),Z5430,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,Z6014,Z2575,Z2575⟩,⟨Z3488,Z7377,Z3488,Z3488⟩⟩,⟨⟨(R u24 Z1002 24),Z5137,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1871,Z5527,Z1871,Z1871⟩,⟨(R Z2782 u120 120),Z6374,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3794,(R (R Z7724 u28 28) u92 92),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3879,Z7797,(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),(R (R Z5169 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1968 98),Z5557,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6436,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z256,Z4293,Z256,Z256⟩,⟨(R u93 Z1287 93),(R Z5255 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u12 Z2262 12),Z5671,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3050,(R (R Z6753 u28 28) u92 92),Z3050,Z3050⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4522 u39 39) u103 103),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1491 93),Z5354,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2456 u64 64),Z5802,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3306,(R Z7151 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z907,Z5079,Z907,Z907⟩,⟨(R Z1787 u39 39),(R (R Z5456 u39 39) u103 103),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2628,Z6086,Z2628,Z2628⟩,⟨Z3575,Z7533,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4138,(R Z7826 u64 64),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1131,(R Z5196 u79 79),Z1131,Z1131⟩,⟨(R u109 Z2122 109),Z5586,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2970 u42 42),(R (R Z6524 u28 28) u92 92),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u72 Z288 72),Z4349,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1351,(R Z5276 u79 79),Z1351,Z1351⟩,⟨(R u45 Z2303 45),Z5700,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3089,(R (R Z6835 u28 28) u92 92),Z3089,Z3089⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4586,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1507 29),Z5380,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2505 49),(R (R Z5831 u39 39) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,(R (R Z7246 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z941,Z5101,Z941,Z941⟩,⟨Z1825,(R (R Z5482 u39 39) u103 103),Z1825,Z1825⟩,⟨(R Z2679 u120 120),(R Z6166 u64 64),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3649,Z7606,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4182,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1158 24),(R Z5216 u79 79),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2189,Z5614,Z2189,Z2189⟩,⟨(R u106 Z2992 106),Z6594,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u72 Z380 72),Z4410,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1384 u28 28),(R Z5304 u79 79),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2324 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3181 u64 64),(R Z6883 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z671,(R (R Z4647 u39 39) u103 103),Z671,Z671⟩,⟨(R u29 Z1555 29),Z5410,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),Z5978,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3437,(R (R Z7347 u28 28) u92 92),Z3437,Z3437⟩⟩,⟨⟨Z984,Z5122,Z984,Z984⟩,⟨Z1851,Z5510,Z1851,Z1851⟩,⟨(R u56 Z2749 56),Z6264,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3756,(R (R Z7712 u28 28) u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z177,(R (R (R Z4222 u39 39) u79 79) u103 103),Z177,Z177⟩,⟨Z1200,(R Z5235 u79 79),Z1200,Z1200⟩,⟨Z2233,Z5642,Z2233,Z2233⟩,⟨Z3031,Z6640,Z3031,Z3031⟩⟩,⟨⟨Z455,Z4462,Z455,Z455⟩,⟨(R u29 Z1468 29),Z5327,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z5762 u39 39) u103 103),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3243,Z7016,Z3243,Z3243⟩⟩,⟨⟨(R u80 Z819 80),(R Z5057 u79 79),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5434,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2586 49),Z6034,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3498,(R Z7387 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z1018,Z5142,Z1018,Z1018⟩,⟨(R (R Z1920 u97 97) u103 103),Z5533,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2787,Z6384,Z2787,Z2787⟩,⟨Z3842,(R (R Z7730 u28 28) u92 92),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3883,(R Z7802 u64 64),(R u1 Z36 1)⟩,⟨Z1091,Z5180,Z1091,Z1091⟩,⟨Z2041,(R (R Z5563 u39 39) u103 103),Z2041,Z2041⟩,⟨(R u49 Z2895 49),(R (R Z6500 u28 28) u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z268 u8 8),Z4310,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1304,(R Z5259 u79 79),Z1304,Z1304⟩,⟨Z2273,Z5677,Z2273,Z2273⟩,⟨Z3055,Z6770,Z3055,Z3055⟩⟩,⟨⟨(R u12 Z519 12),Z4535,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1495 93),Z5361,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5808,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3314 u120 120),(R (R Z7177 u28 28) u92 92),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z923,Z5085,Z923,Z923⟩,⟨Z1799,Z5464,Z1799,Z1799⟩,⟨Z2652,Z6114,Z2652,Z2652⟩,⟨Z3596,Z7553,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z4146,(R Z7839 u64 64),Z88⟩,⟨(R Z1142 u88 88),(R (R (R Z5200 u39 39) u79 79) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u106 Z2166 106),Z5592,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u106 Z2978 106),(R (R (R Z6530 u28 28) u64 64) u92 92),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z292,Z4363,Z292,Z292⟩,⟨(R Z1356 u92 92),(R Z5282 u79 79),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2312 45),Z5707,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3100 u92 92),Z6850,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u12 Z574 12),Z4611,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1527 93),Z5387,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),Z5854,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,(R Z7271 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z960,Z5106,Z960,Z960⟩,⟨Z1835,(R (R Z5487 u39 39) u103 103),Z1835,Z1835⟩,⟨(R u113 Z2708 113),(R (R Z6192 u28 28) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3675,(R Z7629 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4194 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R Z5221 u79 79),Z1167,Z1167⟩,⟨Z2209,Z5619,Z2209,Z2209⟩,⟨Z3005,Z6606,Z3005,Z3005⟩⟩,⟨⟨(R u72 Z386 72),Z4426,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1401,(R Z5311 u79 79),Z1401,Z1401⟩,⟨Z2329,(R (R Z5731 u39 39) u103 103),Z2329,Z2329⟩,⟨Z3205,Z6946,Z3205,Z3205⟩⟩,⟨⟨(R Z695 u16 16),Z4687,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1565 29),Z5419,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z5996,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3454,(R (R Z7351 u28 28) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z989,Z5127,Z989,Z989⟩,⟨(R u98 Z1856 98),Z5516,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2768,Z6286,Z2768,Z2768⟩,⟨Z3761,(R (R Z7716 u28 28) u92 92),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4242 u79 79),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R (R Z5239 u39 39) u79 79) u103 103),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2238,Z5650,Z2238,Z2238⟩,⟨Z3035,Z6656,Z3035,Z3035⟩⟩,⟨⟨(R u12 Z470 12),Z4470,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1473 29),(R (R Z5332 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,(R (R Z5767 u39 39) u103 103),Z2382,Z2382⟩,⟨Z3259,Z7064,Z3259,Z3259⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5061 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5441,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),Z6050,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3506,(R (R Z7490 u28 28) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5147,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1946 u34 34),Z5539,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6394,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨Z3855,Z7771,Z3855,Z3855⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35862 ok35862)
