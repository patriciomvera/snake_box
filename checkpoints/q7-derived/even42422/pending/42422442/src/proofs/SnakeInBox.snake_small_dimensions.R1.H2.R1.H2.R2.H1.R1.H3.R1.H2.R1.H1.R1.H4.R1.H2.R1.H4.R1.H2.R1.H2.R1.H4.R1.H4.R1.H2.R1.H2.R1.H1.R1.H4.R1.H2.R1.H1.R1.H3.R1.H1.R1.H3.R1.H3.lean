import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s35811 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 11811881008) (lf 57349)) (node (lf 10773132750418740527108) (lf 9371720692151699734552) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575607) (lf 792718755963994124) (lf 12953575607) (lf 12953575607)) (node (lf 15101304989) (lf 1107999867945271376) (lf 15101304989) (lf 15101304989))) (node (node (lf 13356032135) (lf 3375445) (lf 891802892078989348) (lf 13356032135)) (node (lf 15772016811) (lf 7379508371979579588652) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 1130537656821645332) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 8707610875103090622472) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11879440525) (lf 900827138058944536) (lf 8781587028970692018232) (lf 11879440525)) (node (lf 16308936883) (lf 7084369478396991160372) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 792723704772952100) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654017630382) (lf 936825694213242892) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 84023517546404981246148614) (lf 819754099167117364) (lf 1153051262549065832) (lf 84023517546404981246148614)) (node (lf 106115288719513) (lf 123158724870216) (lf 106115288719513) (lf 106115288719513)) (node (lf 65426915254355) (lf 1130538758212337712) (lf 65426915254355) (lf 65426915254355)) (node (lf 16443580601) (lf 936830092259754004) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1204363) (lf 3326247) (lf 108864805060676) (lf 1204363)) (node (lf 10846928735012479320070) (lf 109961363914776) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 869299194305118384) (lf 140747891376140) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140752589668572) (lf 1130533264412213352) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13490004101) (lf 3539291) (lf 936839987864404006) (lf 13490004101)) (node (lf 8707709976289488486564) (lf 7896071249239915102252) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874249) (lf 936833944711200790) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 7674728314962298044424) (lf 16577847527) (lf 16577847527))) (node (node (lf 10109185075051545919507) (lf 810737553593761820) (lf 1062957271447437380) (lf 10109185075051545919507)) (node (lf 103916265447589) (lf 9371846808334429126708) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223437) (lf 1098968479434702884) (lf 6510223437) (lf 6510223437)) (node (lf 1657384043480219696) (lf 108861181181966) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 31337759301653) (lf 1144021519950659638) (lf 31337759301653) (lf 31337759301653)) (node (lf 499755) (lf 107762542403652) (lf 499755) (lf 499755)) (node (lf 135804116066455) (lf 1130538758749208632) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720444884832141422) (lf 6494001593950499291158) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 4630814725) (lf 3277113) (lf 17181491270) (lf 4630814725)) (node (lf 11208532105) (lf 7822203199355556839452) (lf 11208532105) (lf 11208532105)) (node (lf 46734412161093) (lf 936833944174329870) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 140753461534830) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3285391) (lf 8707746005082144538672) (lf 1155085)) (node (lf 97318524510375) (lf 123156845821996) (lf 97318524510375) (lf 97318524510375)) (node (lf 1044949476249731208) (lf 16845668388) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040960235) (lf 1044909887320686600) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840614172431630340) (lf 810742494416699427) (lf 1153035867104346182) (lf 83418980840614172431630340)) (node (lf 65424767508519) (lf 7822338321638029361206) (lf 65424767508519) (lf 65424767508519)) (node (lf 7718215763) (lf 1044926383417786406) (lf 7718215763) (lf 7718215763)) (node (lf 16443547861) (lf 8781532962685419290638) (lf 16443547861) (lf 16443547861))) (node (node (lf 828746454143238280) (lf 13422362691) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466539) (lf 792718755695558664) (lf 1466539) (lf 1466539)) (node (lf 53332287234073) (lf 1107993270875504708) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248821441) (lf 936831191771381782) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 17181769832) (lf 4764803079)) (node (lf 15637815433) (lf 7896125283639350624284) (lf 15637815433) (lf 15637815433)) (node (lf 8412670172895966150788) (lf 1130500273425743892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 8707538817509052563464) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758734477) (lf 3359103) (lf 1107982273275953200) (lf 13758734477)) (node (lf 11879702701) (lf 8265006131814288850990) (lf 11879702701) (lf 11879702701)) (node (lf 100344237589254090412032012) (lf 2056280) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 1153003977374351372) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283269) (lf 1144021519279570988) (lf 8707908152260916215888) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 109964048269376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972254741) (lf 1130511270421233712) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 1153049057485979662) (lf 16577781943) (lf 16577781943))) (node (node (lf 990895282651873420) (lf 14362894422) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559197) (lf 1130534357481406472) (lf 12953559197) (lf 12953559197)) (node (lf 1826971) (lf 1107994370387132486) (lf 1826971) (lf 1826971)) (node (lf 3178765) (lf 130852890460196) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548871) (lf 3522847) (lf 134152230699056) (lf 548871)) (node (lf 12148121765) (lf 9371729699350954491928) (lf 12148121765) (lf 12148121765)) (node (lf 17114325175) (lf 1130512367516958732) (lf 17114325175) (lf 17114325175)) (node (lf 15101321431) (lf 127553751547992) (lf 15101321431) (lf 15101321431))) (node (node (lf 9740205143286557491204) (lf 3408215) (lf 1098968476817227812) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 98967589650476) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453641) (lf 16845553686) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274567) (lf 7305703361494888349704) (lf 7047274567) (lf 7047274567))) (node (node (lf 14027202703) (lf 10939990040) (lf 891820484265033796) (lf 14027202703)) (node (lf 8929043885775664726162) (lf 8264961099116549947444) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436399631) (lf 1130504672546062372) (lf 5436399631) (lf 5436399631)) (node (lf 7449976881) (lf 1153051256375050252) (lf 7449976881) (lf 7449976881))) (node (node (lf 118207768879239) (lf 900827139937992756) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639129) (lf 117661435084876) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003847) (lf 891813891691561016) (lf 65426781003847) (lf 65426781003847)) (node (lf 140753999134904) (lf 91269531746326) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 1597587) (lf 3457325) (lf 129755526299716) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 8265105198911463276568) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231119024) (lf 1130485979371716622) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 843877) (lf 1130537662458789992) (lf 843877) (lf 843877))) (node (node (lf 1253513) (lf 3473761) (lf 1098969576328855590) (lf 1253513)) (node (lf 8707709976289488437388) (lf 7896107278036934131756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 110514274869385) (lf 1044920335768289302) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 8781532959386884407304) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 954852741669879836) (lf 140750642413636) (lf 12013723795)) (node (lf 103915996881045) (lf 9371909858729212428340) (lf 103915996881045) (lf 103915996881045)) (node (lf 794705) (lf 140754334023716) (lf 794705) (lf 794705)) (node (lf 16443662515) (lf 17181032462) (lf 16443662515) (lf 16443662515))) (node (node (lf 48932092846103) (lf 12885426211) (lf 48932092846103) (lf 48932092846103)) (node (lf 1007679) (lf 698134917183275016) (lf 1007679) (lf 1007679)) (node (lf 1108003719927611542) (lf 936856485035114564) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304358953199) (lf 792716003695263766) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 130855843250256) (lf 13221568645)) (node (lf 15637815463) (lf 7822230220953321111580) (lf 15637815463) (lf 15637815463)) (node (lf 97926681115941660810297348) (lf 1062934733740933134) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 140753864188020) (lf 1990891) (lf 1990891))) (node (node (lf 42334217805837) (lf 3195253) (lf 8560181059691454447664) (lf 42334217805837)) (node (lf 131403384938639) (lf 7896017207143898185774) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 16845766704) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 1107960283043397640) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626131) (lf 864785697394393132) (lf 140750776631366) (lf 99516339626131)) (node (lf 93694038668630720082395158) (lf 7896161326730020814902) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430150867) (lf 1071947981182058534) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 8560181040999756775438) (lf 2023543) (lf 2023543))) (node (node (lf 1269907) (lf 954875276826345539) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 882790748243132424) (lf 2056363) (lf 2056363)) (node (lf 761939) (lf 936857584546742342) (lf 761939) (lf 761939)) (node (lf 3195139) (lf 1062931982679998486) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3375437) (lf 17181802604) (lf 2617434119)) (node (lf 1044931881714614408) (lf 116558702215196) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 98531217821732469624815622) (lf 1130511268542185492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 107761266884616) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552966797) (lf 3473791) (lf 1153049059767681072) (lf 112711552966797)) (node (lf 1450159) (lf 109962840309806) (lf 1450159) (lf 1450159)) (node (lf 130305886871749) (lf 15838699628) (lf 130305886871749) (lf 130305886871749)) (node (lf 909415) (lf 127552744914956) (lf 909415) (lf 909415))) (node (node (lf 7822230218758660702340) (lf 900815593925050414) (lf 1153051260938453072) (lf 7822230218758660702340)) (node (lf 1515577) (lf 9371864829330008408128) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 1130517867491098672) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310323415) (lf 101165002326036) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 19193643022) (lf 15033983072) (lf 19193643022) (lf 19193643022)) (node (lf 864795044384964764) (lf 1130538755527983112) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 2056395) (lf 140754334302278) (lf 2056395) (lf 2056395)) (node (lf 3522835) (lf 107763280150566) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 108863999754296) (lf 1138821)) (node (lf 15369412773) (lf 8264961083723387158552) (lf 15369412773) (lf 15369412773)) (node (lf 35738222010417) (lf 1044920335097200652) (lf 35738222010417) (lf 35738222010417)) (node (lf 1585320401323098192) (lf 138004682096728) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1188989885655097348) (lf 3539287) (lf 792724799788285990) (lf 1188989885655097348)) (node (lf 90673421238059478307651620) (lf 7822239236948668891180) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933703852101) (lf 1130494776001740822) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927719) (lf 1153018270757289992) (lf 7449927719) (lf 7449927719))) (node (node (lf 14027202697) (lf 1143997876692082712) (lf 9002902928456405270596) (lf 14027202697)) (node (lf 33538930286629) (lf 7822284277342989189172) (lf 33538930286629) (lf 33538930286629)) (node (lf 7449665551) (lf 1130512369127571492) (lf 7449665551) (lf 7449665551)) (node (lf 7315726417) (lf 6789077437138304417806) (lf 7315726417) (lf 7315726417))) (node (node (lf 819738705199775878) (lf 1144021519816441908) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416622745) (lf 117661971955796) (lf 12416622745) (lf 12416622745)) (node (lf 12617969311018801217558) (lf 138001058037816) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2056315) (lf 108861718052886) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 17181474884) (lf 1409359877)) (node (lf 12282290311) (lf 6420241642551826022428) (lf 12282290311) (lf 12282290311)) (node (lf 581699) (lf 747682759824424974) (lf 581699) (lf 581699)) (node (lf 843843) (lf 1130534364192292972) (lf 843843) (lf 843843))) (node (node (lf 1138699) (lf 3162467) (lf 7231952435987167510576) (lf 1138699)) (node (lf 61026184060943) (lf 9371864818334892130348) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035269) (lf 1130534358420930582) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621353597059760200) (lf 8560181037701221892104) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 15944596496403) (lf 10940022812) (lf 8781713136357328388164) (lf 15944596496403)) (node (lf 9002857885867424759956) (lf 7896071254737473241142) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223433) (lf 882796796832153638) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 6789149494732342476814) (lf 2007157) (lf 2007157))) (node (node (lf 48932092846089) (lf 1144019869408149568) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548467) (lf 1130484879457419272) (lf 1548467) (lf 1548467)) (node (lf 48934106603593) (lf 1044942876092203076) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445881521099734106334) (lf 7674674279463350894614) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 15838576728) (lf 11074183301)) (node (lf 12416589989) (lf 100066027552796) (lf 12416589989) (lf 12416589989)) (node (lf 125908377215173) (lf 1130538755930636302) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 81372987424776) (lf 1990819) (lf 1990819))) (node (node (lf 11610988683) (lf 3252619) (lf 936845485422542896) (lf 11610988683)) (node (lf 8781505959783715651726) (lf 7527091332868290822190) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1679437) (lf 13154345028) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 1153049057083326472) (lf 7315693645) (lf 7315693645))) (node (node (lf 99516339658901) (lf 918828892922937388) (lf 8781713137456840015942) (lf 99516339658901)) (node (lf 101717107859607) (lf 8265105215404137693238) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134419) (lf 1107976778201088038) (lf 14430134419) (lf 14430134419)) (node (lf 13798732086116386390070) (lf 936826793724870670) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1279072873654419468) (lf 13690830915) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4362575925) (lf 936833943771676680) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 1044943975603830854) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 1153051257046138902) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3490125) (lf 17181868148) (lf 10134560903)) (node (lf 1400875) (lf 139648446742556) (lf 1400875) (lf 1400875)) (node (lf 1035945575462789314) (lf 1130517865612050452) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241477) (lf 127552476479496) (lf 15638241477) (lf 15638241477))) (node (node (lf 122891) (lf 139651063988259) (lf 7305793459875714990136) (lf 122891)) (node (lf 12953460909) (lf 9371864819434403758126) (lf 12953460909) (lf 12953460909)) (node (lf 114912724033677) (lf 16846323828) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735147) (lf 1153011673955860492) (lf 8523735147) (lf 8523735147))) (node (node (lf 1677910035) (lf 918841538044854318) (lf 140753058463832) (lf 1677910035)) (node (lf 35737953542169) (lf 117660629778496) (lf 35737953542169) (lf 35737953542169)) (node (lf 134704470204565) (lf 1130531061630828592) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001717) (lf 9932832788) (lf 17249001717) (lf 17249001717))) (node (node (lf 319523) (lf 7084252369413516525592) (lf 319523) (lf 319523)) (node (lf 532543) (lf 698136016963354636) (lf 532543) (lf 532543)) (node (lf 6510321749) (lf 1130531063778312272) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 129753513033766) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 130854232637496) (lf 1138823)) (node (lf 125906229436549) (lf 7527136356769936703512) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702576) (lf 1130534357749841932) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 193520556769360) (lf 138005219033176) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 10268778631) (lf 3391835) (lf 7305793449980110340134) (lf 10268778631)) (node (lf 130304007577765) (lf 9371765739143089799212) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933166948361) (lf 882790749182656534) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 8707691939896383438856) (lf 16040927463) (lf 16040927463))) (node (node (lf 114361021612172) (lf 878296495806578716) (lf 8560226106682844512324) (lf 114361021612172)) (node (lf 64325524299813) (lf 9371810779537410097204) (lf 64325524299813) (lf 64325524299813)) (node (lf 1504262754050555918) (lf 1062939682415673380) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 1657385143260479568) (lf 1153003977508569102) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 963870386017198214) (lf 900827140072210486) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1581241) (lf 123159664394326) (lf 1581241) (lf 1581241)) (node (lf 135804116164807) (lf 1071957876786708536) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089211) (lf 129752439291926) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 129755660517446) (lf 2483134469)) (node (lf 127005875364007) (lf 7527046286976412385308) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 1130504671069667342) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1099009161364930670) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3211625) (lf 7305793455477668479024) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 9371900847131911159852) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044949476249747652) (lf 1130538756467507222) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241481) (lf 936823495189987336) (lf 15638241481) (lf 15638241481))) (node (node (lf 46732801155093) (lf 1144021518205829148) (lf 8560226107782356140102) (lf 46732801155093)) (node (lf 1499191) (lf 7896107283534492270646) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 936839992360697894) (lf 15101206729) (lf 15101206729)) (node (lf 1675403389523623988) (lf 792711605648752654) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 101715094462613) (lf 954873085252239432) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564851) (lf 738675560167014408) (lf 1564851) (lf 1564851)) (node (lf 48934106505241) (lf 1071964473856475204) (lf 48934106505241) (lf 48934106505241)) (node (lf 9408965512754617893054) (lf 1153029266813255702) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1105927) (lf 3178821) (lf 2097240) (lf 1105927)) (node (lf 15637880997) (lf 105563585773596) (lf 15637880997) (lf 15637880997)) (node (lf 8412670172896167502018) (lf 1130493676355878932) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 6124994647185017716744) (lf 7315726437) (lf 7315726437))) (node (node (lf 11610988677) (lf 3449251) (lf 1044931877553242160) (lf 11610988677)) (node (lf 35737416622125) (lf 7379562416274619760686) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162573) (lf 16845946950) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307833233612) (lf 1153055654153191432) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 117110136316053) (lf 1008900885470511148) (lf 1062963868517204048) (lf 117110136316053)) (node (lf 105015642742935) (lf 9371954895824997842998) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972369477) (lf 828759098861748272) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880247) (lf 1071934784022446094) (lf 16577880247) (lf 16577880247))) (node (node (lf 121506572181645) (lf 14227767363) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 1130531058946473992) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 1071965573368102982) (lf 1810587) (lf 1810587)) (node (lf 3178761) (lf 108862657576996) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3440975) (lf 828752497295687716) (lf 11208351879)) (node (lf 11745468587) (lf 8264925065921484406828) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575395639430) (lf 1062934734143586324) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 17180983304) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222795) (lf 810737553325326360) (lf 891813887195267128) (lf 11745222795)) (node (lf 3691405331) (lf 9371909855430677545006) (lf 3691405331) (lf 3691405331)) (node (lf 130305886822541) (lf 2097307) (lf 130305886822541) (lf 130305886822541)) (node (lf 139654017663206) (lf 8781478918390379118604) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 47832447000599) (lf 13087653934) (lf 1108016358136594520) (lf 47832447000599)) (node (lf 12416639157) (lf 112163608428616) (lf 12416639157) (lf 12416639157)) (node (lf 1098995421161226388) (lf 1071953476592713776) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249001657) (lf 17181081620) (lf 17249001657) (lf 17249001657))) (node (node (lf 1368227) (lf 6715389545532692463640) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 10403020812) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 1071971070926241872) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 101166881374256) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 127555160834096) (lf 155653)) (node (lf 10773348927599370608674) (lf 7084333434206809341976) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575599) (lf 828747552983023628) (lf 12953575599) (lf 12953575599)) (node (lf 14832804045) (lf 1130538760359821392) (lf 14832804045) (lf 14832804045))) (node (node (lf 7305658333200028598407) (lf 3391829) (lf 1153030367264423972) (lf 7305658333200028598407)) (node (lf 15771984011) (lf 7527082324569524437036) (lf 15771984011) (lf 15771984011)) (node (lf 40136939708425) (lf 1130538756333289492) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 1153012773199069192) (lf 1892455) (lf 1892455))) (node (node (lf 14026924173) (lf 918817891968114712) (lf 1062950674377670712) (lf 14026924173)) (node (lf 12282388627) (lf 7379517383576880857140) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 1130500274499485732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144045712696983726) (lf 1062926485121859596) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615582834835) (lf 864790095440904244) (lf 1153052362060709992) (lf 100615582834835)) (node (lf 12953526455) (lf 139651399532616) (lf 12953526455) (lf 12953526455)) (node (lf 65426915254343) (lf 140749300785200) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248886969) (lf 1153035863748902932) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1335435) (lf 3162411) (lf 114362363281476) (lf 1335435)) (node (lf 10847144912193109418018) (lf 7896125281440327368728) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 9445602264933595545776) (lf 140754333827084) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564942032) (lf 1071984265065775208) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10268778629) (lf 3318163) (lf 8707800042780114944038) (lf 10268778629)) (node (lf 8707655931444491223180) (lf 8265006130714777223212) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745161) (lf 1130517865746268182) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 882780299661443080) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 864776894858919964) (lf 1071964470836396100) (lf 10134659219)) (node (lf 101716973625493) (lf 112162266251316) (lf 101716973625493) (lf 101716973625493)) (node (lf 663629) (lf 1130537657895387172) (lf 663629) (lf 663629)) (node (lf 7986913395) (lf 114358739402766) (lf 7986913395) (lf 7986913395))) (node (node (lf 48929945346069) (lf 900825483422752832) (lf 48929945346069) (lf 48929945346069)) (node (lf 1007677) (lf 114359612170320) (lf 1007677) (lf 1007677)) (node (lf 1108007568553951430) (lf 140749837656120) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1720444884832141374) (lf 7305658333195195957270) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 13959364688) (lf 9463472261)) (node (lf 15637733541) (lf 95667980976156) (lf 15637733541) (lf 15637733541)) (node (lf 55531042086981) (lf 85221681332238) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 140754334629998) (lf 1990887) (lf 1990887))) (node (node (lf 42333143932939) (lf 3375473) (lf 8781532981377116962864) (lf 42333143932939)) (node (lf 131403519221927) (lf 9371954890327439704108) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663051) (lf 11141341222) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 1062924286098604040) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321931657363) (lf 810742501865848876) (lf 1044943972181147718) (lf 86321931657363)) (node (lf 65424767508503) (lf 7896125297933001785398) (lf 65424767508503) (lf 65424767508503)) (node (lf 5704933395) (lf 1130531060959739942) (lf 5704933395) (lf 5704933395)) (node (lf 16443547829) (lf 1153029266276384782) (lf 16443547829) (lf 16443547829))) (node (node (lf 101165338640520) (lf 13423370312) (lf 101165338640520) (lf 101165338640520)) (node (lf 1466523) (lf 1130500272620437512) (lf 1466523) (lf 1466523)) (node (lf 12691792317210438565960) (lf 1130538759554515012) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141304291655872) (lf 9076734915458884042774) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1543626759) (lf 3260743) (lf 130857722298476) (lf 1543626759)) (node (lf 15637880969) (lf 112160655638556) (lf 15637880969) (lf 15637880969)) (node (lf 1630279) (lf 828747553519894548) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1153003977105915912) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049477) (lf 3383707) (lf 140749300236336) (lf 95118293049477)) (node (lf 106114751783085) (lf 105564793733166) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947084) (lf 15570526312) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307430383788) (lf 90169349013516) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 6641530511650192507012) (lf 819750800632234030) (lf 8781695128555888640080) (lf 6641530511650192507012)) (node (lf 9076626847213796245654) (lf 7896125303430559924288) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327403610133) (lf 891809493645049904) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577650871) (lf 82473304375316) (lf 16577650871) (lf 16577650871))) (node (node (lf 8117414155484147122316) (lf 1144031961552699459) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 1098963530357309448) (lf 12685058221) (lf 12685058221)) (node (lf 1728715) (lf 1107994368239648838) (lf 1728715) (lf 1728715)) (node (lf 3195149) (lf 135250937036836) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 135251742343216) (lf 155659)) (node (lf 11611185285) (lf 8264952076524132401176) (lf 11611185285) (lf 11611185285)) (node (lf 17114325167) (lf 936833944040112140) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 138004279394392) (lf 17114603743) (lf 17114603743))) (node (node (lf 1188989884648439812) (lf 3424599) (lf 1107975676206186532) (lf 1188989884648439812)) (node (lf 59926672416805) (lf 9371756731943835041836) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745223) (lf 738675561106538518) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 7674638242969750470664) (lf 7047274535) (lf 7047274535))) (node (node (lf 11879424137) (lf 10201096216) (lf 8560181070686570725444) (lf 11879424137)) (node (lf 1482805) (lf 100067638165556) (lf 1482805) (lf 1482805)) (node (lf 7449747471) (lf 882795697320525860) (lf 7449747471) (lf 7449747471)) (node (lf 7449944145) (lf 1153055654421626892) (lf 7449944145) (lf 7449944145))) (node (node (lf 118209782161559) (lf 954862087988478004) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526453) (lf 123158993305676) (lf 12953526453) (lf 12953526453)) (node (lf 65426781003799) (lf 1130512370469748792) (lf 65426781003799) (lf 65426781003799)) (node (lf 135256306679992) (lf 96767089967126) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 130855037943876) (lf 7158066364012550996100)) (node (lf 12282355879) (lf 117657945423896) (lf 12282355879) (lf 12282355879)) (node (lf 1153027620096901296) (lf 10403037198) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 942181) (lf 1108013062084804712) (lf 942181) (lf 942181))) (node (node (lf 13490135177) (lf 3490145) (lf 1107976775717814310) (lf 13490135177)) (node (lf 1433647) (lf 109962706092076) (lf 1433647) (lf 1433647)) (node (lf 128107132035271) (lf 1130531059885998102) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 1153029265873731592) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 954870333855924252) (lf 8707908145663846449220) (lf 14161207443)) (node (lf 134702322458773) (lf 123157382692916) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395977) (lf 792724804284579878) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 738668410120208398) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759285257) (lf 12886237248) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 698136016694919176) (lf 417835) (lf 417835)) (node (lf 1108007568553853078) (lf 1130517868833275972) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304358887647) (lf 9076590800270807924758) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 135253889826896) (lf 10000375941)) (node (lf 12416508041) (lf 98966515908636) (lf 12416508041) (lf 12416508041)) (node (lf 97926681115943859833552900) (lf 1071941932995690510) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 140754334679156) (lf 1925315) (lf 1925315))) (node (node (lf 9887652997285959254020) (lf 3277173) (lf 8781541988576371720240) (lf 9887652997285959254020)) (node (lf 7010555477762724118670) (lf 98967723868206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980235) (lf 12349300792) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 140746615881736) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108525670547) (lf 900814494413422636) (lf 8707908146763358076998) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 8265096208204882935862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309199059) (lf 1130534359494672422) (lf 16309199059) (lf 16309199059)) (node (lf 69826975260759) (lf 8781541969884674048014) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1269899) (lf 954875284275494988) (lf 1269899) (lf 1269899)) (node (lf 2056347) (lf 1130511267736879112) (lf 2056347) (lf 2056347)) (node (lf 761931) (lf 1130517868967493702) (lf 761931) (lf 761931)) (node (lf 3219847) (lf 1071939182068957206) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3391821) (lf 135255903092846) (lf 4764917767)) (node (lf 1044936279761125512) (lf 117658213859356) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 127008023060679) (lf 891797948303196180) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 108860778528776) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980775231620) (lf 3506559) (lf 8781713125362212110384) (lf 7527046286980775231620)) (node (lf 12953460911) (lf 9371846805035894243374) (lf 12953460911) (lf 12953460911)) (node (lf 130305886871693) (lf 16846258284) (lf 130305886871693) (lf 130305886871693)) (node (lf 1040495) (lf 129751768203276) (lf 1040495) (lf 1040495))) (node (node (lf 7822230220957683957892) (lf 900815587818102830) (lf 1153055658985029712) (lf 7822230220957683957892)) (node (lf 35737953558581) (lf 7896161332227578953792) (lf 35737953558581) (lf 35737953558581)) (node (lf 117112149942421) (lf 96767425839152) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310323383) (lf 107762072190996) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 157234323701774) (lf 17046986878) (lf 157234323701774) (lf 157234323701774)) (node (lf 1564735) (lf 140747891343368) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 114359611883600) (lf 1663131) (lf 1663131)) (node (lf 3277077) (lf 114360350015526) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 114361557975096) (lf 1204357)) (node (lf 15369281669) (lf 100065759117336) (lf 15369281669) (lf 15369281669)) (node (lf 11806208975238779568176) (lf 1062934733606715404) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401323098192) (lf 134150821412952) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 10268778631) (lf 3277145) (lf 8560081975002093977638) (lf 10268778631)) (node (lf 90673421238059478307651596) (lf 7896026213243641315372) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874309) (lf 792718756635082774) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 7305739390291907379208) (lf 7986798663) (lf 7986798663))) (node (node (lf 96766553849992) (lf 1144021517937393688) (lf 9076689904751377694788) (lf 96766553849992)) (node (lf 31339638464533) (lf 7896071253637961613364) (lf 31339638464533) (lf 31339638464533)) (node (lf 1504262754050588742) (lf 90170356072484) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 7315726385) (lf 7305586271203111387150) (lf 7315726385) (lf 7315726385))) (node (node (lf 963853893275631750) (lf 864791194952532022) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515701) (lf 9371909876321398472788) (lf 1515701) (lf 1515701)) (node (lf 12618104419557713788950) (lf 1130531062167699512) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1040507) (lf 114359276273686) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483101701) (lf 3522863) (lf 114362497499206) (lf 2483101701)) (node (lf 15503646887) (lf 6641602571436743295004) (lf 15503646887) (lf 15503646887)) (node (lf 614467) (lf 1130494775464869902) (lf 614467) (lf 614467)) (node (lf 942187) (lf 1099008061853302892) (lf 942187) (lf 942187))) (node (node (lf 1006739467) (lf 3195235) (lf 7305739412282139934768) (lf 1006739467)) (node (lf 25841409253391) (lf 7896161321232462676012) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455598217) (lf 1098963531296833558) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 8707754990291166740488) (lf 15638257865) (lf 15638257865))) (node (node (lf 29139004465171) (lf 10469531676) (lf 1153052359644790852) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 8265006136212335362102) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556937) (lf 1130511269750145062) (lf 123709085556937) (lf 123709085556937)) (node (lf 1675403390463279156) (lf 747675609374965774) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 10330573011789929414664) (lf 1144019866924638272) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548459) (lf 1130485978969063432) (lf 1548459) (lf 1548459)) (node (lf 48934106603545) (lf 1130531062973005892) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445881521099734106302) (lf 828744800714293270) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 15972810840) (lf 13221666949)) (node (lf 11879620745) (lf 9371765730346996776988) (lf 11879620745) (lf 11879620745)) (node (lf 117111478853765) (lf 140747891392526) (lf 117111478853765) (lf 117111478853765)) (node (lf 1597603) (lf 666607517547266056) (lf 1597603) (lf 1597603))) (node (node (lf 13758472331) (lf 3277175) (lf 8560226095687728234544) (lf 13758472331)) (node (lf 8781505959783715618958) (lf 7896026214343152943150) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 42336231399437) (lf 16845930564) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 9003074032256896827400) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108525703317) (lf 918841537910636588) (lf 1153052359779008582) (lf 117108525703317)) (node (lf 135802102669479) (lf 117659958689846) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309182611) (lf 1130538757541249062) (lf 16309182611) (lf 16309182611)) (node (lf 13798700558169410289718) (lf 8560226076996030562318) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1279072875734867988) (lf 13691805772) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 4362575917) (lf 1130517864806744072) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 1130531063107223622) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 1153052356557783062) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208302727) (lf 3539277) (lf 17181884534) (lf 11208302727)) (node (lf 3154485291) (lf 7084333445201925619756) (lf 3154485291) (lf 3154485291)) (node (lf 963880284776317062) (lf 85222083985428) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241445) (lf 129751499767816) (lf 15638241445) (lf 15638241445))) (node (node (lf 3154239499) (lf 734172511369134104) (lf 882806687940509752) (lf 3154239499)) (node (lf 1581233) (lf 116559910174766) (lf 1581233) (lf 1581233)) (node (lf 130306960662733) (lf 16510050422) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523735087) (lf 1153012773467504652) (lf 8523735087) (lf 8523735087))) (node (node (lf 1677910023) (lf 11677319203) (lf 1071986461069115480) (lf 1677910023)) (node (lf 1405154423445291032) (lf 9371909865326282195008) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1098999269653364932) (lf 1062946279485440048) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577896681) (lf 129752305074196) (lf 16577896681) (lf 16577896681))) (node (node (lf 352291) (lf 85772107743256) (lf 352291) (lf 352291)) (node (lf 8523358271) (lf 698139315498287116) (lf 8523358271) (lf 8523358271)) (node (lf 6510321741) (lf 1062963871671484496) (lf 6510321741) (lf 6510321741)) (node (lf 3522841) (lf 130853024677926) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 134152767569976) (lf 1204359)) (node (lf 8412526040113556504708) (lf 7822284261949826400280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047669808) (lf 1098963530625744908) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345490641) (lf 17181139032) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 110511187370119) (lf 3440987) (lf 882796792335859750) (lf 110511187370119)) (node (lf 130304812884133) (lf 7379562415175108132908) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259970569) (lf 1130511268676403222) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 8781478916191355863048) (lf 16577798375) (lf 16577798375))) (node (node (lf 114361021612168) (lf 783715955829489692) (lf 8707800059272789360708) (lf 114361021612168)) (node (lf 64324987297813) (lf 7822320306140008218676) (lf 64324987297813) (lf 64324987297813)) (node (lf 1504262753647902734) (lf 1130533259848810532) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 1657385143260479536) (lf 90169483231246) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 963870385950048390) (lf 12215148598) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526425) (lf 139652339056726) (lf 12953526425) (lf 12953526425)) (node (lf 118211661586583) (lf 1130534360702631992) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056435) (lf 130851950936086) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 130855172161606) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 94568469331996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 882790748645785614) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1130537662861443182) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3260777) (lf 7674728336952530599984) (lf 13624270987)) (node (lf 91277957880799342247591950) (lf 8265105209906579554348) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 936859236700815496) (lf 140747891458070) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1908965) (lf 8560226073697495678984) (lf 1908965) (lf 1908965))) (node (node (lf 29139004465157) (lf 783720896249823267) (lf 8707800060372300988486) (lf 29139004465157)) (node (lf 31339772796967) (lf 8265042165009354391606) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159329734856) (lf 1130517866820010022) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662549) (lf 8560081961807954444302) (lf 16443662549) (lf 16443662549))) (node (node (lf 828746454143238280) (lf 963880277192015939) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564843) (lf 1130493675550572552) (lf 1564843) (lf 1564843)) (node (lf 53332287332425) (lf 1130534361507938372) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249067233) (lf 7674737329858134196246) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 129757942218856) (lf 1006706695)) (node (lf 15637717129) (lf 7896107269240841109532) (lf 15637717129) (lf 15637717129)) (node (lf 7822338331541218279556) (lf 747682760227078164) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 7305586267904576503816) (lf 7852597349) (lf 7852597349))) (node (node (lf 13758472325) (lf 3187075) (lf 1062946276331159600) (lf 13758472325)) (node (lf 3288719405) (lf 7527136368864564609070) (lf 3288719405) (lf 3288719405)) (node (lf 51132458639373) (lf 13959913552) (lf 51132458639373) (lf 51132458639373)) (node (lf 130307833233580) (lf 639588118806249484) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 99516339626117) (lf 11544059948) (lf 1098992666073038928) (lf 99516339626117)) (node (lf 135801968320663) (lf 139650191573046) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972369429) (lf 828759096714264624) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114783959) (lf 1107963581578280974) (lf 17114783959) (lf 17114783959))) (node (node (lf 846763051944411276) (lf 14228676692) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094009373) (lf 1062934733338279944) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 1130534361642156102) (lf 1827027) (lf 1827027)) (node (lf 3211529) (lf 114360215797796) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 7305793448880598712356) (lf 13355835527)) (node (lf 11611234443) (lf 95669054717996) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 1130533258775068692) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 8707601867903835865096) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222791) (lf 819744752580083736) (lf 8781541992974418231352) (lf 11745222791)) (node (lf 92487031301390908245950482) (lf 123156980039726) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854109071898132676) (lf 2097403) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144045712696983726) (lf 882782498684698636) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3691175955) (lf 1144009973803499566) (lf 140753461166168) (lf 3691175955)) (node (lf 101717107974297) (lf 116561655005256) (lf 101717107974297) (lf 101717107974297)) (node (lf 9003002017000365523092) (lf 1130534360165761072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577798329) (lf 6789194534027151147028) (lf 16577798329) (lf 16577798329))) (node (node (lf 1400995) (lf 7084324427007554584600) (lf 1400995) (lf 1400995)) (node (lf 516143) (lf 738675560435449868) (lf 516143) (lf 516143)) (node (lf 6241755165) (lf 1130534362313244752) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 107763951239216) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90119) (lf 3473695) (lf 129754184122416) (lf 90119)) (node (lf 10773348923200854310916) (lf 8264925054926368129048) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114341567) (lf 882790748511567884) (lf 17114341567) (lf 17114341567)) (node (lf 14832803997) (lf 140751448268880) (lf 14832803997) (lf 14832803997))) (node (node (lf 1122313) (lf 3424597) (lf 1062939679261392932) (lf 1122313)) (node (lf 1417261) (lf 7822230229749414133804) (lf 1417261) (lf 1417261)) (node (lf 48933703852103) (lf 140747891441684) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449944167) (lf 6789194527430081380360) (lf 7449944167) (lf 7449944167))) (node (node (lf 11879440521) (lf 918841536568459288) (lf 1071957873766629432) (lf 11879440521)) (node (lf 16308953267) (lf 7527091336166825705524) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 828752501791981604) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976937) (lf 140746884317196) (lf 7449976937) (lf 7449976937))) (node (node (lf 118207768879251) (lf 900818892459933748) (lf 1153052362329145452) (lf 118207768879251)) (node (lf 12416639129) (lf 7896161338824648720460) (lf 12416639129) (lf 12416639129)) (node (lf 48934106488855) (lf 882806692436803640) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753999134952) (lf 140747421188116) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1597579) (lf 3375405) (lf 13154058308) (lf 1597579)) (node (lf 10847144907794593103878) (lf 112160387203096) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620231151800) (lf 698139315632504846) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668560) (lf 1130534363923857512) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 110511187370117) (lf 3375457) (lf 1153035864956862502) (lf 110511187370117)) (node (lf 8707709976289488486540) (lf 105564659515436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455614661) (lf 85222218203158) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 8560172030501967134728) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 900805692213452828) (lf 1098986069003272260) (lf 12013707411)) (node (lf 134702591025317) (lf 116560312827956) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223433) (lf 1130538757407031332) (lf 6510223433) (lf 6510223433)) (node (lf 16577896691) (lf 9530179598) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301641) (lf 900827140743299136) (lf 31337759301641) (lf 31337759301641)) (node (lf 516147) (lf 129752774959212) (lf 516147) (lf 516147)) (node (lf 999917328870719638) (lf 891820488761327684) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1720444884832075838) (lf 6789194535126662774806) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 127557308317776) (lf 10000343173)) (node (lf 12416589991) (lf 9371729701549977747484) (lf 12416589991) (lf 12416589991)) (node (lf 97926681115943860034904130) (lf 137998239465486) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892547) (lf 1108019659154571380) (lf 1892547) (lf 1892547))) (node (node (lf 24740957888517) (lf 3457393) (lf 1153029268558086192) (lf 24740957888517)) (node (lf 131403519221903) (lf 139649520484396) (lf 131403519221903) (lf 131403519221903)) (node (lf 630859) (lf 16845684774) (lf 630859) (lf 630859)) (node (lf 15906726059) (lf 1071931485487562760) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516071190675) (lf 819749693805658147) (lf 1062958370959065158) (lf 99516071190675)) (node (lf 65424633258007) (lf 112162400469046) (lf 65424633258007) (lf 65424633258007)) (node (lf 7718232147) (lf 1062940781927301158) (lf 7718232147) (lf 7718232147)) (node (lf 16443416757) (lf 7674737325460087685134) (lf 16443416757) (lf 16443416757))) (node (node (lf 101165338624136) (lf 1144024264971190339) (lf 101165338624136) (lf 101165338624136)) (node (lf 2056371) (lf 828747552714588168) (lf 2056371) (lf 2056371)) (node (lf 12691760790363645214744) (lf 140750642962500) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162371) (lf 1153035863883120662) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3293511) (lf 134156257230956) (lf 2617368583)) (node (lf 828759099600830600) (lf 9371864809538799108124) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5839069255) (lf 1130504671472320532) (lf 5839069255) (lf 5839069255)) (node (lf 7315693605) (lf 96766150443016) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093893) (lf 3408255) (lf 8707908134668730171440) (lf 112710479093893)) (node (lf 11879702701) (lf 9371810776238875213870) (lf 11879702701) (lf 11879702701)) (node (lf 114912724082885) (lf 16846225512) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 96766418878476) (lf 1957999) (lf 1957999))) (node (node (lf 7822122132367603810436) (lf 864786796906020910) (lf 8781713142954398154832) (lf 7822122132367603810436)) (node (lf 9076653869361651826838) (lf 8265060184905422045248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 1130512369932877872) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310421719) (lf 6493929535256949604372) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 19193315342) (lf 15033720928) (lf 19193315342) (lf 19193315342)) (node (lf 12685058205) (lf 1130537656016338952) (lf 12685058205) (lf 12685058205)) (node (lf 2056403) (lf 1130538759688732742) (lf 2056403) (lf 2056403)) (node (lf 3244301) (lf 17181212708) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 17181311024) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 98966247473176) (lf 15369347237) (lf 15369347237)) (node (lf 1144019871287656622) (lf 85221547114508) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 17114587351) (lf 138004547862616) (lf 17114587351) (lf 17114587351))) (node (node (lf 9740205143286557491204) (lf 3473751) (lf 140748494929956) (lf 9740205143286557491204)) (node (lf 59926672416781) (lf 7084369473998944649260) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166964745) (lf 1130493676490096662) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986864231) (lf 792708307113869320) (lf 7986864231) (lf 7986864231))) (node (node (lf 14026907785) (lf 13087473688) (lf 8707755023276515573828) (lf 14026907785)) (node (lf 31339638579237) (lf 9371765743541136310324) (lf 31339638579237) (lf 31339638579237)) (node (lf 5033746447) (lf 1130511269615927332) (lf 5033746447) (lf 5033746447)) (node (lf 7449944113) (lf 82472901722126) (lf 7449944113) (lf 7449944113))) (node (node (lf 118209782145171) (lf 12080930868) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288703129) (lf 139651667968076) (lf 106115288703129) (lf 106115288703129)) (node (lf 65426780905495) (lf 1130517868027969592) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753999036600) (lf 101165136543766) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 1089541) (lf 3408175) (lf 134153572876356) (lf 1089541)) (node (lf 11745419399) (lf 123155503644696) (lf 11745419399) (lf 11745419399)) (node (lf 1597507) (lf 738675560569667598) (lf 1597507) (lf 1597507)) (node (lf 827427) (lf 1130538761970434152) (lf 827427) (lf 827427))) (node (node (lf 1646729) (lf 3514795) (lf 140748629147686) (lf 1646729)) (node (lf 26941189316623) (lf 7822338316140471222316) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614601) (lf 1130533258909286422) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 7674737322161552801800) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7748434236364146507923) (lf 963856087936163868) (lf 8781695121958818873412) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 139650057355316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436448841) (lf 1130500274633703462) (lf 5436448841) (lf 5436448841)) (node (lf 16577880243) (lf 8560027918612425900046) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945329673) (lf 12885450816) (lf 48929945329673) (lf 48929945329673)) (node (lf 11585104751533025017898) (lf 1130481580922486792) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 9076798001593970114710) (lf 107762542116932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358887615) (lf 1153018271696814102) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 17181573200) (lf 11074117765)) (node (lf 15637880999) (lf 9371756723147742019612) (lf 15637880999) (lf 15637880999)) (node (lf 117111747322053) (lf 1130534357884059662) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 1152998479547695112) (lf 1925283) (lf 1925283))) (node (node (lf 9887797121270128132100) (lf 3162487) (lf 9076689893756261417008) (lf 9887797121270128132100)) (node (lf 8781505959783715651750) (lf 7084369475098456277038) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772246155) (lf 16845832248) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 8707908112678497615880) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283283) (lf 900814488306475052) (lf 8781695123058330501190) (lf 117110136283283)) (node (lf 93696104730988573316399126) (lf 116560447045686) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14295916691) (lf 1098969578946330662) (lf 14295916691) (lf 14295916691)) (node (lf 69826975031351) (lf 9076689875064563744782) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286173) (lf 963882476215304259) (lf 1286173) (lf 1286173)) (node (lf 9224227824150015983770) (lf 891797947497889800) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 680011) (lf 108862053744710) (lf 680011) (lf 680011)) (node (lf 3260675) (lf 140747555405846) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4765048839) (lf 3440973) (lf 17181818990) (lf 4765048839)) (node (lf 1044936280432230536) (lf 9371909845535072895004) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 118210990497927) (lf 1130512368053829652) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906709733) (lf 114358336749576) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 3539327) (lf 1153051258790969392) (lf 1171471)) (node (lf 12953460909) (lf 7822338317239982850094) (lf 12953460909) (lf 12953460909)) (node (lf 121510062301381) (lf 15973179502) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 135249326424076) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230220957885309060) (lf 900827139535339566) (lf 1062977062656868440) (lf 7822230220957885309060)) (node (lf 31339772813337) (lf 116561118134336) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704470319253) (lf 138000521166896) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204310192311) (lf 108861583835156) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1335331) (lf 17046683715) (lf 1335331) (lf 1335331)) (node (lf 4362592311) (lf 140746616168456) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956932425629850) (lf 138002668650576) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162391) (lf 11140792358) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 12348751928) (lf 1335429)) (node (lf 99517413499013) (lf 9371765728147973521432) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238779568176) (lf 1130533258238197772) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 193520556802136) (lf 138005084799064) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 1122439) (lf 3293529) (lf 9076590809066900946982) (lf 1122439)) (node (lf 130303739125925) (lf 8264961094718503436332) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120437257) (lf 1130500273559961622) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 7674674271766769500168) (lf 7986798631) (lf 7986798631))) (node (node (lf 114358739894408) (lf 774708756574732316) (lf 1153030369411907652) (lf 114358739894408)) (node (lf 64325255864357) (lf 8265006135112823734324) (lf 64325255864357) (lf 64325255864357)) (node (lf 1504246260973486094) (lf 137999715860516) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7315529777) (lf 675618015336906766) (lf 7315529777) (lf 7315529777))) (node (node (lf 963870386017198226) (lf 900819991971561526) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416622745) (lf 123159530176596) (lf 12416622745) (lf 12416622745)) (node (lf 12618104419557713690646) (lf 1062950675384467512) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1007731) (lf 10067050518) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4630585349) (lf 3277107) (lf 13288276038) (lf 4630585349)) (node (lf 15503515783) (lf 6715389547731715719196) (lf 15503515783) (lf 15503515783)) (node (lf 680003) (lf 792718756098211854) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 1130537662727225452) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3309923) (lf 828759094365454384) (lf 9597722763)) (node (lf 34637770711055) (lf 8265096202707324796972) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595131529) (lf 1130537656955863062) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908967) (lf 8781541966586139164680) (lf 1908967) (lf 1908967))) (node (node (lf 29139004497941) (lf 13087506460) (lf 1153055658179723332) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 105565330604086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432137) (lf 891803996086911014) (lf 14027432137) (lf 14027432137)) (node (lf 1675403390463148084) (lf 9076545759876487626766) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 10330573028832560988180) (lf 918844280247222339) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548443) (lf 10402988040) (lf 1548443) (lf 1548443)) (node (lf 53332287348809) (lf 1062957274601717828) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445881521099733975230) (lf 8707691947592964833302) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 16375513176) (lf 13221798021)) (node (lf 15637815461) (lf 7822284264148849655836) (lf 15637815461) (lf 15637815461)) (node (lf 125908377247941) (lf 140754333843470) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 1153002877594271752) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049483) (lf 3309943) (lf 8707800048277673082928) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 100067235512366) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 13288824902) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 1153051256106614792) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516071190661) (lf 954870334929666092) (lf 1153055658313941062) (lf 99516071190661)) (node (lf 135802102669463) (lf 9371909859828724056118) (lf 135802102669463) (lf 135802102669463)) (node (lf 8929188018558074372242) (lf 140748629696550) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783987) (lf 1044913185855569934) (lf 17114783987) (lf 17114783987))) (node (node (lf 1279072875734867980) (lf 1144026463994478659) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 4362575901) (lf 85221278679048) (lf 4362575901) (lf 4362575901)) (node (lf 1810635) (lf 1062958374113345606) (lf 1810635) (lf 1810635)) (node (lf 3482023) (lf 96768029491236) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 747687704002871332) (lf 13355786375)) (node (lf 7181017131) (lf 7379481350381815316524) (lf 7181017131) (lf 7181017131)) (node (lf 1035937878814244998) (lf 137998642118676) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443613413) (lf 130851011411976) (lf 16443613413) (lf 16443613413))) (node (node (lf 122887) (lf 774708756306296856) (lf 8707746009480191049784) (lf 122887)) (node (lf 1466419) (lf 9371900848231422787630) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 16509788278) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773485231) (lf 8560081960708442816524) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3691192343) (lf 11678277678) (lf 1099008059235991640) (lf 3691192343)) (node (lf 1405158271937314840) (lf 123158187999296) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 990909030104334484) (lf 1130533260654116912) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577896633) (lf 130851816718356) (lf 16577896633) (lf 16577896633))) (node (node (lf 417827) (lf 9371648634557661675544) (lf 417827) (lf 417827)) (node (lf 4228309039) (lf 1130484879725854732) (lf 4228309039) (lf 4228309039)) (node (lf 6510321693) (lf 1062963869524000848) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 135251071254566) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 135252279214136) (lf 1335431)) (node (lf 1368103) (lf 8265006119719660945432) (lf 1368103) (lf 1368103)) (node (lf 1441187618913452080) (lf 1130537656284774412) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 141302345474257) (lf 17181925464) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10268778629) (lf 3473755) (lf 1153029267886997542) (lf 10268778629)) (node (lf 130303739076749) (lf 7527136367765052981292) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333810761) (lf 891797948437413910) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257863) (lf 1153022668803866632) (lf 15638257863) (lf 15638257863))) (node (node (lf 114361021595784) (lf 783712101566103580) (lf 1153035866970128452) (lf 114361021595784)) (node (lf 101716973740197) (lf 7896107282434980642868) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 1071946881670430756) (lf 1712209) (lf 1712209)) (node (lf 1657385143260282928) (lf 96766553096206) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1253401) (lf 12214362166) (lf 1253401) (lf 1253401)) (node (lf 1515673) (lf 139653010145376) (lf 1515673) (lf 1515673)) (node (lf 135804653068487) (lf 1130537659237564472) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 135249997512726) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483200005) (lf 3178809) (lf 134153707094086) (lf 2483200005)) (node (lf 11879637157) (lf 9371720694350722990108) (lf 11879637157) (lf 11879637157)) (node (lf 1728707) (lf 1130511268139532302) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1108016360619688046) (lf 1876163) (lf 1876163))) (node (node (lf 13624500363) (lf 3309929) (lf 882802289893998640) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 117659287601196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044945627757707400) (lf 140754333909014) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1908937) (lf 8707800026287440527368) (lf 1908937) (lf 1908937))) (node (node (lf 46731190509573) (lf 783720904101576748) (lf 8781587036667273412678) (lf 46731190509573)) (node (lf 34638441930791) (lf 109963377180726) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728595) (lf 91269867700262) (lf 1728595) (lf 1728595)) (node (lf 16443662517) (lf 9076626824669780443150) (lf 16443662517) (lf 16443662517))) (node (node (lf 84122707067016) (lf 963880284506996808) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564827) (lf 747682759421771784) (lf 1564827) (lf 1564827)) (node (lf 53332287332377) (lf 1098986071620747332) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249067201) (lf 891795195497594902) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 130857453863016) (lf 1543577607)) (node (lf 12416589961) (lf 109961632350236) (lf 12416589961) (lf 12416589961)) (node (lf 8412634141899923931268) (lf 1130494775867523092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 7674521149379438624776) (lf 7047258181) (lf 7047258181))) (node (node (lf 11611119757) (lf 3219847) (lf 1071953475720118320) (lf 11611119757)) (node (lf 4362477615) (lf 7822284274044454305838) (lf 4362477615) (lf 4362477615)) (node (lf 59928551661581) (lf 1269848) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 1152999579327774732) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108525670533) (lf 11543273516) (lf 1107999865461997648) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 7527172407557188288576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135158341) (lf 1130504673351368752) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114783927) (lf 140747018534926) (lf 17114783927) (lf 17114783927))) (node (node (lf 990878240020267148) (lf 14362632278) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559221) (lf 1130533257969762312) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 1098987171132375110) (lf 1827019) (lf 1827019)) (node (lf 3293449) (lf 11006574628) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3490127) (lf 882795692824231972) (lf 11208417415)) (node (lf 15772000427) (lf 9371729710346070769708) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453701) (lf 1071941933398343700) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 1153011673687425032) (lf 16443547813) (lf 16443547813))) (node (node (lf 95667109314694) (lf 864780748853870616) (lf 936849883469054008) (lf 95667109314694)) (node (lf 12282405043) (lf 9371954891426951331886) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 747687708499165220) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407344877742) (lf 8707745985290935238668) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5838659603) (lf 1144021519413788718) (lf 140753863868504) (lf 5838659603)) (node (lf 12416639157) (lf 117661166649416) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269653250196) (lf 1130537658700693552) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248985321) (lf 792714904183635988) (lf 17248985321) (lf 17248985321))) (node (node (lf 1466531) (lf 8264916047727113371672) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 747682759690207244) (lf 8523341871) (lf 8523341871)) (node (lf 15101305045) (lf 1098992668690514000) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 108863462883376) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155655) (lf 3490079) (lf 130853695766576) (lf 155655)) (node (lf 10773348927598900822020) (lf 95667712540696) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292335) (lf 891797947766325260) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 140754334384208) (lf 14832738461) (lf 14832738461))) (node (node (lf 1188963496369373188) (lf 3359063) (lf 1071946878650351652) (lf 1188963496369373188)) (node (lf 59926403964941) (lf 7896017206044386557996) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874311) (lf 140754333892628) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986815079) (lf 7231916385199915925512) (lf 7986815079) (lf 7986815079))) (node (node (lf 14026924169) (lf 954852741401444376) (lf 7674737355146901635140) (lf 14026924169)) (node (lf 16308920467) (lf 7896026217641687826484) (lf 16308920467) (lf 16308920467)) (node (lf 7449747527) (lf 828752499644497956) (lf 7449747527) (lf 7449747527)) (node (lf 7449976913) (lf 8781695091172493295628) (lf 7449976913) (lf 7449976913))) (node (node (lf 100615582834823) (lf 900818886352986164) (lf 100615582834823) (lf 100615582834823)) (node (lf 1515703) (lf 116561923440716) (lf 1515703) (lf 1515703)) (node (lf 65426915254295) (lf 1130511270958104632) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153056760913526968) (lf 1153055654958497812) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1335443) (lf 3391789) (lf 127556503011396) (lf 1335443)) (node (lf 10847144912192639614982) (lf 116558433779736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1153027620231151792) (lf 698140415144149006) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589652176) (lf 1099005862830047336) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 13490004101) (lf 3408225) (lf 1062940778773020710) (lf 13490004101)) (node (lf 8707709974640019669132) (lf 7527172396562072010796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147973) (lf 137998776336406) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 8707745983091911983112) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 918820090991370268) (lf 1107993268392230980) (lf 14161191059)) (node (lf 134702591025301) (lf 117659824472116) (lf 134702591025301) (lf 134702591025301)) (node (lf 663625) (lf 140748495478820) (lf 663625) (lf 663625)) (node (lf 16443662547) (lf 135249460641806) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945346057) (lf 954868679756505152) (lf 48929945346057) (lf 48929945346057)) (node (lf 516139) (lf 130852286586990) (lf 516139) (lf 516139)) (node (lf 1108007568553951382) (lf 1130512371275055172) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14093884496544902529086) (lf 7305703369191469744150) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11074084997) (lf 3473723) (lf 129756331606096) (lf 11074084997)) (node (lf 11879637129) (lf 7527082315773431414812) (lf 11879637129) (lf 11879637129)) (node (lf 97926681079912863791333380) (lf 1044920335231418382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 1130538762775740532) (lf 1892515) (lf 1892515))) (node (node (lf 42333143932933) (lf 3482023) (lf 891809489148756016) (lf 42333143932933)) (node (lf 131404458746023) (lf 7822230230848925761582) (lf 131404458746023) (lf 131404458746023)) (node (lf 876619) (lf 11812429872) (lf 876619) (lf 876619)) (node (lf 16040943819) (lf 1098953083654438920) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235091) (lf 819749701120606252) (lf 1071965570348023878) (lf 117108257235091)) (node (lf 65424633159703) (lf 9371864823832450269238) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151123) (lf 1130533259983028262) (lf 5839151123) (lf 5839151123)) (node (lf 1103514964915290292) (lf 891790797451083790) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1286299) (lf 1144024269602144328) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 1130504670667014152) (lf 1400987) (lf 1400987)) (node (lf 12691792317210438467608) (lf 140754334285892) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3187075) (lf 1044917583902081046) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3342663) (lf 135255768875116) (lf 4764852231)) (node (lf 1044936280432230564) (lf 7896161312436369653788) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 6912811079) (lf 882790749048438804) (lf 6912811079) (lf 6912811079)) (node (lf 7852564549) (lf 101164197019656) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835717) (lf 3441023) (lf 8781695110963702595632) (lf 112711552835717)) (node (lf 12953460911) (lf 7896107279136445759534) (lf 12953460911) (lf 12953460911)) (node (lf 114912724082829) (lf 15838961772) (lf 114912724082829) (lf 114912724082829)) (node (lf 909419) (lf 9395961868) (lf 909419) (lf 909419))) (node (node (lf 7822230220957885309074) (lf 900815587817930787) (lf 9003074071839315427408) (lf 7822230220957885309074)) (node (lf 9076653868811560468630) (lf 112163071557696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 936845489918836784) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204310421687) (lf 96766955749396) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 19193643030) (lf 15033172035) (lf 19193643030) (lf 19193643030)) (node (lf 12684992669) (lf 1107970729612066824) (lf 12684992669) (lf 12684992669)) (node (lf 1728667) (lf 140750777180230) (lf 1728667) (lf 1728667)) (node (lf 3293453) (lf 96768163708966) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 107764488110136) (lf 1106053)) (node (lf 12148056197) (lf 7896026202248525037592) (lf 12148056197) (lf 12148056197)) (node (lf 1581121) (lf 137998105247756) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 130852286480472) (lf 1843297) (lf 1843297))) (node (node (lf 1188989885655097350) (lf 3490135) (lf 6789194543922755797030) (lf 1188989885655097350)) (node (lf 59926403915789) (lf 7527091331768779194412) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 747682760361295894) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927751) (lf 8560081958509419560968) (lf 7449927751) (lf 7449927751))) (node (node (lf 14027202701) (lf 1144003925751349272) (lf 8781541999571487998020) (lf 14027202701)) (node (lf 64324987412517) (lf 7379562419573154644020) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449698319) (lf 891802896575283236) (lf 7449698319) (lf 7449698319)) (node (lf 7449747505) (lf 6124994650483552600078) (lf 7449747505) (lf 7449747505))) (node (node (lf 118209782145159) (lf 12080144436) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526453) (lf 8265105231896812109908) (lf 12953526453) (lf 12953526453)) (node (lf 12618104419557713788998) (lf 101165472350264) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 140753864818872) (lf 107762206408726) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 872488965) (lf 3457327) (lf 135253084520516) (lf 872488965)) (node (lf 15503581351) (lf 139648178307096) (lf 15503581351) (lf 15503581351)) (node (lf 565315) (lf 1130493675953225742) (lf 565315) (lf 565315)) (node (lf 942183) (lf 1071986464089030764) (lf 942183) (lf 942183))) (node (node (lf 13490135177) (lf 3539297) (lf 8781695105466144456742) (lf 13490135177)) (node (lf 61026184060967) (lf 112161729380396) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147913) (lf 1071941933532561430) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 891787498916200456) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 1008892084880957468) (lf 1153049061109858372) (lf 1220629)) (node (lf 9002857885867424759972) (lf 7527136373262611120182) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223437) (lf 1130504672680280102) (lf 6510223437) (lf 6510223437)) (node (lf 9224480056519836713138) (lf 8781388847497343172622) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48932092846101) (lf 13087801408) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564861) (lf 698139315229851656) (lf 1564861) (lf 1564861)) (node (lf 53332287348821) (lf 138001863344196) (lf 53332287348821) (lf 53332287348821)) (node (lf 140203773386943) (lf 7305739397988488773654) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 15570108504) (lf 13221601413)) (node (lf 15637733513) (lf 7084369465202851627036) (lf 15637733513) (lf 15637733513)) (node (lf 112713432342661) (lf 1107970730014720014) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 1152999579059339272) (lf 1990851) (lf 1990851))) (node (node (lf 10537246859) (lf 3211639) (lf 1153030368069730352) (lf 10537246859)) (node (lf 8781442908838841073806) (lf 7379517380278345973806) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1053954476615417994) (lf 13154607172) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315742797) (lf 8781695088973470040072) (lf 7315742797) (lf 7315742797))) (node (node (lf 86321931657349) (lf 900827139401121836) (lf 1153049061244076102) (lf 86321931657349)) (node (lf 101717107957911) (lf 9371900852629469298742) (lf 101717107957911) (lf 101717107957911)) (node (lf 16309215443) (lf 1130537658029604902) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086116386390102) (lf 1153030365788028942) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1279055281468375052) (lf 13691543628) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1548349) (lf 1130512367248523272) (lf 1548349) (lf 1548349)) (node (lf 1558312547454173258) (lf 138001997561926) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 3293443) (lf 1153049058022850582) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3457357) (lf 135256305746036) (lf 9597689991)) (node (lf 1044936280432214152) (lf 123155772080156) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 127007083520135) (lf 936833944576983060) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443580645) (lf 9127526408) (lf 16443580645) (lf 16443580645))) (node (node (lf 3154239499) (lf 1335363) (lf 1153052358302613552) (lf 3154239499)) (node (lf 1450157) (lf 112161863598126) (lf 1450157) (lf 1450157)) (node (lf 130306155323589) (lf 16846274670) (lf 130306155323589) (lf 130306155323589)) (node (lf 909359) (lf 17181016076) (lf 909359) (lf 909359))) (node (node (lf 1237015) (lf 918829992434565166) (lf 1071984262045827160) (lf 1237015)) (node (lf 35737953558553) (lf 9371900858127027437632) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510330671253) (lf 1044931880975925296) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372058511608756486326) (lf 114359142055956) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 303139) (lf 17047249022) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 140754333794312) (lf 4362592303) (lf 4362592303)) (node (lf 1810525) (lf 1044949473161969744) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 127554489745446) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 129754720993336) (lf 1597573)) (node (lf 125906229502117) (lf 7379562404179991855128) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 1071941932861472780) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556802128) (lf 135250333057112) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 13490004103) (lf 3359067) (lf 828753596807315494) (lf 13490004103)) (node (lf 97318390243469) (lf 100067101294636) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333745221) (lf 1130504671606538262) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 828737104132898824) (lf 6912794663) (lf 6912794663))) (node (node (lf 936845489046913160) (lf 774704902311346204) (lf 936856480538820676) (lf 936845489046913160)) (node (lf 64325255864341) (lf 105565196386356) (lf 64325255864341) (lf 64325255864341)) (node (lf 1504262754050588686) (lf 1044925283906158628) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7047094321) (lf 9076473702282449567758) (lf 7047094321) (lf 7047094321))) (node (node (lf 7896026202252887867526) (lf 900819985864613942) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526425) (lf 139652204838996) (lf 12953526425) (lf 12953526425)) (node (lf 12618104419007622332438) (lf 1130533261190987832) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007723) (lf 127553416003606) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 127556637229126) (lf 1409392645)) (node (lf 100617059360903) (lf 7084324429206577840156) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 828747553117241358) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 140754334613612) (lf 1892581) (lf 1892581))) (node (node (lf 13624254603) (lf 3178857) (lf 9076626843361478115376) (lf 13624254603)) (node (lf 61026049777679) (lf 116559775957036) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 1107970730551590934) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 1153030365385375752) (lf 15638257865) (lf 15638257865))) (node (node (lf 46731190542357) (lf 1144000075715338268) (lf 936857580050448454) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 9371810780636921724982) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206733) (lf 1130512369261789222) (lf 15101206733) (lf 15101206733)) (node (lf 13724904574675183108148) (lf 7231916388498450808846) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 84122774184073) (lf 918844288233209928) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056381) (lf 16845438984) (lf 2056381) (lf 2056381)) (node (lf 53332287348761) (lf 1130533261996294212) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445881521099197104318) (lf 1153022669743390742) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 16509747288) (lf 7231862348606289805445)) (node (lf 12416491657) (lf 7896071240443822080028) (lf 12416491657) (lf 12416491657)) (node (lf 117111747289221) (lf 738675560972320788) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 82472499068936) (lf 1876069) (lf 1876069))) (node (node (lf 10537246853) (lf 3342711) (lf 8781587024572645507120) (lf 10537246853)) (node (lf 1450033) (lf 9371765740242601426990) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 13288562758) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 1153052355618258952) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108257235077) (lf 963864889196724268) (lf 1044949469739286608) (lf 117108257235077)) (node (lf 100617327796375) (lf 123157516910646) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 140754334040102) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 1062927584633487374) (lf 16577880279) (lf 16577880279))) (node (node (lf 10478164998020038557708) (lf 14228414548) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4094074925) (lf 137997836812296) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 1130533262130511942) (lf 2056413) (lf 2056413)) (node (lf 3547567) (lf 101166076067876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3408207) (lf 792723700276658212) (lf 10134610055)) (node (lf 90068884478223274941366282) (lf 7822203208151649861676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486466154191170060422) (lf 1130531059751780372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 135249057988616) (lf 15906676933) (lf 15906676933))) (node (node (lf 385039) (lf 878296495538143256) (lf 1153029269094957112) (lf 385039)) (node (lf 3691421747) (lf 117659421818926) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 16846340214) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773452463) (lf 1153018271025725452) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838675991) (lf 11677491246) (lf 140753326932056) (lf 5838675991)) (node (lf 106115288719541) (lf 139650862661696) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269653364884) (lf 1071953478740197424) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249001705) (lf 135249863294996) (lf 17249001705) (lf 17249001705))) (node (node (lf 1351843) (lf 6420241640352802766872) (lf 1351843) (lf 1351843)) (node (lf 516151) (lf 698140415009931276) (lf 516151) (lf 516151)) (node (lf 6241820749) (lf 1130533262801600592) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 17181229094) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 17181376568) (lf 1597575)) (node (lf 56628540203047) (lf 105563317338136) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197695665) (lf 1107970729880502284) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709958095056) (lf 1062977065811017832) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1122437) (lf 3490139) (lf 1153030367398641702) (lf 1122437)) (node (lf 6936768500368374268044) (lf 7822284272944942678060) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933703852041) (lf 1130512368188047382) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257831) (lf 7305793433487435923464) (lf 15638257831) (lf 15638257831))) (node (node (lf 1543675923) (lf 878297595318222876) (lf 1044942872669519940) (lf 1543675923)) (node (lf 99517816152213) (lf 109963242962996) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448841) (lf 1130534359360454692) (lf 5436448841) (lf 5436448841)) (node (lf 1657385142991847472) (lf 107761669537806) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 13745439023113) (lf 1144014371850010678) (lf 13745439023113) (lf 13745439023113)) (node (lf 516157) (lf 90170356359204) (lf 516157) (lf 516157)) (node (lf 135804653068439) (lf 1107986673805738040) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089087) (lf 17181098006) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3211577) (lf 135253218738246) (lf 4630683653)) (node (lf 12416508069) (lf 7527055294175667142684) (lf 12416508069) (lf 12416508069)) (node (lf 1613893) (lf 891797947900542990) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1130538762373087342) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 8560172052492199690288) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 9371909854331165917228) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044949476249747592) (lf 11007123492) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449976939) (lf 1153035862943596552) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801187861) (lf 878297596391964716) (lf 9076734941847163109446) (lf 46732801187861)) (node (lf 31339772698647) (lf 9371846809433940754486) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 137999850078246) (lf 5839167571) (lf 5839167571)) (node (lf 134706483601589) (lf 882783598196326414) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 101165338640532) (lf 13423108168) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056383) (lf 1130494775062216712) (lf 2056383) (lf 2056383)) (node (lf 48933972287513) (lf 1130537660042870852) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304358772929) (lf 1153030366324899862) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 135255500439656) (lf 2617319431)) (node (lf 15637881009) (lf 9371846795140289593372) (lf 15637881009) (lf 15637881009)) (node (lf 8412670170696942895236) (lf 792718756500865044) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 675614716802023432) (lf 7047258149) (lf 7047258149))) (node (node (lf 13758603405) (lf 3416479) (lf 1098975073886994480) (lf 13758603405)) (node (lf 4362477613) (lf 7896071250339426730030) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114947140) (lf 1007704) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307833036972) (lf 6789077436038792790028) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 117110136348821) (lf 13087637548) (lf 140751447720016) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 7822320312737077985344) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327403610181) (lf 882802294390292528) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781975) (lf 8781695092272004923406) (lf 16577781975) (lf 16577781975))) (node (node (lf 990895282651873428) (lf 14362001475) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559213) (lf 1071941932593037320) (lf 12953559213) (lf 12953559213)) (node (lf 2056415) (lf 1130537660177088582) (lf 2056415) (lf 2056415)) (node (lf 3326217) (lf 129753378816036) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3539279) (lf 1153029267752779812) (lf 13355901063)) (node (lf 11745452171) (lf 6715425585324827770924) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964805) (lf 1130534358286712852) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 7305658325498614562824) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722761) (lf 900803493190197272) (lf 8707800052675719594040) (lf 9597722761)) (node (lf 12148170899) (lf 139649654702126) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 1130494776941264932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139654017663150) (lf 1153030365653811212) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 5838921751) (lf 819754091852234787) (lf 8781713156148537688168) (lf 5838921751)) (node (lf 12953526455) (lf 9371909869724328706120) (lf 12953526455) (lf 12953526455)) (node (lf 1761367) (lf 1107982275759226928) (lf 1761367) (lf 1761367)) (node (lf 17248985273) (lf 1153030366190682132) (lf 17248985273) (lf 17248985273))) (node (node (lf 1351717) (lf 94568200896536) (lf 1351717) (lf 1351717)) (node (lf 1040447) (lf 1130494775330652172) (lf 1040447) (lf 1040447)) (node (lf 15101305037) (lf 1130537660848177232) (lf 15101305037) (lf 15101305037)) (node (lf 3359007) (lf 114361021104176) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p35811 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c4349858308d14bfe45e86b0a5fb0c9c0b452fb9146207a97cc5dd09f54bde32c86b0a5eb1a843b786490e054bce93f88b6a5e30abc1125281885e199c2af84488b5710e425492808b5316a42ed85aaa40f020490352ef8a92169a976c7250cf61952975c561089146f621b91bca5d301740c0800301194b6e1a392daa5cf1a4c2c68468a5cb4b0c03088bd0fbb02341b2c8a30fb90d8e1b183b906c949b60f7926ca5b707c496d52e385561bfa970c013001e064296fc00f03254b760f882252522023296dc68b00d2089a238c43908e14b660f8811f03420cfc1138181103a1fbe46087eea5af01ec23a43378eb61d740ca4333866e0ec419952d5a346079a969c5fd25a3182430f52cf82a618142bb48cf8c6a1d3c45988dd119d4b3658b92cb87a20f4c544419983323da40d69014833306ac0d88f70832b066400d8194a43b1d7490e52c987e2496a963d2c71ee240540d08f94a58f4b1c7b481a91ec54b1e0d781a31f194b1609181628dc717f430f46df8dc618e436f4829918e20a2961c6890d614b0613982bca57f19fc10d52bd8ad617b295dc40706b94ae6328802aa56f048c0c950d78f321bfa45fc84d117d435633b91dc840b07bc01c828f0409434e86a90d70e0a434a957c14b255d4ad60fc823b8d5208ea959c7c10c49495e2019256a56310dc2fe85ff08c1189e1cc84288c4b189c2e88624909723b41d6885710952366473883b91b220ea957c605083907860e381e0a55b152c39748c991ba2322955c7a90df14aa60fd827b00554a9e1a08226a54b100c21052a385561bf2950c01d0ca94a7e218806d08d14a7640888cb9182232a94dc2fd07994a661da83c7053d4a5e0298164a52b07e43528654a527089c948c7010fb14a3e3d586fea51b022c406c80d251723743ed52898e0222da943c08b250b218446d87d8a50736741898c80910b236444252818092117a395c6550f361cac2f64447885e111a93fc8db10c149f62ec85eb09f949ee00280cca4f307bc102527785961bf293ac22d0df949be3cd926ea4e710bc32e8493088d49c63f2880ea4df1c9c2f6526d8626197c01e8206a4d7197424b86b0a4d30dcc40b88db1079499e0918164a4cb13142f984e0a4b7496c30a52638c06113427e526187ee05d40f3525f87f603dc0f4525d8c2e496e20c9259915622b442952538c16494a92bc27905c60b4292ac5f10b761842929c7990f7e10143db442b8b2605b63e9880282cf059c009816c885310ac1d784288f97014c22d47c9801a1f2c3e452518d8e133a23cc07f08f1493e3cc87550f6a176c39747a58c2e1e94926d1a11149492e17191de8fe323643f84479887216843538478a493102c3dc52478ce21162922c65f0409490e1c4878ca43b10243d940098012000490e52418c06140291fc7450f1548f621c84ab0d3a11da91dc2fd06bd48e6911883ea46f236c45b52358246065a3dcc7990f7121064608840a46710dc0fb8055005548c62a485eca45f155c2e2522d894e487a915d2270d6148a66268c4b0bd9489e91188b8a44b19fc02a845c90bb228c42e522391ba2032910c4ab243f1a7490c4125824a0f3240ac051065605a23e8c7d1102902fe0e580bea43b197435891eb0891224e4608892a43710e42395219887211d290bc6a324231aac1665207887248423ffd2070ffd485637282d08a2b14548dac7d5100921ee8da887aa4271b0437c52118d5611d2907c1f9047548360918190a41714cc30f520987ce077a903c8e3114948160ae814b0055480e0a381570055077e30281dea403180c2ba51ff887211e28fec4390d5611e28fac1c723e947ee0fc86ab047523463dd87bd16e91f9646887e4a3e7071c8f9487591c621d23f5c8c10fd547e63008a62a3ef237442d488791c6221a447c7c7114d1f563ea887a904f237c413488b915a223a3e9c7d3111547d630391f387c207828f8c85d1146204a8f7c6bd098103a630380e88f671e643d951ed8d6247ae42d88dd1171477636086da91c30b9c8ee471d91c21c728f4c6a10df1479e82d870920b9479613c82cca3c7190c32486f8a3c318dc31c86f891c3238447188c2918b1f5446247a18f261bac3d051df87be10828eec3970841476e1c6919ca3b30d9c1e082d4a3af07ec0fe83cca3871e4c1f986eb2386105a8eac2790549465e3c99196a387464c3d251978dd6465a411c3ed23851fde42887c791be1fda13bc7c7104609da8e9c20907c60a7a8e8c43b087a17b28e7c53f0b25473621c86a300fe11d28e5c2fd239309e41f183cca38f0f940a8841ca38b07840ee83e502d1470e17b834aa3830e140e151bf82b207128dec67b08bd46ee405870191b6205a37fc6ff0c821c028dcc84f0829215647684150faf1f5c42a48338fae20ca8dbc7930f4922c63e388b10c6946d646388e8a3670e1404c8187038520be463882e9057238c41551b1824600aa8d7c5490aed469e3c991a6a35b07a48d5c84f2353238c3ff51a78dd60ffc3d291a583d2468e4758807915a201a8d0c8e311c1467e1c5919d87ba10828cdc3e5065d46661f182a0a32f0fcc3d291958832464e47088e3109d03a60e380e907ce07828c8c5290c2d077e0e3815303bd10760e381de883710741cf841aa31f17d41ea81d2a31b0fc40f3518b815e07128c4c4c909f5461e1b783ed0835) (ReplayFast.packedGroup 6 0x1a2c915d26d0cbe48aa9ead223040d4f4e03a9334a74f0cfc9d353d182a24f3e1f293cd8c0e10729b4c0410892081c2ab9368a7971f3441c834a8a0b017c9ac44ff89fe175428253c985924f1e352920ea57b01ac95e4381870210829e2c40108454f0e30a87e9114d4f0618292aca77f0a0432a53bd8e8a1d0c23053bb8ae211829dcc6410db14ede3bb8624a73f1d142b9538d8d324c3a796c57302d13c6e78d939f271a3cb42578fd8a76b10241e64f2d9e5a3c6a2e3d3010b06171a9bcc7c7231d3cbe1d981e09e5b4de403a8fdb276a3cb438593b31e5d4ca60349328a76b01d47ed850b23fe1a8c7f053b38d4647fa9d8c3870329283e0d483430b0e283a9d7c65d0d614eb619c8226a75722dc96153a98d8222aa9d3c65d044d4e968fb88b924d54e8e0a6812ca743196c358537b80764dea9cfc5091fb54e763338448a7370ebc1b3539980924e5e338845ca72b0f8420e538da71a3c6a2e3c8631126171a9c9c6030aea178c27e53918bba187a9c7c2df232d4e369c59379a6f23f6a8dec57123794e2e03a921aa71301d49325387899602fa9c2cd0f1a2217b28ecc40723b14e0e26b8446a70301c40c95081a1023f6a9bfd1a903cd4d560329354a6fb1a2c112537b89ae49ca9bcc5091fb14dce33b845ca6df101c1af5361819e00aa99bc7c108514cc634c9212a64318041f281e0a5db1eec31252e78c020772972c5090a0e3cba311c60b0f7617fc3115081a5ca420423e907ca5cb1244242907aa5bb1974961526f8efa10a2934c6ab08ed499634e8476a48b474493751c580be4b72471c48f25c9237e0e391c491bb1a2c9b048db80be49a2469c06d2661233621b9372918f122c9a848c180b64d5245ac341119922b602f93048c5b01a431648ab886e4bb2451c06d2641228621892e6913f01b499b489d83de491244dc52124c9080e0f78202840307bc100420783de081a222c42f0889112e217844a90470dac411422983e208a2110c1f1044111a62188468844b07c4112422383e2088a3d3c7930f4d1e8e3c987a290af125c9b7412190ae0482404c85710111ff642b87fc8fe7215c3f94835915a20d243ec8ad115521c6456887c909b22b443847df909a1f7a3e7c8a30f9d2256451889490cb228c43247e791461f9a437c8c710dd1fa646f87e88f9b237c3e6486b91be21aa422c8e3108920de471883685f7230417d48999182234a3f1c8dd0fc51f1646d87c48c6b22d431a45cf9142173a44bc89b0b9d211e44e85ce908b225c2e74835913e173a3f4c8990b9d0eb642383ac8f9b21141d642fb906a0bea090c7e9024100363e6800c8f8b1f1400647cf8f9e00329bbc6490db54cbe0e3932ea6eb1a8c238530780da4c1a98ac48d26294b5e21c92d6a57f07dc95f52ad8f364ab2102c6650409494621d92508f9710dc3e5524b8806492a923c437248d47e62ff91f8825b0724096472f8f361cba3d8c7990f611ed63cc87b48f6f1e643db44cf8876133a0edc1c703b507760e381dc83c7071c0f1421b83ee086a22dc43708b5118621b84608d971e743654477887211da184c1fd0611155621e855488bb10dc22e4459886e11629a2c6a7268947ee04091faa44b10dc912537389e211729b1c3c107760d7a97ec49726c5089e34581f126be089a154c12325f90a8e15183b305514dc625492189093173c1d68849113d4bae24b92ea88e710e42bf8472a6df00fc975536d80ea48de3519218902f1a2440b923725854c7633b931ca397101c8e54849915a21229b5c6a50df14da618581689043213441048618ba6168a40bc1f10862205c430822708d20ce42bf8196a6cf132c28053658c1a49229b1c03f24d647ac9755361a54e4d7e94486b09107237c44152eb885e197497548bf80be1ac445f9358a6af1fdc20952bd88624d5a937d26f0bda04ac2aa51fd810247f22b7c56f25794d7633a86d8889310bc224535b83e2089a994c1f10d164ca211dc07d03f20d6c11d5359806206b404653578b0a11a2978c1f125e14d563459304a6a701ec8ff53518cb64b0a955c6c125554d3e36185eca69b1b0436c48bf917e1f7a9a5c85b01194d269488086a637167498d53478d3a11ec90c5345887201fc2d08476a5b301a496c53438c0615da9a0c69d08eb10e403a8474919b017c34a88cca4d30d0493492a6a67f008407e484391c6210c1d6533d8d761952982c1f126094cee19c8194a663161499853398cda0242998c4310d2e4cc499bc33f260d4cd621c869d095e11d2466d2a70e461d4c46688208afb1d8c1b145798af2174c2be532780da4c9a999c7630b51117e21b845ea6634bec234532f8c0a0772996c6390df94cae1d982ca8fdb236c3f6462d8c5a18a4994c33f044d4c7621b804f26394c9e98092fb254f07c49535325864e059a991c6450c8e00aa990c431068e4b9c98392fba5f6219298fc4390cda013c253931d89f2117298dc5990bd94c660c581c2a62f1be43aa8654a62b018498048cd909a235a459c8dd116618d20c0c8db1199000e0018180a62707c402f92a78d2a4a9a048c6c10db9023e047800101214c46217803508914c3e36086fca46b06e491a530d8f8e2002945c2810799216e945885aa61700d4940530983e21a541a38226a60f07c434b8226a52707c40d2833f2526023a982c2ad04494c0e15580fca603)) (q (ReplayFast.packedGroup 6 0x562aacdc6770cea15caaccc79d0d8e17b2acbc1fb03f20b2a9efc5f5297105860b093deab2b1e4c2fa87e8ab2715242ba5591865655b2ac7c27f05a1563621b843b09f5562e2f99514ab13130425d869d23fd22363ea888cab0f223c30a5585911e185aac1c7ff0c31560607281e2aaff178c2ee85a6aafb07a4abdc7ff0c2955e60768118aaef1b0c2675575812a55ce174811aaae31804310556f910221a2a98c3ff2a6119263248746aadb19f410d556b845a0992ab4c40b05a71d6c30687b4859f0b4c1dd82ceaacf054c997553d87ca54f2ab2c22b06c555163b69544aac7054c2ba55618456557e9b182ccaabb1564422555b8312070aaacc6730435555e16f86d30a465442aaac60b0f76102c3db55538c02471aaa8c0df03b9553e20287bf2a91553620182ccaa97154409648e188062382a91c39b2a4554ce1ff874d2a6555261ee838d08490af613980f70579551e3769542aa8b062c1b0554387fe46daaa0c60b0c4154fe20182eb084154f60a881daaa772de4a9cc6d30a5e533aa4ac3fb0dde131407b949490670af44198516aa43100ca90553788021082a9ac35100fa4832a67c2db299d236646c87a6aa6705fc3d39531a34607aa90ac0ed242954b6a9682bcaa5f0e3c212549987325262a96c807106154ae2fe94a0aa5308ac166552787f25382a92c3b3075e0ec411582cd0f520d7aa91c3e1084947d606f91f4aa430bac8ed551f84e60b6c149551d8c16546e3dd8620aa3319f43c555178a521842a8ac4c509c5544e0548391038954461f9871caa1f0fcc3d1438188020e02a86d4910b25542e10482ff065915a629f856891034684a8145698ad222042628844aa1301fc0e155078a6e17fc30f550181b25402a82c27905ca102c168550387fe5382a80c0d1005553fe177820904c953f6265850129f713f4a7cc67708bd53de0b783628e3b1bac38e54f58e9a0d2ca79c8d90f4553c6070811ca9df131426f54ed82b215daa75c83b100553a633d845ca9bf0f9ca6f54e7a34246daa72c60b0c3d538e2a6812ca9c31bac8db54df8c02522aa6ec39729b702640e154d984120cbaa6bc5490b4953562628516a9a74e4428054d182b20cc2a67c6ed0e39521631d9484a99b0e6c21454cb80de03f2a64c0f703d5109e20287bd084d531e03f920c8e3b1c748db54c5a36a145aa61c40107061082a60c82f057152fe2008383084952f6353847090f721ec28954bb898a52daa4ad4950a2d52e609a81d2a96f46dc43d8516a96b0f0415054b3884252c61dd82a0a95f057c20e54ad909a23aa893c4410b62449aa55c2eb0806109aa54c40305a1529e3a687a2a94b1f04a4e54a38bb615caa50c6090c41527e09f81d6a93b17f4310549b872e52661798428a92f0bcc3e08626a92b46d40f54833906621faa49c86f0ff5524644588eaa91f1a9c23a548d899e17b2a45c0dd03c1522614f948784fa1b62a42c6490db14676200837723394cde1c19336a9070ffc0f587a3290305bc3a48360a8ff08ac165547d8c0247ca7d1c60103c139fe03f921a9cb33e8c73f806d00d6396273fcfa31cfe01a472d4fa380ba017c0308fa2a8f7017c2468697011a4a1423454798cd64fdaa3bc1b7256d4e262579388a8eb502c18a9238a8e7016c043547183564fd4a37c80d011d4916020940b23e24a022b6c5d30ada49120ecc04b02d6071c0ec85eca67f15fc99f51b180ee46c2a36c127005551ae34b8224a8d34a349fb546786ca023a9e4c079279151960bf9306a8c70aac99fc077267e066aa30c0b501f9517e0938162875b197c01987db0fb2488c380889d040e4df41eb827307595176019928d2871516e16480fca8b306c404743ad8d16017c9be935b05ee0fd415e882f0759515e30587b4a8ab01ec91b534b806a06c49a59280a5d700c49ac885b25d54e762b2939ca8a700d447154518faa211aa27c68b0d614b8e9718224a89b1a2c935544b8afe11c2412c0b304420ad60bd87c88567197c019868b00b61f6c3ec92230e02227410388c126fa4d6c17b83d705660ad4421882505254a8e9518224a89300c424c93e0a88f126c9d75445909e1062a21c313040150a633f9428a88319a418d8087287f203410353698cd64da2a1ec729061150ee027845aa873197c9fb54378cfe01542305435816e4942a19c035011950c624792c2a85f00bca16c05b011550ae091832302d150a602a845ea5ff0d9497f5427856e4df2a12c4a51199508e0cf808ca84319ac9f0541f8ce212c446651bd80a646f2466c04f1199507622484470bee14fca0dc4e310de211aa0cc66927ed4fe633893f8a5e31a44978541785120332a0ac0812459504e34888aca8170c54a05541180fe487aa07c4d1281b19ac22353fb8d3a4fea9ffc691005e4ffaa05c669040d4e0e3359382a8131324365540785fa0d8291cd23906e550163c08578a8071a4411254018d22017c9ffc2b727fb022c9488224a7f712ac96b53f9894e11729fbc039051249e29fac03f0626081a9f9c069067e4d6a9f8c885112d4f96020848127ca081a9f7d3d511714fb617e840706c14fae2e885a6a7d30f8c8ea53e7830a04b29f2d22311724b0a9f1c5db0c3d1f46020866b27c20c4c42f87d1040d0dd64208374a7c3158422453df8e8a15e29eec585090a11a29edc3df08424f661dd82a4a7af) (q (ReplayFast.packedGroup 6 0x140c098828d182613745568c1b18e625c491b8c6a9837158466e4c138092333a5edc0b3019925c62f585d9087e11fc2818aa6866b030c5da41ff99aa120467141319752012402380452b4e1c4c60881310efa3082098cbf317f630141da85d90786179c60d83350af625c2061cbf901861c4c67140c3851a24fc48c802d076a0f1c15285eb038e17641e18c1303fe07bc33293f71016204c1b28c851c5e14045ed843100c251a40438483091236a46fe8053066a31bc18d8a331506030c09887c497b73214042802d17b611ec08b94551c3d2f6e33293f710260d9440787e5051a51a4a178005019a13645ed8c411b92129ca2a4e2f982619949fb881306ca24fc48c802d039648847179469285e018402f8c3f28b634d2717cc850cca4fdc4098365005a387c0308483091a021c6d6805318e6386c0d587831b1d387e1da828d078e0a946ee81ff076a17641e185e71b9a12646d28053066a31ac2bb831b0ac62a12642c66527ee204c1b2880f0fca0a340168c85019a00140599469010e11ec3be87811c3612340d88d8928aa30da68ccd191b92127c6e64d19891212346f54c858cca00b41da83c7054a136468c8053190a11ec25884a728d201846e44c85851a1344923877d0f021d145448da3062632126e2c77d1b89304e1468919005a0ed41e382a50bd607242ec81cb1826387c9198051041e09642818e2f2b5213746c28d3118ce06ac02f80870fb21c0495387731b8156a60e38a39150617642f395a9027e15d455655a998ce1af4553849918e538be2ec85eb0a062abc26e8d851b7a319c18b8a889c3f021413287831a4d36d62238d4590b6022a68cc77d09ba3712609c93f182631260e5945a982702140894ba59a4e1df469049718aca0c6c542494f86a24b8249fc70919d924660e481cb127e24640fb92332b6600ac6da894f051a34624a7c5d90bd6140c1e381c7077a304c717894f059a351415789710192247a4a7c2430e1a387a48cc93f076a0f1c15281c9077a072c62495ab2b4e25445d282cd03f200ac48c894f1a331c2460b494f89ba56da48cd5a7038e24646098d19018e253a5d2d5a70392072cad495b5174a38bc68c82af007235140fc894f00552e96ad481cb01fa07240e58df303f200ac21b8ba4ab6f10dc3848db8ab6b56a40e58c17056203f45f855a7ab6a569c60955ab989224fc1da83c7054a17ac0e483bd0bb2072c2818437005607e41668d731be656a4ada95ab182556d6144828d1a3137ce6f982b1055a35226f9c5eb0bc217642f38c31055e48a26b9c1cb01f9312649f83b5078e0a942f581c9077a17640e58d73180235dc6808df3051e140c21b802b03f20b3469595a9056e03f461a493f876a0f1c15285eb039217640e5893f1ae63004ad98d011be6140c21b802b03f2191c6958c49040a358c405869700da1c0411282ab01fa03dc61a4df39a020a3c0e481cb12a2136426e8d671abe10dc01581f90c7e37cc22e55b3980235cc2f581c90bb2072c0fb92330056140c6af843909ba198c01d8d632b6626dc22380ad10be2f043ef95aeab6712042418d6f04b62f02ad6cd31055a30eaad5cbfd17e22fec156828b2b5124fe49f83b5078e0a94ad581c9039636d4145828d17f607dc01595ad0e2a302aad6c28d0872301c0e581c905162fec9198c0517fa56b40368697020e2ea401a84831c6556b63258645078e0ef493b4e33839603f415593fc9bab4a440454db5876a0f1c15281c90396256c4af802a98f30f544a9c3f1082d25460e481cb12a2254c0154bdb97b6136426a8c0497b7302c26e8da8974b254c07b8c3b09ba2fc24abc75b0b4524fe1da83c7054a56ac0e485e1077a072c6098d45127e00ac0fb86470c9a34641448bdb1b6a31246ea8c79129611945d289571032488ca1c93f71c3e19a471986f90eb64c0e3be87b498f307dc1da83c7054a17ac2ec8c7912a214046f9c4b1096609a263cc1f7015a09a425885231be5312690c84a9094e09a25edc3b5078e0a946a281f71a32304c14486470bd6176421f94790a06202c4a8870109ae37cc5d28dd5243248840568268974b072c34b806d174924fe1da83c7054a56ac6a28c130dca072c21b84391b6a375401d869700da24fc68c82890cd649e4624880a927f351421c8dd500da1a5c21b8db5007618f40e5821b127e387c12d8bdb0906022c3ec8c498e022e9698282252606312249fcd45087237540368697086e36d401d8ba5078e071c1de84810cba31e4ad6885d10ca1124223937b08d217dc269853f0fd221dc28b80ed055a0b2c48f80c9127d56b640f93550e2e31240838df298f310dc6da84391baa12043578d4500da00ec5ed826d06460c940458c791c661f6c8fb939cab5707240e581f9005610dc21c95ab182636d46ea803b2b5a3464120824317b6387c24d95b180c21a2432e92ff011556b621b8db500760a244a7c94f1c3e10dc6da866b007610e46ea824f17b6120cad6494f8872375421b8db5090222744a78813015a0d945ed95af80c2022aad5c5d90bd610dc28195ab0516257aad6c06128d156ae21b95ab051a254c26e8d0b04861c4c6d855ab97f6090c3898c10ab5307240e5893f127a00aaad3c28b17f556960bb81e4ab4703240ea55a184560e14136559f82b20e440e0559d887a10e42d254938a4217cc06481d52926) (ReplayFast.packedGroup 6 0x37caae3c2892b8b142461655c3815a25a2972c1c9039611f4add8049183600ac32686fd1be624f414492e4ab7f32141da83c7136e0a7c66d8005198e2fe45d795bd2b7e5704243847d1b61570604f81c90396570401555bf8392072c024802b2b7e5706056894b051232faadfc487090a3822adec0c30d820ed41e389b7053e4c925d7c3c7077a2eba642c3b5078e26dc14f80c30bd6176421b863d0c963212addc509187548ce2848bf0936f336c0e581c9246617ac2ec84fd03ee0014023802b2b722fe40e581c903ee011c0159233199e135c23e80ad136d56e621c8cd4ab6f0a7c36e55b5878e0ed4ad58243053d569ead38c06ab670e4413255ab8cda4772ad3c507182d0016002811cab23141c6dc545b805e022aa2cd4591b5a12546f554598932127c6d45349853e1b7a938cd85036236b26b9c08b25224bc267cc05f26924bc2602cdf9092a36e25f1c08f035a34f202bc4991c110016002805719c52f7e6a48d35178b1444618405780ae044a5dec417177349648c84baf859a35ca2b2c02f006a301202bc3b5078e159414f805703960f1c1de80fd04860b322b2c05701862ea42b283c7077a2ee416682d104862fec67c8777175d2ee66b9811294eb29d416f8ad8975f4fec5e88cf319aa484466e4ba989de1b7a2b2ccc700ae030c3368ba90db6072c0e4864d0c9600ac2b2877d17d52eae93880cc8acb15941268243178a2f8c1da83c317720cbc1448315151115965e48be30cce2f7c1e383b5077a17641e185e7177a0b341578d7317560194a2c805104b22ebc2bd83310aca2f12a2ccbbd17724fdc563d1bb25e115962b28317158d4c5e1be833080af030c3608057264a4c5a5fdc033005e2fea992c66d0db54c5e0028ce2a50f0144ac84057800a015c671521180c24a1c98a4da38afe0c9a02bc69901861b041da83c7053e368c2f083bd2422015c2f38699076a0f1c14f80c30cf207dc36083c30efa1cbc98b8654a423030c36083b5078e0a7c33c8da3039607240fb921100564c5e35e89c2a4231a640fb8017262d368e0e581c9246611ec91b8bd1179a2f2423f8bd497a32f4424184991b992f466d2848d1b59001606183c703920ed40e580051b462f449089233053e32ca908c47b246e4844913c4a3093636b2908cbcd09022f225e8c00524222f4424e8bd4a4230014722c4a3094237aa6d1c005198e368c2518ddc9c831c346dc4e3d878e0ef40e580fd24224b5a3b2c511187500163b28cc7000a37763868e0e9a9b016c6214bf38e1a37623b2c0c3000a35346ee8e3d0eca072c0e492331b5a19740fb86af1b9a10e4351923700564aac5f980511c2e363c639868703564bfc04747658d8219e40fb85e1077a373421c86a30caa47fc37c87650f6938f60028ddd039607249198dad1a9a0014606802f2b6137760028ddd181932ce33b8cb29bbb35340028cc71a265174386805f00b6383c69e8c491885368e5ef8d9f8e1a331a6a6c00517a90d4e35092aa80af1ed437c4005998e07240e58057000a2ea45e49233177250e4386922317be22e40e581c924662ee432f92c30e2e2f341a98bd0800b00146674bf3818619e40fb86c10786179cad584bd0d461954955877f0e5d001666380c3078e07241da81c7039648cc14f800517f6197c0198d4d117222f49118365040e023c185819d034e06b45fb8bf300a64b126a6c1cb039248cc5fd865f0e1a4b0c38b8c17180e302c1a9c4a5246d001633b8d4d06a600126a6c1cb039248cc33b870d0e2e34747ed8cb389de02421a9c65f2872489c9914005805e0a24a1c945d0e1a203c409800500c2017c3f28365019a134436e83530d82376202bccc700ae030a5f3cbe70d4a1a846a84be79c7a1aa46a4435399661a8c3538e3c864f0184234405780ae1f6c1b291f7117a377493540579c8a2f9c32e805723ee22e4386926b26464b0c341868b064e32cc6038dd91bc234d4a178353279230fa659c1cb1966354471e8c1f28b650bc6274cb388f232cc95595a7195d32cead38cba864f36646cf92ab1b45015e01a865d087e215c22492810aae332c047808b033a015c02f81c71a9a4c9462d40578116018404781a7033a07240e581f9047e0c9c63580571c810c9e0e3953502ce0c9c6594e4597ce2ea45e28e450d162ef411f8bb92872204c42e8ddc9c8b00ec32e81c9038e1ac497e88b9175e47dc9118449250251e42ab8be317720c9c028816a97cf19740e481c717ce1ac497e88b9117a47dc911836528b22ea45d7803b28f211249408bb90aae2f8c0288e39865605aa5f3c6830d0a1a1c72287db1c7251645f34e45a3ee3772720c439005538e6a2c8bde9bbb1a2c34486870d0a1a0c32e8ddd1c722f7c5f3cbe725562faa71cc0352616111c2688e411c7239149558e489c8319d4720934d1c79390633a87250ee239046aa8de78d824a526eec439179a37846f3930b0ee237722b0c561125556ae21b8439097956a633b9302ab4f069c047546f8cba197c6af80551a014c8e34386b0a573085414f464f8392072c32792b8a60713bc22e4e2f80c2387e0d8808c990b13f436e4c1b8392072c9914c138eaa4c0c3974971986a14446bb493f8c821b8248ccd630a0e359a19ad46f040904c624c8d6a8187331c6738919076a0f1c152893f01860cd405085e70bb2012402285750bd6)))) (q (q (ReplayFast.packedGroup 6 0x35fe3608d1789de1b625fcc21d17ce339c6d48df91c021b0445593511bf92fc6344848f17e22fdc5fc87d924fe4af46064c4f8d12123c002805919ce0f1c1de82cb189e00bc6008bf117fa2304288881f182e219436084692bae30342c18c1e989f0ef41e382cb000a123c02c8ce70bd617842ec85e701161f643808d17186a30c497892290d8235fcaeb8c4e9aff48446214d17891e001402c808b0fb21c041de83c70596339c2888d171aee1b04aeb8d7f242235aa68bc48f19ce4d545ef86c10dfa2f9c9088d3c988f19742234083800a01646b78c11188e00bc704808b0fb21c040418ca900fa3504642c6971159020e6238005192602140b7808319ce144471189718d4a1b0493a42359926001402c8ce7078e0ef45fd929901161f6c9118971046a08b416549719ba2358c642889d1a1d08d6002808504d208d402c8ce719264a6468b8db12b4e25c4a2e8aa69b634c3c6734d17800a0214134823500fa01645fd8ce719264a6404587d924fe1f6c911801d1ade345c6088c47195251e4a348511114236c43348e231c564ea47135299a5324c0c7048dd10942126c6e48da519662fca704c48f091a38224b8c9711ac5324e00280850102324c134527d894a56a2650c69125e2089415b8c3499270ef4002807b078e0204165805919ce324c3278def194235dc6af8d2b186a35bc600849b27fd3286650927d18961c34623527d97f21f643808e451182504c7114e459a821c346a44def894a5782650cce708f65784913805780ae36c2649c005192632847228def093e3822650c07b00fe020402c8ca1182232a46238d4124fa573a650c059010201fc03d87170c6331046508c0b1a722fe401780b3055a18c25fcd42f17f1324e1de800500f60f1c04082cb00fe339c6958c351ade30046498d67005e1284a00942f1aee1f6436086a30e024b6c6bf86fb0f52360aaf0c4ef244948be1be83950329322e3c18d8290c719dc21b8d13094607e42f581c90bc217642f381cb00a6572c015938500fa1a2464581a70b0a4af44318893245e53e423084ef097d577e26886de9b331db41b34c37986e3662aeec6a505864c3a61bc511186d332e4d28ccb0a2237e2aedc0ff020a0012aecc1c90396192c326802aabaf1a8437e55d58c821b6aae8c2ab2ba138e62b88e38aba706b447155d18e020892ae7c02f285e02cc318c6310fb1573615681a5067e51cc9488220ab9707240e581f9010200aaae4c66b00824a3694692788c6307c43808225044218c40bd87c4ab8f142466a55c5801e03f2ae1c07901f957066b38df925e234e2adecdd92b7332bc6a480a71c1d56de92f95ada356105a981cd6f091e358a919c9a51997142c53ac5091bb126962f585e10bb2179c62092290a0e30fa4c4c34715a5193e351930e83ff489427782a48187123446940a7834e1614a3d4005800a02b40618005014e246c1e383b5077a48cc53a829f041a082c10486d503ee096c12b8c1b0c9e195421c842103fe26244d28ccb01520dc44804a75818600140538cc70392072c98181f70cf2011c120825b043600ac21c891b078e0ef40838c2b0596467c0ff8cc3055a29d2981c0c3000a029c48d8ccf198e0014053923317f2134401d8cbf051251e440787e517b64c0aac8c0410cd65644a3c5303820e30aa919c005013e07240e592330c7a18fc0155233818600141e381c9076a072c919802b0c964c0c12d95b6a607072c0e492330056192c06193030db9569e68e851118594c0e0e581c9246600ac21c8c1b01860014053891b198e0f1c1da829f04824c0cad68da52b4e36e40838764a6070f1c1de93030872374471181070a22311aad6c439078e0ef4ad682cd020e37cc4b6848117e556b660d95a7878e0ef4981c10705964c3a919c0c3078e0ed40fb864d2b6d246e33b804909664c0a0ffc1ff199d029e002891b03f248cc06180a70d8217ac2ec84fd078e07241da81cb04820a7c04f802b0c7a1b72ac8d1f1088d4dee33686d8a5cb1c5c66340a7998e4b940538c11154f1c3460b40a7998e001448d92e5048256440538aa726f63212553c5eb198e001448d85d903f248cc27e92e5076a0f1c120829f2b22029c0618aa72b59029e0fc81c9039610e4355802b014e4862ac8cdf90e1a37ba553d5a72b22135c0508aa708fa124c6e85591ab223692ad6c1c9039600ac31e864b0db94dee14485071a394b9648d824f000926de66d8cd512a3141c676491b92362ebc48d8951000a26dc66a84a928a926de663800519b626dc1da83c7053e2544ade95b917f2333c67184932b8132162f585e10bb2179c60382892709246e4a883c7136e336c0028cc701860ef41658c85123637cc9c6896f00720a2493e9439101e204c3f2885d25ca4decad652e58cee0124056845d09a22f6c61f804918364dc293ecc47055a35024b7ccfd055a30b248dccc7190a0ef41e382cb12a20ed44db829f000a071c9728647127a246c14480c91a1e25bc9b8927cab7f33f49aa8d16a5cb254400281c9039656e404f802aa46707240e58437009200aa642c951000a301c04f8c1b015a48624a8ccdb2b7e48cc1de83c72b7e0b2c2f58c85076a26dc14f8cdb000a331c2ec92e52b8613f4add84d712a2571414480a1154d2546ae38950ab870ef41e382cb25ca07240e58049183600ac32695c30dfa) (ReplayFast.packedGroup 6 0x516411a885718ae022cae487db0fb20a148fb8701281a4bc4268933918f9215e027945900be01340168ce701161f6c3ec91f70e024bc442b9449088e344c70784d12b920a1499c4857809a339c3358d1d0e4b19b4073c6c10db2039c36d4235a8b2017c6738c671a1636b411a935919f251043ec8db91b7a1c0436086550e4a370434a88ad1c6630ea041c057001e488402b800f000a01340418857009e00b4431824d12de06b404787db23ee488c4b88d85284234124b8c00f000a013c026802d12e2342c9ce8ba492e32304a058dc51b7925be6d68d131b1e253e3359470918319ac9fa486380ae003c002808310ae012c6398863049a318a431c00f000a01340258c57009e319c3358c6f005a015c67381b1011e1f6c8fb9223281a49e426882852672003c002804b0e1e31f242bc083001e0014026804b009e00b46988c5b19fa19ac5f187db23ee4f8469e42b3801e001402681c90bc2179c91e8265073a1dec1c381910b4d08d60d68dac8107003c9a3805799ce020c11a847b263a489c11a808319ce11ec98e8056846b338c041808519ce071c0e5823508724b94159802d006a00cc01895cb1802218c075894f18210ace97282350106339c42b82b3118225c41598ce7180210e4ae58c49009e012c0268c3b18ce342c02d8dad011606b43ed944124462f9c6de48c1810608d442b84391182572c0278e411abd2306041823525ca215c67388c1129e37e43868d669183357c6988aa700be2304045494f8cee5092460cd5f1be62e9a159cce7180203040e381cb001e0164040807b01d6230414e927d1a16022c5d08d31056630ea42bd2e5046a020c67383c7038e0ef40e58857129e003c02c807b0596230427a864f01d60a1414e808b2b9234044b78ba69183359c4608d38929f215c97282350106339c4a7897197e234e402f897097e30f1c1de864f02060b2a4b8c68b12e123066208dd5118125c667383c7077a193c71982ca929f215c97282350872020c4a78d2b1ace017c5f8804b12e2317a5f8cce709ea07240e381cb005603ac0fb82852b9234024a7caa71be6253c02d808b174f1f64380937d1c892a9e076894f8e1a253a4b8d2eb1ad5215e04182350872572c026804b01024b94673885718be315c637870d09ea31f46248c2500b6572414286de90af08d421c95cb010601349728ce712e21f6c8fb9223174e4e7442b8aa719ce344c7098be7913a19d41428090954f37746b549718102022c047805b035a35346248d9f129f17ac2f085d90bce48a40818df89163017c66148639a16319c33c829d04360c8c1364235810602146738235154e22c40168035006600c44b888630a3a253c5cfc4f9199d253e0e381cb01d60a7468584bf2639218e0428ce7038e072c6008be701d60a746858c570cee11842b88d1310c63484adf9289118d22c638b894f19ce2e7c030808b0fb647dc4588ba789a2311c60048b180c2022c3ed922323ee339c36080c1038e072c0758285053a22744588d0b0cee1b625cfcce7038e072c6e484f5020603ac61f8285053a016c687808b101a22724a7cce70d82036406d804d0096013c0608b9f0fb6022c047806100be01740ce8da518d6343c69a8c9d0cba51c44a78d88973f339c9118b9f18ce342c32f82070dba0c6c33a8dbc973f47dc4588c6b10ae3732458c65d085e0184344808b0fb249fc2348c4f0f2a1e5c5cf81ef11612a9e67381c70396358c0308aa701161f6c1b291f7244622f45d38bf101d651bc9614bf189a213d427c8d6724e6357a5d3cce7050a0a7444e8d00954f071c0e58aa6846b020c11a8bf917e6030467381c703960184344808b0fb61f648fb922324fe11a43868ba71896313c6dc8bf109f22274649c28501d5313e32e8717186a111a625cba70182013c0268db91a3a1974a068717186b1314a0e4be79802071c0e58be701d6040c608c29d1fb5300627a84f91b512fe6673802d006a00cc3868bf092e317ac0e385e10bb2179c0e5938512e236925f8c1c7039636e44b88d1c97cf071c0e58c3b12e230b211ac23501052a9e0168aa6846b358c6bb8511046a30d2553c0350066357c680897189f2246614e80ea846b040c48c4083800a020c03c823512e239146954971800a020c03c823519ce324c4b88be717e200bc5538c0097e3001402c808b0fb21c049be86ef000a01e403b95bc97cf001402c8d6f18223504711802f1ae508d66498ce7046a25c694c8e0917e2374211ac08319ce1b04002807700f2324c02c8971046a301c69a8c9d005e022c3ec870126fa4b6c15595d71bc108d600280591926020c03c807719ce1b044b88be7046a1a845fbd2ab18412f9e67386c1005e022c3ec870124fe2f9c647937d0556575c65b921119492f9e3448ce70d82228495e8be726fa0aacaeb8e1697cf1b946738be71aa24aac6aa49719ba230446a08ca9005e1a5c451808b1c561f64ae895d6846b30445fb8bfd183e123c4514083992608d40418dd1187e358c6038ce717e250bc3ec870126aa34d4002897117e52fc62508dc908f6126caf08da4810708d4649800500b2020c2478c4f00fa2fc4017808b0fb20d9493f88bd1b6230d45fc870d18952fe603e8c27186a1b9438b8bf89b63001403e8ce70a1214445fc8971195d2fe6344805919ce19e400e88a1257a4b745fc8e0f1b5a)) (q (ReplayFast.packedGroup 6 0xf940ef4ba382ee079a5d0c5b70c312e7e3c986170f4a229437291a924ae03b40f44ae78c2a49343d14aa78b5e473a53ac40728fd26de26285f70b9d26963a294ec92e30f041d88209054125be1f194b529b125ae2c18f1492d31d6c3c449678c0e07824a8c6f315cd13de026829d043513a627484f70bd9246601a865d11c61a2432e92c3006a22e445b91f724fe11242d98326916300cc32f88e2915b158c18d814090c7017c9be4857a3ee488c9b4482580a64eea3b2c4b526811d56020866b08911c9635186f88c630c6c10345eb801e48622ecc44d0981159637c875b297912ae19f8226856701dc07e405780ae2ed415983c380de576a159cce70786025423d82b3000a306c086931d243212ac6e68dc909223692255c4ab1b5a12146d444ab88fe11f46f543c3856607240e58095000a04340568c2b19b60f0c01584392b8d0f0e6638c2b077a07e4acb8969055a330a11ac66b04690ad607086d88567003c0218004846b010415940e78d2e01b438092a281070104335927880af339c04180e7046a015c5e881311a3108d611a800500f60ad40428116856b10e404195cb19ce015c0738131056a34c424c8d3c856b015c66380e70872020cae58235000a01fc03d8ce7077a0f1c16587650262159434e847b056a01642f085e707861dec2d3847087870f0c24c8db924e233e21e1cca52b9a363a15acc3b0932310a11ac0e708f6339c98e8057046a4feca2c423599ce10e404195cb00ae0f1c1de82cb0eca039c23d8ce7263a08d46028cdb092a142c61d423581ce11ec673931d0872020cae58057010a071c0e584f501d60a741328783199e126470d40e7998e020c6738057078e07240e383bd0396039c0988565046a10e4ae584ab27f60b2c3278df312d200ac02c807f056a13d443180ea856b0ef41e382cb1be6259c4b583c301161f6c3ec87010bb232845fe8c31191e355415a878306ba2b3a2ecc5eb0bc217642f38c171a9248a44128cae81cf039c11ac23519a9039e318808300ae339c21c95cb263e215c39288b1199e10e4ae581cb039200ac0fb80e7038e00d404587db23ee38cc314844709a203ac14295c90a463f6a073c0e71a611c9621c80832b961c9402f805b18611c961de84390106572c1e382cb198e072c0e48857005607dcaec863100ae339c98f869d0dfa1d52073c1c7039633f439280e72b91215e318805719ce4c7c21c80832b96331c1e381c7077a072c02c807f00f60b2c3b28df30eaa0a7412c80eb09a2215c01a808b0fb61f648fb8701088e570431482251862142c6a44857993234c46dc8d850d224a4a3b2c69d261d1d563aa870f1b52570401a8dd48eab071c0e58d1d1b7200ccae4808b050a1f6c07591f7281d1c9667e8d3100663514a0646318106331c11a80050e4a016400f8dc92b9601fc03d86308e4b0014042872500f6045a392c00500b208d4663805719ce301c392802f01161f6438080591bb24bc469a8079246508d6041805719ce018411a802f0aca1d545fd8c0b04b2303460181b1011e1f6493f9301183e1a6c2838bf7182d1d5611a8033197e339c0418235006a071c0e5829d173e03aa2b2c033006a071c0e581310aca342c27a8918846b0184041805719ce071c0e58755115a08d409884f5020603ac142829d2b4e57243b24235915a1d542318cc70106015c11a8ccb048607e406081c9039601e4015843712a2018404587d924fe1f6c8fb8df9174636a47ed868f281a19ac61a8468846b018442b8235175e01dc04587d90e0249fcae084690a0e3524a328cae846b118c4d29233046a34e2456c75519ce015c33686c10d321b6436d84f5050a0a744568ce709f213d434c86c100c21bf4155896f05925724add8da892df339c27c8061011657243ec8d310e0251aa456c0611fb6022c3ec87010a121bf461682ab059251ac67e4863850a0a7466795c9197d1f7600f92a08eab001467380570fba218c03b8079003a19b434c801f0d821954030808b0fb249fc38086fd0df20aaca358c8f11421d546a848638d321b041e383bd2b6a49da15ac0b305691f76030808b0fb21c040028cc700ae218c3ee807d115a18a43478c1728d2090cad348ad80c2022c3ec927f08d222b465785851c1d22b62888c270b0a310a431c06101161f6493f8701000a01e403b885708d2218c9788c8f0b0a34f2431c00500f201dcadc48578d1e1a5c6a447dd88c62f7c6f9946a8e4b007400f866d0d821a6432a86f90bc20ef41e185e718250ace22391f124f104c625895a881cf13446494083801e001402780831abe04c400780050096020c62f804d1a02013c6af8057191635643e88d6a8107003c002804d0096013c01680570106039c159872510ae09344318061186e22b43b287dd2b4d1d963b28db8915b003c002804b18fa144461247dd918206ac3ee881290c736946358d0f129e362242bc00f000a020c1598103136d1c960078005009e2f42159c057001e00143928ce681cf0acc041800f000a339c02b866d01ce003c69a8d49175e2f12159c083001e0014027805719ce087402f8bd105662ebc6f988570fb21c0497882250d2e376242bc02d01150ace0078725000908d602f821d01161f6438092f114ea5702041c00f000a015c0428083043a0acc02f869d009a012c027802d002a003c00b8ce70cda) (q (ReplayFast.packedGroup 6 0xf7c1768426aa6b0ffc690552d860a0d7aa8fc2e10456101c70f54f585c208ac20391e49a030fcc68045538aa61cba46cc3f911b20d32a76c5750aee1d0422e51278e9a449aa75c79b060e0f32a6cc6470c9a1be2a67d1a9234237522ecc6bd0bb152e61c383df05da54daa5ac3d1232d52be1b58b56a94f0dc493b8c5aa8b307dc0fc826685eb0eac17a945895fb1bac3778afca9270c0c1b0548b90161c046185481870e0d7a2a5c54b0edd51fe02181c09c271024709442388020dfc21154778d3a1952602c39d1ff11feea8f87fb180951c635e826c8f43101c11582e706fe51c440388eb0f42550c3a486e52abd51c61bf82e707fe4eec0f380ed02de51aea358a74a8df10243ae87bd0f6951ae1e08bfa8fe31fc43fc546586062feaa2cc35f043a0ae2a24c3f929e9510e1738428a88308dc16554278e764ab2a10c2c126c50afe8d491a11bc20f046ea42bb857e0e9c15d541da402178c93154138e821cec687540f87b217e409f81d2a81b0fb420b4dd587fe375266dc3f719b54ffe34d876ea7eb1f1c0e953e98e8219529f2c5dd09f91ce621e84370ae51cd6026804b065918ae39c862b0e694f861f994e09a1f1bd468753dd801e05929e3c3f917ef2fdc3fa53bf87fe079a9ddc3ff03d115ee30185030bc615ea9d4c46520694e760ca8f8ca73346ac930538387ba54fa235c46b097d4df6339866f06654da627a86dea6cb1b9407682cea6b31524900c44d2401086633a86da82b7056c10c83329a0334048db471b918a1c6a9a3d4eb06914696aa183ff23494d0633c86daa65b1d343d3531f85fa1d0c39e8cc2a5171e7494543458a92180c226857284e3468413886e52a8509c63c983f7235246840f4834501da09c44215317a342550a138c27105a14c2e30191ae868b0fe43d0834503cd34ae3cd8d2aa463180c91848298c0e0f944145193a3264c161e98418a607200c3f8c7f103694bae0fb81fd065d4b563a2860525a937861ff8de0a5cb0cb433e8330a5bb09cc94952d582be46ba95fc8eb0f4d01ce133826f00e6483a149c7fb05254aae33c91dca54701dc0c852a1880a1ef4aa4529989aa30d20d9c7f90fe206ca949c6ef1a714a261c98c56a4ef1fdc20b52738bf249ca93ac5f907aa49ce09b81d2a4e3191432586f8a4d31a9437d4f318e9237ae0b78dea9e1f3cc41a18f0ea4af153c3ab873d1a9948f607691a6a4670ffc96a95429c3f0ffc70f522985fa0d7278ecfe71e3a0adc8035227855e41aa90ac071032148461e0829ea39f0ffc61b817f25a90c7e18f83cca39304bc0e04f15834a3b2a722c2fd0eba0d7a720c6bd04d5387e13c82cb23ca03b43728e1f03d1085e10b896e9c7b100c176919e9c67468caa34e2f85da10a2715d0dd21b21c1486d4e2788f61ac2711c073278d387e8d19542869705d41a54d198c0a3462707c2fd1b92472c3cd8e0e9c2f4a7439b4e138eda1ee2707c2fd2396101c3ce8cc29c131d140ac83329c031a843b74dfd8dee49226fcc3f11be7371420c4d019a0223b26f5d2d50f4137868d491a10f4252040f34ddd8ba6178c2814dd983fa35026ead543242a07a26e8c0c10d9a4fa26e6c5ef238d37261f182170e860cba6e2d1ab03cd37062a492ce9b7b072417f91c89b731ae43a1878a9053056cac047fb90521fea6d8c44d2b2536a60a4815b005536963fb84189b3f05bc0e04d8f8476070a6c4c84f1b0b46a492f4d778c6e4cb26b9c3c107660f1c6984a2982fe28a26b3c3c107660cba6b1ca1102ee2d426afc2fd1ab308ac1af4d5182f23e326a6c3010e5d3526180873d249d35163ad93649a830bfc0154d3d8e861e1a69cd25f07f654b2685c0c103c51dae3b58d0a9a6b013c2604d31a3ae4efc1e64d2b86020f32690d5ad24c1104e8d584129a3b013c230431d863a0f3268cc15f03c5344e19182a29a1f1bdc32a4d0b8ece1952682c27d281134063eb841699fb46ec9ad4cf98fae1062671c809136d306e1f28c1a99b705fc0f34cd58bc613ea665c1590af1331e2268578998719543b0823906bd32fe35e878e996f0fc420c47618eb21d8432a4caf87ca1072654c20904dd32961fe94ce8adb178c2b64ca1807a51023d2c7930f4924662408918915b00f44564c9d80be573264cc1091c79324e1ed9492991f017c70f4c8b891a38ba63ec49725d531ce33593e498031d146004c6f8cb64c8a318c6690c6131ae204954498cf1524ab14c6381f655d262fc5212b15316e1ec94b898af0f8ca6c450589461412627c03d2885312e03593dc9893017ca134c4380724e0a620c03f27c130fe032930485f707d417d427783e609da606c2e1181930ee1ed8c04986f0fe4a534c3580825032618c06d28d530b624c930a985700fc9ce4c27837254d2612c07128ed307e1f3948a98371814a5748a180d622820efc3e103bd13de33c84f6904b19ec4124c17896a4e62609c08124d1304602a92be981f540c9269190981b102c37b822f23c9302e2f98c078a5e185a602c5fb2b45300e2fd93572b451c76294871c98030bf40af931697fb05bc9bf4bfb84564aea5fcc60b08121ed25fbd1a92342079c1a187a297e71d142bb4bf181ba54f25f3c8a50c292f8e06f956697bf05d48c64bc58eba0d825dac5f50c292e862948ba0975f303c60685ec885710ac0f34ba787760ebc17782a0974b) (ReplayFast.packedGroup 6 0x3b5a003d6b91f0e09dc0038e551c9a00dc31894751022002c1ba40078066001ca0542779d9645247c280611941002e1f6881111961fac4058669043a1d240038bed1d22395472684110ac622b414487370016047c17c86331cc60d3411d8839055609dc3e6400790260d9440887eb19163dfc4568007194145068be8ed9091a455275fcebf22824524244915ea283123424f91409d7f3b2c75f84851d6d5ae6b5c8ecb035e3952b5cc1b103563e12841ce7d211a123484156a5ad4a450488a849122913e1e18983151f0d5ade87190cf08fe4312b5ac499006a42b48718c9d1f995ace88a849922915ac67ae84991e85447688e8eab1d96124475f511dad62127c24c911cad6344a424a915ead5f5abc765848322515abe23f848d1d555a96b52912908fa457ab52c463090a5a92b40d68121195ab68d78470a8c70ce4a3156ab8066022ab54c05f01154a7e34b929ead4f1ddc3bd901ead4b447423f9140ad470c541458202a1ef43dc89a907f1f7242740d4833f062a0dcab50c7370c5e4fcab4fd085220645d4020940aa53b4a74103569d88ca3abab4dc315224943c687c90f109323a4ab4cc075244136966d2918ead2f1f1cb4ac8a723215a4e2d78bb4ad2317fca8e568f8bfe1882b46c6030a055a2e743847f1d1157061f095c0ad13178c2ea8572ad0f044421453dd80364f7274ece9d0362126487b4e9d9d563a7423f81a91d6e4d147315685890606948a493451f995a0e4478612ad03420c23f907eacff05d41fb8320acfb17f48d7559b8022003c0529346a69f566c36c879d269d4c3698681e6acf70b7c98254d185fa0deca68567985da0f7c1c05677a4b21862b3ac36b082959ce34e8470ace3493430c566f81ee5312425c79304e6212caa3529381ee4a4ab36c3d903a5596e1ff81eaaca70ff45734e4586fa3912a75c39d197d3266a2a8c98991700cc645546587aa596a9efc38528c930061f28c008c6300f4318455387b24f7a183c3070aa5300e1e380570d9a0ed4152481780da205a5cfc3ff173d2d7e03b92b694370f6c60142ff88a60bfc0154a1794362d7c2de8a16943717042dd8a1a959b0fe456654e787aa594aa36c1c929d5085e3378216a73f1d8c2d14739a9ce18520b0c7450e7205849cf946d0af159ae1f983ef07da2b5ab34cea309263b02b33c32f2ccb46f4196566387b60752b30c18b2665597e9269542acbb0ebc1b0565b87b62a92b2cc23b0f15595eb2b8b7d0b5e2deab2bc5b50b762e42704c3951c11595600c800f01d5594e93b81d4a7cf05149f3565187e22e8ab27c07d256d59364538616ac9757f430b56498d561952b23caf30b5e2bdab22cb6d0b5e2dc2b21c04f08b9347627c8d1c85070a0c36556418c6e11dab1fc5e30baa15dab1ec3db03a5539ea7388a4ac770ee41d7832eac7305440e25637824e0592b14c1f72c5158d61f987a4ac6706c4a3a52a587ba4a92b18c5f514b934661f28d1885ff153417f473f86021cfab17c49b222d58b60c885a4ac570f540ea5625ac4a447c2419142ac5307ec1505627ac4a3a8c2408eaeac4b123c24d9108ac471b3402b53e78aa24f9ab10c66f0ce60cbab0fc67108bd58762f88b6ca9e70fe4a79834cac3746ac9825619ac32289c2db8b90ac3316f42d78a2aac2f17cc2f889caac2b0f946ec8331065e07dc6d4561383ee07e4135560583ee5812b08c45d002a19529d1c0db00550bfe17f93a2ac1f18fc32686e0a7cf0bfc9f3493f8c6e24faabdd57b03c958362fa85f314c51cfe39f92acac1717d42f88a68ac130ebc3dc5607966a336c5b8560583f20992b01d13722ae123c75c56018cee116268ec6771a391d9e20487672a5957fe1ea83d3147557f63ff81e6864355ec0f3431d86420c729dac79905fa4ed2afdc1bd0646070aafcc069095557de03b8079245157d61e9895aabe717cc5b34d41a3ae35041e655f180ea046aaf7c2b1055a3fcaad9c2092b65259e06f8966abdb0fc4af5c6170ffe07a2af4c3fb2af9441685a9097055e4412af3c5f30be22e1aaf2c3f12af9578e43e86189bab46848d4827905ca101c6ea55db8c0a307aae8d40f261a336aae7c01b001e05aa9f4c73b27d1573661d87f7260955ce05495728ff7032436987faab2f0fec5d1471b8e3623a29a3d203038920b61ff8175268e498215cc6ed05ee0fe43c982db2b2e09cc4728801105a1e9c0f383470571192633a86490db1572e0c3823706c5358e33686750f0d28a65148d6286970fdc1a551f1a3e22302633c60518cd571e046880d24f1570630281e0ab7f0e1c115936314e956f633c821aab7701f490744fb9822086c33c84fa945305d451454afa95e2caaadcc0e3029e076aadac21b00a20712396c72d0611527e1ec949eab530e740e1549f8bf2527a717c3971c5d0396303814f01c951960c1946490ab215461b54498e8a5342996c17f28910afe1fc932c83bb101c15f40e581ca0772ad3c84f23424f82ad1ce8d1d1e122c744472b8d4e1caa1a5c80310760d2a5acc3f707fe2d62acbc27307ae1f321a5c2f706da0d2aac9c011004205a2798c6ff0d59209e203822b07fe2fec798835e8523209c3e6830f0521562e5c586d3158146b68d68416ab030dac2095575a3565032ab1c20d053d557e80290070e0a400aaa4c75b25dd55161ef82e3084d52fe3de94beaa6f))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c28c4d2984ae094c120825b03ee22dc6948d711a5a35746ab8d811ada1a2c9d08d7d0f3a51346b092f7115635d4350891b1b0735ec3858d689aaf1a2c35892f70cba35d46b08661123635b46b493271aab1c2c6b286a31af534a612d824104ae22dc5f58ce49a4f06dc0918f2c99771a8438146618f3a1e6c0fb84370cfe1952222c6610abe13542224bef85561c0a5f5c0470f3a1e6c0fb8beb08722fbc33f86550d461c4c38687171c6249f46fd4bef88721e743cd81f717de195434186a3275e314e3868dba97df19e433e8bef0d161c4c6a34bef8e264e8471a4beb97de2fac65d8c531a4e369ca268dce9a4f1fb43ce87990df21a846e193271b5d32ee6c587ed1b0d3156344868b1a6d314e69b87ed1a652fae3ce879b03ee10dc33f86550d422fac3898d471236308e38b8d3a97d7308c5f587130e2e314c9938dd71236372a629d0671236380a5f5cda12646196438b8bea98471c4c38b88c897df2fbc610c70d1bb52fbe38687131c621fb46dd891b17db1c5c6fd4beb9b2e246c6c648c99c1a246c6f648ad8e024d546a585111a6d20fe69f8d6d26aa311241ecdd31b66120c5ec48398cba196c6df481b8d2e30fc8dd8082901f0a2c93c47f18032133a3f6c65d09024b0a3f2c3e103b51cde2af86670e6d1dee2c186930ea51d5e1fe925f0de6201c95f462f826e1fc4939462b87e249722cec0f725b915960ba926106da4c0a13bc0350cc61122003c28b2b8d000e3bb8003000e093c7fb4007800e11ecb53877b0eee09dc74e91292d0a3b2a13bc777000e09dc17cd6af2d663ada13bc7770ee65a9c00380032d5e447413b93fb1cf200d424c96b122fa42b4a3982430fb64234911940a84ef44d484e8eab222a090c9fd907f1e8600cca39880d2815000e3bb800720621ddc3b996a7000e1dec001827708f6126423f82f9268a5a9475b915504b60984333855f2d025adc02083152816202c408870111961cdc3178c3f020e3d3a17cc7770ee65a9c003877b000609dc24c856505f2096c73c45658eee1dccb5380070ef6000c13b847f093245548b596991db10be63bb87732d4e001c3bd800304ee11fc2af85652d023efc18a82f88acb1ddc3b996a7000e1dec00182770abe199c24c856500820c54a0582f9101620447e28e630e02232c9fd82610e6e3c647d6862f187d15963bb847b0d3611d473e4277843a11ec894917d22be09dcb578ecb229200d4b42934527f63f34b58833f2d6a51d412a908c84ef096c130908d21c60104a05880b0e0209dc9a291490d2e30fc1bac1071eb909dea05880b0e023f3444f833f00d24524a3a822127f60ab41ba400388f6147488e96a504b609841279389268a15fc13b8003225245f484690e31f9a010419f80692816202c38092f1044245ec15694551eb9000e248913520fe43dc7dc883d067e01a40d487ed000651d213bd09d092242b2003c777000e09dc2ce8565215916762ce84850c563afc127909e8c571d9424f94151d0516768528565849e505475f4277800e1ddc13b904c85f306a431942778eee41643bb8277090a410213bc0070ee61ddc3f282f904ee381470d8d27093e096c5f542778eee1dcc00382770fca0be423d93450c565a9c35d869b0eca1674765908d034a07dca1492250aae18cc18b85651f0916763bb8773000e09dc3f282f908f64d1431596a70d761a6c0d4859d093e3f6c0fb9429244a155c31983171f06159623884370ac9167613b87650eee1dcc00387e505f211ec9a2862b086e5a9c35d869b1cfa07dca1492250aae18cc18b8e5508e215963ab859d0aca1952319c33f06e620f431987010c591f968be916b093e1d9476c42f9ad4e1ddc003847b268a18ac19f86bb062a19a43b282f908be155c319837303523c52319c83f107a232438096a08c573f147e6849f0eca398a2b2c4c90add0be601680532d7251d213bc007086e11ecb5386bb0ef61dcc34d8777076e1e6c3ce8e1d1c96381c32a849f090a07dc0fc92eb17de37a46948d5727124d1418a8763197a0cfc4c04007886e11ec35d869b0eee507c00393fb05f209dc1df83b70f360f243ce8c550aca1954b088e4303ee07e427782a71a52355c16a8e37051e0adc49e427785f2001c9fd847b268a507cb5387730eee09dc7248cbb1c36314c0d494151aaa18ac5f5826100ea0012315c33f005e3274a3a8d8304aa349a13bc47b000e09dc003847b0d3617aa17cc007283e1ddc17c94151de50be6a0f87771e0a5a9c23d8007268a3b840d48c210ee63c2c611833f04ee00b402a94751de109de13b86bb0ee61a6c22f845d09da13942b796ac84ef1674a5e4007a83e5a9c35d87730eee001c13b825b04c2246c17c8f0b1dfe3bc477b8f091de60c5433486970516080c4058701187e041c76e441180720a245ed800b0fce18a440993f686eb3d740d48f1885f309dc12d877705f200e47f242f98d7611ec13b804908be1ddc3b996a705f241c42ab831528160d3640888cb0c550be612d87771fc909de13b877720b2123482042778eee39e2005cc3f17b61f9440d4007a83e11ec12782430492420c8a0800700a6117409884d1001639e40d890588017002c019940b101e204c3f2836504ee018404342778066433c77f828924f6021a005ce911c9a3b5410282890072203ca3a87e506722f6c72793c90e12) (ReplayFast.packedGroup 6 0x88c12a83c5077e0d74035802d0cc21a6c72c8acf0fde2f645df93a717951fbe56787ef11a52b3e3cd8799195632e464f8c9b18aa1dbc2bf846925e61fb23f7c33f034a1fbc44f93291ba51fbe3cd8799103a207c3f7836525d202342bf80350ede370a469cd43192234dc69981a510831974a29402d80d6088c12a8683005a350c5df8c911a6e123c46988410fb1234e0d2848f011d210693f92bd1a7d00b6035822304aa00b43508e2d17d232e46f2848f265206941b9d467103d00b6341806b1cb2088c12a83c5077e0d74356802d067e327c6588acf116e1c043778c30805b177c2f285a50d064d6c38088b7103a210431b825500d61e746198acf11a60aac17086db005a2ce45ec8be10e0a2f72016c68300d600b45ec92f717b900b631b8683034a4714016837298671a0c0358dd318664e846f487711bbd30ce5e78c298946373a469c68326b61c0445b825500d6234c5674b3980d606942478373107a0c2c608402d861600b410d4acf976632ac24793a1197a1dc465a48d38f322b3c23d88d316722b5c3758e1096731bbc7084acf959e2ce45f08e25091e2cf259cc7990dda2d5459c8b3e959f2b3c5698b398b0a16b6705848f17ad088e035826d0d6a07dc1e283bf06ba01ac136867304461e743cd86610b5a1952507cd2f192e362c4518da08b5b10e434d86bd0bbe179421c85ad078a0efc1ae8799133226f44e3874d1b42354c19f8cb88d371a6c5eb8dcf090636ba34dc69b179612346d3469b88fe12645e742238f3a1e6c2ef87990d361dbcace865480d70904129825700d611ec1118b39141e523c1e283bf06ba1e6c2ef87990bca16943b786a1185230846b24c29891630a2507cb39044601ac12b82530482096c6198c5508f622b45078dcf2852362c69b8c9f1bca161c96c8c6d0ae21e2a619cb3900d611ec2ef85e50b4e4e2a5f5c70d19dd2ce65f5806b08f62ce49a284390446095c129825b0f3a1e6c0fb878b0cfa19543518c33092e30a2619cc531ac12fae59c822304a619843518beb185335b43868e1097d70f241298b390cc21a8c035847b008e19fc2d58257268a088c12d83b7093a30a448d88cd054a2faa614cd6918471c346fd4beba47e086a59cc25300d62ce4111475f8ebe168a59cc8ad19b2283e24584871ada1c4c46448ad915a12042458dae915b373c24b8da6888b1c34721422384b63392035c25b00d611141118dd2888b01ac12d8d290e02095c6c982411a86094c6b88445195649fc3cc806d0d2e30c4983929f25e230fc15583391b1a15fc97a8e248447096c120825304ae01ac6b884391a521c046c98d43088a32ac3ce85e90796177c2eb81f7115a389434882af0446283c1a0872b1c59283e7128d710cf21c2471048ad88f2386a222c79d0f3201a49f9833f25e21a0c1108bef1c4901ae694870104ae094c120879d077e1e641e28cc917d622e48fb8c2306ba01ac3459355115a1e6c2ef87990bca325c6148ca700de283c65c8445193e1694036876f25e21a8465844458f3a17a41e585df0bae07dc21c86a70e56198433c867d193632b465a8445194612b496b4a0f994e177c2f2874906824c9c2d38223193e0abc9d98cb0915b01a49f992db044a4bc46cd8da1055632ea035c241078a0efc12b8c2306ba094c6948cc924fe1e6c3cc8c91141e315469b806b114211a46a9857f0ede1a844568d4b1866141c0838d3a941f308c1208c9104ae34bc1e283bf06ba094c6948cc917d622ec44981810bbe179469386a71aa634fc2d385870686283c0578b389a4f355c21c879d0f3607dc33086551a6619f46a78d271aa60d0c39187530b0e34fa693c79b0f32349c3b74d5788721e743cd879903ee1a0c34386610caa354c699867d0ede353c693c57f1a7e157c0d485c498470904129825719922fac45c91f718461a0c3458d2718a9308e1298d2919921c043cd87991846355c9aa822526b60aac19c8d8d1c0e392635385a10edd381e93f870125e24d6c19c822505561e6c3cc8e070ede1a846774e078f3a1e642bf84691c0d363619c8d290e024bc493f82571b1a36846cd8e1b1b164c046c84d8d9a521c04978927f254e314471f8e1b1bca4cfc94f4d57984609041298d29199249fc6ab8d371b1a39243ce879923d139266a993011a7d355e12082571a5e094c6648beb1176224c45c91f7077e0f146ab835f1a4e18dc7248c5d1c9a34cc25485ab0aae39fc2bf8d3f035e1712726d2fd1a7d39260388e37836e4832693c2410872011c3ce879b0bae17940fb86610caa34cc33e82111a9e30ac6938c5c9aaf10e43ce85e90796177c2eb81f70d4e4d1439586611a7e12b433c867d1a6634ec6a384451a9d308e61184791aad381e65d8dda9aaf09046ab4c238482308c6abccd900da3312611c24104ae094c6648d571846381a6c6c70d1a95308e0838d8d1845386e12b843904b61e743cd81f70d46546432a4d8d820e386c38b8d8c9c370d0438b8e029c0f355c120825304ae34a46648701198a4d5462883411871355e1e283bf0482095c1af82531a523324380879d07921e646ab82cb1c0e386c9aa82af1c0a313270dc79d0f3230cc1588e051a95381e0568ace9aaf090469487011aae088c6624e058d461c0a6abc241198a02b4120825304ae332415783c5077e0d7c07684630f322cfcaa388e90faa)) (q (ReplayFast.packedGroup 6 0x331214bc05500d61abc1368223005a07dc35b8d3300be0a5c9898701116e20f42518dae907b1a2c97b8acf1b6d0a5e6d3879b0f32370c14b85a10d4e4d1432b876f08f64eb235bc223005a197424d883d127e1adc8fb88b90d62513c62a84791aa51ade111883d0936197435b8365117a513c45146b7844620f424d86b717ea353c6158c5c97eb017c62987ee8d6f197401a849b2622155c0168223107a24fc0fb80510246228c02f86b70fde06740b4821119b21e742f483cb0bbe175c21c872b1c3124fe24d865d0d0e1ac445c88b723ee1c0498988a39a9e30b469f483d893619743cd867d107a1a1c35888b9116e22f48fb870106ca4c4498985570e8e0cac62e81ab011d20f633e849b0cba1e742f4879b0796177c2eb81f7114610e432a872b0d061ac445c88bd23ee0d94988883d11c7155c19587469147126c32e80351a6e513c45e83650d6e373a41ecd531906017c0d587ee852f1e742f483cb0bbe175c6e18da708721caa02ac22300d61abc136883d114601540168bf50246305414b88e30cb2196c5678e3491c700bc247944f11c622f40ce81b106ca205ca178077188901565fa857100a90a5e111806b0d5e09b4451829718e206c467042978cc2196432d8c1d1c6a0a5c27c893e98e3088c03586af04da20f44518bf5182a123c638944e982b123c69f81b1182a00bc5ff8297250e353c4638c71a8ce22f260acd3f0362305447182990cb64a1c6a74bf597ea31740188acf18292fd6629848f0cc21a0c3cc8bf518ee123c0188c7518e24c9c64186a10a0e31fa5facc530cc21a0c648810f17e93246247879918ef238c8e286590dde0aac37f8acf1c610156231867f00aa1abc0358461285214d425f4c53836206ac63a4c159a7e351c0d8865911c52fd6017803117e9228e41e806b0d5e09b41118bbf00d619845eb848b264e2fa435088a297df015471c483d8cc201ac357826d107a2f3c5d9c6a311472ce45f0483d844601ac357826d0cc210fc567883d1a6e375c02f86590e0a376c35088a31bc920f6330867f086e1e742f483cb0bbe175c0fb872b0d4620f471f870520cd20f633086a3087e20f47188d4b0cb2017c451c8dd0946234a41ec67f087e1c143858bb31bee4c4ca12881f182a0d940178e0d0d6f128c647422380d6088c6c386610d6e362c34e86a304da20f46c946b78446361c33086b70d6a364a35bc2231b0e19840358bc71a5e017c357848f04da1a0c3cc8acf1b2e1c146cd92f7116e1c0497142238446362c35b8d9300d62f1c48c8d908d6f01ac5e382231b16120c69783c9077e1e640fb82550ce6357445186b70d320b346cd82af141f1bac57548a39aba34bc3ce83c90f360efc3cc865511420b346cd82af0dd625f2450c79924e11afe1e483bf0dca0abc16686bd12d9088e3ce879b03ee10e41118d930ce651da111cd2f03ee00b40358bc700be088c6d084390d5e09b435f86a3107b366c3828acf1b2d1afe32e869500d62f1c217805f03e21e743cd879903ee195433c867d1b2e3674a238723117222dc45987010d7e08945f78d9a844710e43ce85e90f360f2c2ef85d70f324d142d086a70e5611ec3b786570d760ce41138d92805b01ac1118255005a2f1c6978d93192e017c345883d1b4222844518d87275e22f41b287ef034e3642451c06b178e09546c988a10d161e742f483cb0bbe175c0fb84370cfe1cac6c588a3116e49fc95e8d909147177c0fb84370bae1e742f483cb0cfe1cac6c5806b178e09546c988a10d16283c6ce88a305324bdc6cb4a0f918e3642451c5df03ee10dc2eb879d0bd20f2c33f872b1b164a1c6328031014e3642450c49b091e361c6c586a70cc120f6035802d178e34bc02f8c97044609546c992db103e1c041b288b7107a22842518d90914331bc6ce928718ca00c4a11483d844609540168d9300d62f1c14c8d971142123c41e8d8a91431d24507883d8e4a1c146cd447389ba111a016c22304aa01ac01688a31142350c655805f0d2a4c4c0d2881f06ca314c6d98035011a11ec41e88db061611cc177956d043638a431b944b116911ce007805118ee11cc96c4c5384aa350c0d282ef18220c2c46d48a1844622843828acf19d52ece69d8d331a6e37bc6a348a1805a088c4518687159e2ecc6a38c911a96196464f86b1116e49fc4508c52993f123c629c7251a6d2ece567868700be4a9c38088b7176632c465692f7091e1c9464f4acf8f3a2b3a5d9c05f254e207c1b281a5011e069402f92a7103e0d943f784a3091e234a392c79d0f321c92469cdcf1b5e38443518660914709540358bd9177e2ecc4698b3917c21a8c5e788a31867122c5eb4b398f3a1c145ee8acf85324d02469d2db0e0222dc035879d0f361e640fb866117961fb45e784390caa19e45ee870509571be45f0402d84460954035802d09562f645df8bb317d21a2c99486a70e02198445b8bcb24d62f5a255c4390f3a17a41e585df0bae07dc2558d431922354c02e81a50d4e1cac330867d1a66353c3f78d3f11a61f6a255c4ab0d4e38b465c9329034a207c1b2808f094638623f7c49b286512ae02f84390f3a1e6c0fb86610caa195c33e87ef159e1a2c02f84ab0d62326c65a8ca711a622e2567c7ef195636cc71481a5006a02343ed8e0b11a747dc61647ef8fde36cc24c8e0a8fdf128c24d8dae805b) (q (ReplayFast.packedGroup 6 0x2325d6c4d72b2111ce331847296732ce47c88587207d2ce62c285831f392b3e2848f26937b199440749998e2a45b24b6cf250a12410a49fc0410891238e354878a91bb12a49c548d386fa48fa451c61f0f8522866b28d810b0635b2420c1b111b520e63828dda8f230abc431477580be4ff2395d3a525011c7e3ce83c9077e1e6437c86ff0d4a0b2a381cdab0e2e36ca239c03b08e51b8663d871318c11afe030803103560232356c79d0f320b0c93446618e3e4c5c46144ab891a3382192cc33179d0a5e2478c2880d7373c705848711910026004824300d60a5c6e9823d1aca0c946104297801208f412181f70d560a5c33c8ce50cc21e743cc84aa8cc335d43ce87990e0a1be46bd45698e2637da255c7130e1a1be471842978f3a1e6c21c964880d701ac14b800904862f6411e8bc30f3a1e64386936b17c10a5e14b800904863392192c79d0f324daa14bc009047a1e743cd8689091e0a5c21b867f252a0c943ce92f7095615a43868dfb1a2e38c22b4c79d1aea345c6b444ab8e2e1c2c6bd432580120a5c33086a9116e49fc670931519ed0a5e2478061001208fc1928d870fda00d414b4325864a123c3448791095600d448c884103561fb445c88b723ee49fc35b8c47064e17dc2b4467d865613da255c3251b7e19f4004823d1ac21e6c3cc87131b6e1c346dd92711bcd11163cd87990d520d6c3b7432599a6123c030803526a20a5e45e8365011500b6028942a80133314192806b088a22dc380802d04a22f0c0048bcf00da4bc45f08703186107fe27b811c80130c940358297088a22dc380868b0f3a1e6c0fb843903fe2f5c25586a31146198432a82ab179619f411280090abe2f92255c32500d62f84016825117861c3414b41ff864a01ac0168251052e0e4c5eb847b07920edc24b849d17962f4c33f942503fe3042222c32500d611145e5867f005a09445e182970d161e7425592f717ba1c5c36c84ef17a512ae192806b088a2f2c016825117860a5c23d87170e262f4caf08bdc888b01ac0168251064a2f0c14b868b0cba1fb43588bcf08f61c342558be0864b0a5c01686ad103247dc19286bf052e0c9441c82970d5a1c0445b943108890c9614b8445091e1ab438088b7103e0d940168251064a1b849a88d7c8dc300b414b86ad103e0d9438088b7088a123c192805f28b61c4c39588c7183a1b8427b8e348e570a5c961865b1c290c9633f879b064a1d1c2b8877f11423872222c6ad0e0222dc40f8365103247dc14b802d04a21114395877491431414643472b8e561982222c4450eeb1afc3ba8d611ada30b46be47759072513c251849b0e1a234a35fc79b064a19f43a385570efe371c35bc65d09364c42222c51d0d6e11143ba46b78d6e111635f877f08891ade34588dd0d6e22842528d6491bb389caf048a18d6e129441ec7131bad1ade33f83c9076e175c2f29429119a15dc15286b68e571cac38b8d548e5735a46e586a318451ab602f8297005a094435684a30936123c3954445888a1c946f447758cb2196c71a8dff1bde377a395cd6d25e2234a356c297005a1ab43ba877f1b8e00d43954775852e1ab43ba883d00be00b412882970d5a332445e8365116e49fc97893550d164d6c19c8863055636ec61e88a125b6326c03b88a31b4e4a7c2bf9235011600c463448a38f3a1e6470248a19b761e743cc8cbb1b8520f614b86ad0eea22f41b280352d511dd641c944e8e5719743cd83250cfa1d1c2ab844923d6513a356c02d04a21ab466446bf8cfe1e6c19287470ae231842828d6c8d5b017c14b92f10d5a1afc5f646e18cfe1e7419282091c6a307427c86e08d7f1cac14b46ad852e4d5402f92f10d5a22f41b2945b0d7e1cae43187038556435a35fcc4d02063062356c05f25e2198433f8437052e00b412c879d0bd20f2c2ef85d703ee1ab4350872b1bb6384446387751c751ab6389805f25e2198435686a30d7d1ab633086ad1bde38c235fc66110c60aac3cc8f308d6f0c8c60844ab8f3a0f241df87990d4651541658702852f00b412c8ce484474a1c3c5402d844600b467242238d6a07dc339805504aa0a5c111806b0f3a1e6c33086550956369c01a869b0d6e1ddc6f446b79a6e3794989881f06ca323c6e744ab8bbe0efc3cc83c50bca12ac24186b706be1afc35e89c713321d342d189bc8d7f354c6c083c9077e1af445082cd1c7e0abc4b646b78956120c2eb85e50eee1dcc35e8573137238742af8e4a895712ac6e187771b8d12ae6999313103e219498a8dae852f00b403581f717b2095433986b50cc22f2c02a879d0f3619545e18bbf0f3a1e6414b86bf09550a5e21f869a80ab1e743cd843928ed00b6111802d00d61abc1368055052e2efc5e5865d0d6e2f3c41e800100ca2eb423c8be90682228ca27847b167251545f048a380d62fa432e868b0f3622e445b91f70302228c2bf875317ae1c8c24b92fd17ca11245d8867d11c5228e03f806b176647fa41ec06b0d6e2f3c345879b0f3220f445b8701254e4d6c5f483391c9120f6035944d17ad1ade03587ed0cba120403688dd17d21a2c3cc88b70e0249fc112935b08d20aac19c857f25ea2f842888507175a04245e9429780aa088c016816f0f220a5c3448061091e334c01a865d12321fb445c88b723ee1c0493f9311088e11a42fb853f098a225c3e985932626) (ReplayFast.packedGroup 6 0x1b4c6494cbd8c96191465c86f897db181c5f64cbb87c2108265cc69b12ae27a2658c16f18e132ae055853a994f55d466d4c7baca246ac4a94ba19742594261ec3872ac9255e6518c2112ae26ba4f0c529187926be4d789e1121a31ec5d0c7ff1741328e3de9498993f05fc7cf4c9b8bea0f543154c91ad06503a610cc2109e522a620288a8925717d42f8892a91531ef4a91486f90de22a2643c4650a2530f62db8c3d2ca131fe2db8177064131ee486965113c131de92c841698d313149e14c578dca144a629c5f313a5313609c8564987b1ffc309462f82f218ba60cc74519952f56014801707ce2f525fac27301ee34e25f6c0df09f92f5606e95db02d2076a5e8c5232a292f3606f8d18979310e4014801f087a31a4b164bc58a7e338cb284ac786ee4f12198c3dd0661272e303955093870bf42048bc492e3120c73849058736462a478c97118ad1fde3fb81d286630bf41bb83309133226409b80c911ed232e61d888f0c3122664e5813712092076453886b29dd1ce61fe8738902322948c8480f881239123d5c0ab2c711deea8787490b521cde0b7918c8e674934308469b8d364bb429c84f28d37192c32286f90e6627bc3758c3d0d351cce325863d087610dc39985ff18a613f407086da8e6727bc375864b0c8a1be44e9852320911b9e30485a28d3741b46768c1889e70dd44e1442d97da431a208c38d25490dd61ba842d0916104421b8737204d10b621b841108724082208c37508fe125c21c8737206d0dd621b9025086e2f241ba842d0d36098c208825b0dce093c21c847d0082428403696a500061df48ae880f22b51046879847d21f90dd6399842d09e6096c8468bc910221eac399842d082210dc89491770ef60dd2408c733085a13cc12790ac8f571ccc21684f304c2438a399c42d09e6098c127825b04c22f2421b877d0eee1ccc85e90b520ee424486f90e1008201b4407473389e61ddc3be842d04c6093c12d826108222f2421b87330d2e01b4408881d1032488c3d5907d21e6449433296a28f5710b42798261049e098c3bb8bc90822096c3be87330d2e1eac036881d1032488c21b88111132041c79548998516020a40ec64b0c8a4bc411282ab103a4a9c37e9104903b192c32286fd22f12046890908520ce440c8ba8041101f313495347ab9792104421684f304b6093c131877d0eee1ccc34b8437187e206491187ab2d3e44823d5cbc9082210b4279825b049e098c3be87770e661a5c61f8819244610dc28887ab0cca0a2c101877b2d3643ca3d5cbc9082210b4279825b049e098c322877d0eee1ccc34b8c3f103a226432590792112422c1a090870e461d443cf86f88ef70a2c40d4733886e426c84b9075214e42a4855866b0082203c18a87231022232c39944f3886e10445e4842d209e1204890871311e11046216810d09e6413c5e6842d0222041c3bd84d1179210dc12d824f0f5640047738fed08223f723d5cf3f1e723d6476d8f2b1e664e34a3c82ab29151dee2798bc9085a10dc08381110ef6096c12785111e7e3ce476d8f2b1e6651e40368ac68ef72f445e444f3979a2f2421684370d5e23c42798bc909021dec3258645086e1c3489186f90f5644a25e8c5111ea92f36325863d0db12f2621c903491e31a6c08890d9090242f2373c439086e420234dc69b222e12048ab469b890e11f488f4667a17a120c863442d98f610dc21c842d0cce1a6c24684990dce43c417c80030efa444c88889e90e4612642468439086e16d42dd88b52132090c83d80330cd2502c18a8e168dcf10dc21c842d0cce1e0c17c4667ac4a12342518499221510b621c8437085a2f44b138bcd1d8110b634d842d0cce16d44f44693ac7648ea333c4392d3a10b64f0864517a210e47638eaf1792192c21e8bd51d92168c30686f91d8a1c8c3498667085a1bac47886e7119d2f565e884370872589c0018ec097a310e45e4847f1cd52f363be82f892af18344ab4bc9886e39a234dc43708721a6c5ea8bf5179a11fc2468bc918fd2f365ea8bf5086e10e434d8bd1179a31fa5e8cbd517ea10dc21c869b17a2126460c911497ab10dc21c869b17aa31dc63fcc1905f131ee21c8437204a40d42418e6e98ef10e421b8c771d463abc23e8eb898ef10e421b8c77091212548844c77887210dc88b8483226d2f5621c843717a22f52638c3f72c9531a621c843d273d31764e585bd12093156283906a98a717fcac64c3d8c96191437c86eb19dd306621d843d0c3618742f6477b886e306239bc4390ef630f4820877d00061e0c81e903f206a404439184991cd6096c7ec83150e6d30f63bd847f187a4162626d1bb281530f63bd847f0906000c3be87831cde415482b90150d26096c1278fdd1fda0104036834119fa502a3bdc439086e40c4810877d00061e0c816902f204a403c3918693091a39a41278fe900da0d049ad881d11321dea5facbf5087210dc61e8e9f090a3a8261ec49108fe3ab25fac49917e930ce0f981f50f9930ae175919c98530bbc10482a292af10e421e8956984310e421b86bd015e12f260ccdaf1b5a47423fcc7f9110a159a60ac3f3082d2fd621c8437093e12348834043808634d2003c665000d2fb6870858d1f5100fe01f866b23e2112a39bc66900824a7439b4bd980b612840454bb180ba2ec25d9c06100664a325d8c033034a)))) (q (q (ReplayFast.packedGroup 6 0x15ca20fc77d077e0edc21085df0bae1e643e1861f049e002420f86f11981107e2f285df0b4e0f141df8361192e041c20f46f1862a33c2340c3430b0e2c1a18bc0090d023424691831718b11a069418315063631922e3c6b52679131e0048d250626320a20fc3c9077e0b2c6d08c391b2235746978587055a2622192cc4310b6516a14bc11105e6228a0f7c1ef127108d6030848d0b8d07be0f7841f05ae002449a8235010a09a211ac41f046a1c945f54235883e08d414b8325115a147448d883d09161c4c46488ac852f107c0f78235126a33ec3bf87790e061a0445b8701052e2fa46a99355020e314214bc29700121a0445c88b72446131c6889439021a3022263d27f0e020b5c2638107107d131e0048583253e33fc086943917fd0a5e16b871e83df08d428e8cfb00121de41259207052e2eec5f48bcf03de197c3438431064a1dfc9618be517ae22e445b87230b0649fc0c088b30ea61d3c23483f900ce1bc426394b6852f481c14b8cfb0ef200246608cf719b2338432f931525e64c8a20fccc919f608d42b4841f12ae25f44d0825d13212686251848f0066126c6e78daf0e4a38444d08c49021231124d0c819244649e43828285175238324c8c79d17ae122c24b8bcf17961c945f0870517ba19dc68b497d8d161ac445e836512f209745db497980be5aaa4abc245198915a60048cc0883f1dfc381423599f624d411a8569083d24e649a8ce4883f107c6b88d69127212746b64939883e35c40048d030cbe34b4345877f0ef21ac46be8d81117222dc91187010c624b6c6308c95024606e438f8071070e064238fc00904d11c0e004865f0cb6348a340d44f0d621a1c6a94569846a15a43568cc88ad308d449a85691b0635c22b4ccfb083f177c2eb8799083e228a11ac935046a1a042b48df10e2a38822b4c6810e2e15a2340c2d70d021e7433b86da8d0300241e483b7053e4c746654235926a339434082d719f61c5c6118dab00123f6c3ce870317a6126c11a82850dbe08642688dff186a47dc45c8c6f0ef2380a11ac49b00123f6c020879d046a227426888130db2217433a8dff185a37b2381c71f00120f242f483b70bae1c0a38fc0ff0e3d1c0e27e93488d0324d4381893519f61a0438987151be11a066fb8e2109261dfc00b8e2100121e743cd86811c6a24e4341868b0caa07e46a349398012346c020872b1c1924d63c18cfa92571bbc3758af8923f1bbc50747dd8fba4862489c37118f51cd600b840704f20bf48e58dbd0396300c39a802b2bee5102442c3c107660cb2436c01701a64e8a3f2c01701ae4d823bdce67033e3da2399c0cf02c519e600b86791bcd1b7600992de89b31b7426c8f0109aa3bea26cc4d909ba445a36ed1591e06135c89040179842005a34dd5472346497a329c88510d9192e9bc88a68c8b09e417282d0887b2ee44a9443987a210e221dd1a923421dea21cc371082d10de1be8de086eb14c43999546802f0dd400b89b882c3182c3d840298be6303a00bc01712ae271c21c860f197a1bac3e1906c802f005c2e88bc9087226ba00bc017181e255c4f740258a52007e3759634802f194c014801f002e10dc21e80250c8a05842ba81630876314a322d617125610ee29a843a8c7b0f5460a443988720bc465e8cb90c7a191448686dd12f118f621c82f107be192c31e869b01ba47d436c93d90fc91a6e48f8d35126a1a6c4f48cb90c2e22948d4891324be24e2489cd35126a1a6c4f48cb90c2e229c3e388a5235210e41788b9f122649842a989a1233a264249cd1a12a0625f248fcd35126a1a6c4f48cb90c2e22948d084391272551c5cf891e926b10e434d89e90bde17d460f89348fcb10e4178864b0c7a03748fa8cbb17aa1f9436c8d1292f327bc4bc8e332775274e1ff8ba30b6e560a4b0c5f5181d257e2008d4292ab0ddc91d464588720f7c47084390c8a007cb3c920e921b100c17191e492033fd483582b71e4d23de1ef88e08dbb03b465e89792bde3c722b0c0dd053d13ce0ba8c70887313cc28e869b13d2158421c85f50c9618f436d895f2b0a30ecb3189d30182338a21cc4391269158634d89e912ae1b742b089da8dbb308448645618d3627a421c892b09e614742b08c210a6a1b7430988a70f8e22948d0893524e60e7c1ed94e112c122661ed92728dbb0dd448045618872308434d89e91a4e317400b802501d6192c31e86dd0052059421b88f711323dcc2b090289133192c31e86dd11ee3dcc77588990192255247bc8f70b7a1b4c4aa48f78da623da693c69b13d210e4279851d1a4d350e1bb94069a770b9c65d4ced871e4e0a21cd1f50d3613cc29d8439086e1af405684bc99d70ffc5d1484b87fa212a3d9c4050f6513ce34d89e90a5233ac67684f308f6134465e863d0872007c00b8437004a408c81990491a763f6c10d82f3015a0e2c95280fd023534ee61a804110be1f7c2888f2301fe56bc7364ced886e33b427f438187c20e02675c64b0c7a1b7469a8ceb208d34e63698ca49a6b1a6c29489e899970f246654d2981c213f24dcc69b13d124064dc85bd1201104e2099650958f0f7456347a587f21e92693cc5313a624d44af9683187533f610d826e97db030408c443b887610dc5f64cef87e259ea676c64b0c7a1b6a675c95f0da6274a671c43b086e5a32665c00905411fee1ed87fa9927) (q (ReplayFast.packedGroup 6 0x29404d802a914700d424a805f1b69033614680cc914302d402580168c8719041be82fd0c8618dc2d6485b8eba2fe242bc07b243520fe9aa929128e520f63ae9242907317c430a480d8a7e16423afc6090a921d7a3eec183030e21b23b5d5fd0c251d8636180b7099d005e00b91b08e9f005cacd42ff802e0bfa3a3c0172c291cce00b8dd88e63005c9a34725802e350238fc0171b511c0e00b93e88dc3005c98f46ad802e343a354c0172825195e00b8d308cab005c6b945e9802e383a2efc0170ed5175e00b8de68b5b005c6614569802e1d82263c017240512ae00b9204888b005ca80441f802e4aa21e2c0170ca900ae00b802a876f125494c43ad8d16017c32f8033075a4d6c1db808d06da4fbca2743b78cbe4bfa1d6c68b0cbe4d7a1add2190c82133a18bd221001e4fe214bc05f075a25e2119c60d0eb61ec2117c22f1eb214248a3422f8a0e142c7a3420380ea4dc20f7c37d247501ae024845a80ab0a5c903805480b300cc02e808c80ab005c101856900d60a5c0fc80550d5e07bc004879d0bd21e6c2ef85d70bca08cc9c28689083e0edc11786a90caa22ac32b8317258622dc93f92bd064e11a46468bbb00b20d6c71b422f802e17942f480090bbe175c9c2841f03f21e743cd87990b462dfc3c5867b252a195468f822f12a10ede14b8203046617942f480090bbe175c9c2841f03de01542b4806b0d5e0edc1e284450e92168c58e96650f15111614b8233001207bc2b4806b03f21e741db83c51a4a1aa4455832f163d107e004857f0b0616146928445191908ce00b81ef00aa0a5c2b4806b03f200243ce879b076e177c3cc83c50bca197c20f867b237a195419686830d521ac42d188b9244612ac5908b1d040e08cc01e8b030e9a320a255c01703de0a5c035879b0f3a07e42b4841f0cf619548de85e50bbe1aa42d1820309561c0c6c5831318d912ae2638da0883f005c02a81ef052e15a40fc86af0f3a1e6c20f867711c6195220fc1ef00aa197c14b820300d61abc20f8d971bae38d434492c3062a22e445b922324fe1e2c10392bd000232b4234857f0889107e00483c5076e07bc19780550cbe0a5c101856900d612ac20f83170d124b0c02988b9116e22f4911927f06ca081495e8ccd002e07e418a8c8b183a32d45f2807d024606dc399802a895700241e283b703de0cbc0358b1e840715a4035829700aa07bc00485e90bbe175c2f28d151b22197c2d68dcf258622e4911926d18ea46f470a84ab2816080c019803917ae2ebc123931d1ada0a2c706456980d60a5c02a81ef0ad236bc90380091a2a197c3cd8dcf18e64b0c18584ab117247dc911893f186a020c2ab87470cea1b4c706456980d60a5c02a81ef19f616b42b48cd3199a197c92286ad0e3e24646ef86e10082197c3cd91f7244624fc61a8083040e155c18587470cea1b4c6eb471f8bbe17945e78be50ee2168c5f487038b062df2356c6ad19b11b8645c93230ee23792356c7d1248a197c3cd868918e64b0c18588b9116e47dc93f893f257a155c3568c810e8e091c33a86e08d5b3224340c123036e011442b45ada40e0a5a035c29700aa1a0402a82970e06481c3578dcf0b5a01ac38287131c221ab46b647038946122c24e9207179e372c48d8dd710721ab43898d648d03481c456429780aa1abc0f78009052e09aa2e3c7d70abf0daca06429780aa1abc0f7800904ce33ec2ef85d70f320a5a255cd91062a385220fcddf062a362a02acce5083e098402a43bf96461b4c544405599ca33ec20f81ef00aa09241df877d17c90efe5df800917762f1c3ce879b076e0efc1e28731062a0cbc255877717d112ae00b874906820d7c4c085c680ab339420f8cfb03de092400484ab1a2a01542af86811a4501560048cff1a120f241df83c5093e12642468fdb1a1a34449fd87250ce21ddc02a8c2f05aa347c1af8d25056e0d044b14681801233fc02f8d090bd2177c2eb85e5269634343388681270a4c9c3bb8d248d03002467f8d09077e0f143bb805506be34941a089948957339420f8cfb03de092401984ab0abe1ddc3a786811c3236843818d528d0300cc34087770e9e0f141df835f00120edc197871f1b2234fc18a834116051c7e00483c5076e0cbc66681b10e3e0c5446d474f9b3a38546a78e47191e4a44989471f9a9e0c5492289851a6619c402a468199c2333401986811bbe34dc381d40b101a323a340c03300c2322c3ed87d9244649fca0593010eee391a2afcce50efa33ea255c4ab19ca1aec3cd869d0f3a1f72255c4ab19b1107e672841f0f3607bc3ce80172c0a171a20fcce503de33ec00483b7078a107c3be832e883f33ec0f78ce50d021df41db85d70bca107c3388049182e117c2bb81b712ce4b1220fc0710efa107c2f285d70ae6334c6788ce10abe2c6c23f921f19b11a0667d877d03de107c1df83b70842177c2eb8799078a17943bb83610b4e1f0c30f87030ae61a0438f8b1916022c3c5898b110e9a16c470c471fa7121d3c38f46818bca177c2d383c5077e0d846ae8c951ada1a046c0471f80120f241db853705be1c7c1508a868e9f17943be85d70ae600241e483b70f32228429b871f05420b7c53f8a8115162a148938a828e3f1e749bd47038a6e305a378c36f2a69107e185877d062e01141db85d70bca1ddc20f81b702464b140b48967182e) (ReplayFast.packedGroup 6 0x7dc0ea80c1119d1d5e32383e303f607dc07082ef053d1d1e1bc8d5e8c8f0d744ad82df0c1624c43dd885b13360fb4ae6968f139d0d7620781ed0c8e0da41ae8b1107c61d5c484895b06de266c3a3874907e6008c3d182d723250d0e0fc81fb05ae0d0ca6c82cc8eaf103c0f6864706d20d7458883af03f2007401381fd121e0dbc3da899e86bb191c1ae89308a1f14dc3cb435d83ee103c0f68e0906d20f540fc81fd13ba27ac4eb83f30bf214fc3b787570a1e0ebc6f5835c8a1f0fcc3c9840f03da0f540fe81f7065a04bc0e987f52352468442281e90a1e1e9a3abc9eb13ba473c4cd46479262191c1f881f7081e07b4704839507aa27744f589d70bf21dbc4d0816f0eae05fc4cd4757872a07e40fe92bb0eae25d23b7c1f903fa07dc3a4874d13360d8c1af816f075e079c19688010ca304bc9fa4647881e07b432381f9003a009c32881fd0f4a1dbc1be8b11075e1ed60c9835c8f4b103c0f68393004e007420781ed0e8e065c49889dd0f4a267c6a8890e8f4b0fcc1ea8417109e468461b899a8e8f07e41be87b506c51b6e3b685a68d1b213c8d491a111f918c61b78d2088970e4c0f6431b85ae008a01fc6e30bfa528a011cbc90e8e07e400a802703ee008c36d816306363f947fb900d1ef2245441b803d05120a2c2ab8eef20d203ac27a84f909a24134818866b114600fc2258e79203e216413180ff0e0241849aa8f2886371d1c36d81f903ee0d3418d863128b209a41c380ad0f4918c634688f886370c6c804434d8efa1dfca2c431b8e8e009c00a81631ece20dc2ab81f71faa0c6c1a6863091f73f54804900b20023d9c33487230ac60c6c70b86308f4b0ae40f688fb05be1e9247cc2b90716009c00a8163003a07dc3c1877d03223da49638fd720360c6c47c468d8572009c00a81630c9a191c0fc81f706720e1ca2c877d0eee11dc1b1890706861bec3da8f67200e15fc7fc8fd52012402c01e868d03011b6e3a381f907262c44a2c9605075e1af436d8ff9201a1ddc91d899b06de242236dc64d0c7e2c4436d83cf075e0ae432381f903f60d0c16582cd01fe1be440782b903ee251c3dd87a511eb29fc49e8eea8f4b23d43d2892112b1251e15c81f71dde407c53f87a48e8f0ae400a801d03ee008c4a3839307ca51643a389670efa1dccb07900d068611dc80f8fe520d20a2c3d24947857223ec4f7895b1212251c1c3899b281a213c8d48bde928f07dc7fc8fd705161934a2c9325202d250e3eb8cee927b283c771828b1dc924864a3894b281a17042989676920f07e40fe8409290123f69dd93652a8523ee1e883d3128523ce2de8838906f20dc4798906906f248441b898a871723f41c547a5929223d41b78946871726044c9837111f50d0e1a1893d05be25921a1c2db05ba252215cc1fd03ee1e941d782b9071e0cbc937838a814b2f1c1a180a51f490d0e1a38343211d2f1e85b83431f552ed637980f72a650ae63d28403080210144ad89eb131a266c15c8974937f1704b3f438b871651623d2c39912b610841e783dd07c210a44c69459126207e40fd81fd0f821ef435e877713ca27ac4df94810bea14c44cd82f7109625d416686e50f492ebe0fd81fd07be58a4b1183cc91e723e409f88f29253525c0f648ef8a724aca467c6d9054d0ad6b1482b5053d07b60f689aa906f04d449447b5803a009c0c941ed83da00540138909131a1ed40b18931026a20dc2fe951d13d653643758f74906f07b45d789d68f6b537c4ad86012a3a0b7c41b47b18c9a191c3da8bb50f6120de4c694b513d51e5e2ff94d28f2b193431f80e907ce1b64b14447783f207f49b741ed83da26ac1a4c7c12935087e1ce88e283db263432686470c7e07e400a801d004e0e740548bc703860714b0982d705de0ba435e895b0db625d44df827303da2c844ee8477043e17f4300816a843f25d43268647003a008ca8e89eb0df603f4376846501ee3d2a0f6c16f07e20f44477801d004e266c0cd836b0afe46e41b582f707e20f440f681f7106e210c41183490f261e543cb8d951a0e087c33288ce97930e745e3c0a92c092efe3049506977717f4a8e491387a2244a317c5b30c5d2ede1c386bd0f152ed620586fc975f24c44c683d9281e1f1c42889ef12a626aa490c1370272248249ac17712692ea659c903520ae16347ca4b9f82de4efa590c18b0af92c76262941a963723aca704b198952168a4c1c60d2a9123f64c1836d06d623f24c1c8f906de260a588c015004e07f40fb832f065a1d140b24b0f8cbe513c11388b900024f52583c3f11b8a33ba581c31324da06bc91c4915928623d409a8914960302bc7204a81835239ba53fca0f1fbe0a248024a0f851e0a347ea49ef921226341b889aa93d3141c73549db8a4653524e3c0a3041609924dcc76d0c1a4ab43569248935f1a749a942d185a2175c16549a1ab5a079a4cacc19244a382228cc4650a3126463dd88c8931316dc30a4985873234ea4bec5b7176919e613c82cb23aa19e414f496388ca16423fbc60b0f7e10143da463d87aa1fdc31e49578d7a48fa4a8c44109bd24fe0b78939a3524632437c61710de137a49ac3f112334c0c0f348e38152071246dd66f24bd23263009540916714e431248ad852a0a6c1e64181a8161c8c40581810ea522ae30586fe86870d0c19f9094814b3eac1a08fa08137))) (q (ReplayFast.packedGroup 6 0x1b623bac24920ae402c3ba8947849e39da3bac51d007a021424f81ad023a023c98e87db20ce488c4de42978072402c1308e77128e40fc253926527f6412c12f901d0eea0a5a4a3c03920160b14084904a914706b482b42c58072402c1308e77091204044bc85071dda1f6c8359223058a4e34102906690bb00e480582611cee00cc03b807b1f3a40fc405c0a720ad0a5e01c900b04c239dc019805f01ce02343ec927f0afe4a7c916903e81cf06c482b406581da00e467a80651cee1284385829680cb00e4082900a807300e481f80e71cee0194817876520be2ebc0738e77007240fc032902f0eca202a032c06510ba412a032c0651e4e039c73b8039207e1c3c8359455095e2c4242ec0651e4e039c73b8039207e4fec405c3a520be136e386906a80cb039c73b8039207e01d4032904b0e2e4cd482f406581ce39dc032810d1dd90196032866b01ce39dc01c903f051251e4059880b11f21c0426b92f120960e9483540e781ce40bc269885d20be039c817866b0066017c01c903f10663bb426d8f2727f6412c4a388a32b9241ac26884d5050a4ce4833485d81ce40bc01c903f0e26217438690670556193c83540e780be00e481f80e720be2eac978935520d63c9ca2a8bc7894a2ebe38b904a975700cc40c870124462ebca1c89bd08f6218e7768859a63a419a073c03300be00e481f84a701ce216479382ad285a1f6c3ec92230e0226f411290670c524c749fb8eec90b300e481f9455128e41aa3bac49f20ad039e82b849f01ce412a26dc2ad0cd6136c4de808320ce0a143ba885d10b2417a42ec05f0936218c3808bae90b34ce483584d3128d1dd626884f51146412a26dc81306ca50b4269c49920ad039e01c903f27f60b5c3b2941f022500e607380391cee123482b40e789a639dc01cc0e70072412a269c4d30d2e01b401988592096136c77688330eea19944a382ab20ce4e3483548598066134c34b806d0a0e41ac4bc86990fb61f649118701137a089483382ab261d136e01984d3283e40bc33584db101621644de9279186a419c14295de89b71a5c3808c3f178d134e036905f0cbe2f2c2698e770e2e20cc5d5904a89a7417c5e5870d19ea039c8258bcf2872202c40987130e0249fc42e906726aa4a7c48d902f2b221d5426d84d313b614fca284bcb9796417a5e7d05f17562f2e245905697573bb40368bab1cee2ebc3808c85178f040c7934baf80661f640454bab8cbe4eac590c70101fe4d547934b118e2e417a073c5091e4e039c07f8eec81cf141c835871720be1a6438a906720e61b043be80e720de202ca0c40398d2e04340838eed1e4e0a2401c8c3f0016206c40c84d1205e488c60b889d20bd251e4bc9291128d2c3e382906a94ff1c448334a0fa57a3e724f7c65d04ba094c123901d1fc63fd4afc87d1289a3e747bb8681117127ae0d681a71eee22847ce40038f12000c3c741978026003c0cb49c385de53c24cfc3df2955264e0e48445180526362a9898b911e25f24c2c2e504f229d24c0c3d312b5259605581c292b70b7c4acc5290c5525561ea884f10a246a43e3918d0346074a370c37d0dc120362d7880c915b0024456494b880626122cec2db0b39252602f945a8adb176c2b649078eba241a4a3c05f25e124861c48b20921f10044aa41b986fa270a016c1b900590f261dd83c890b701ec64c47618f76216a275c4eb0ec1243636a8d04874b12b49b6429187ae0a4217ac3a505e916b620385ac8dc3101c37045e986fa17a2419c03928d115b62f3856c842f19b410b431d80120c7232ac39528910f261e486548f631494326c5c10c31167e0ee884e8a2f10143de82d288ef0fccad3843887870fbc2e58517106621fc1d08cf8865b31dc30a431b9b0a229200ec64d003a0b5c15a401d803a26ac16e8974856b0f7c15a401d803a19344d581f9121a1ec43cc94d8803b193448781fb03ee0b5c2b0893105ae07dc0fd856107aa00744a9884f10a2214c8d487c710fa242418d85f5231a463c0d18614803b0b5c1b481f703f6158420781f9002a007401381fd28b25814056805512420e2c0b18a7508ee4aec19680ff07861dcc0c985790a920a8c2cf84e9182d24861b483e31621245620583cc921f0b5c5e4456187ce1582346c68d12a5193616b82b9121d10763e1841d0c7f07b44d5441d9252180420e8393061607dc7f081f91fe607f480c832f0efa1dc482e905320d60d04587847b092e46f481542b58c9a18fc0fd81f70569243e011894891f300e45d59278919f0bdc99647ff8ffe302a41bc5fb29cd1ed61f8958119b51ec620182e3175d1e961ea8da48edf1f1c4538c0a8eaf182c3db471b8a52326a323c3d50bf6074a31ec6ed2465112e326863f01d21b621aec71b2a850d0e1f889a0865b24c41ea81f9063617d44eb898d281e1f1c42888a72d2627741f894a7082e24241b4836b1642266a18dc9e503db0d0c196835d1262103c0f68b11075e0f8c1ea831b08961eec31e444b85a618f21a1c40f08950cb60fc835d081e07b41ca8b2103ee3824498840f03da182432383d5081e0cb41d783e3068618f68cb89ea865b0fc41ea81fd03ee0cb409789eb13ae266c2fc863d17ee074a323c7bb0eb61ec21aec40f03da27741ae893103f2191c1f187570ede1fd48d48cdb101e266a3b7c9cf0bf60f54326863f03f6) (q (ReplayFast.packedGroup 6 0x41bc02c824d20390166334803319160c54a1f402d8062001c23d802d1fea020481f868900b22094837905701163f8c45888c70362069c45b901d1f3a49fc03e83511b4648d202cc0e7209600b47fa80590111039e003847b006213c427790571dda419c0458fe3066a06740d3823f1f39022e016808b1fe900b6003847b00621a2c07382270fb61f64911927f048a113412884a509e213bc82b903f1dda419c95e82051f3a00b47f14251848a039c042803104a23f8c19189c3182109468258245010a0194388906709f20452122c22706ca22f4003847b00622094837865b289d089e003847b044e25e47f1423f8246014c22684f109da237c9334227800e11ec4a48eed0062039c19184f720ce0944389900a81cf001c23d901d075a3f8c113847b01ce023a113c68b000e11ec01887d906ca1c0445e932927423e748378123104a4a1c0748bee8407323c82b40a79f3a2284793408b80b2402c040903f00c21a24003847b006233cc67b867f047e4074386906b014e3bb401787130116419c1b285d7117a4e848378825250e1ca439384e9115a1ebc16386fe814f415c81f8689010a001c23d86af006206c425f808f09e20d9441288bd274241ba02cc081207e1a24003847b20ae029c80e823f1fc6080c7ce81a7257a4a1402c4203984e00c2053c1b1116208f47f14081800e129482580810079022638b900a8103001c252904b0e2e402caee8a7e80bb020491b4007800e0da43578031237a1e2a003c031237a41bc32d901d000e3f8c0fb94290aae094412b823f20ae402c73b8ff50946513c38688b7117622f4835870111260d949aa89491e4e3bb4a2a88a113d62ce42e24007a03a029c7fa824b1cee00cc122900b011200c482b8c271f3a01740d3945d000e218a053d01d011200c48de906f0cb633d434580392016097473b803300be415ca278227117222dc45e92230e020d9444e8207044a0234187831907ea09cc0d393ca811302247fa80392016097473b84a320ad02261258e77091e206201ec70b20d500c6018900b014e4074101808920be00c480580a7203a0a2482b803d1cee128c7bb865f053222fc7fa42998062402c053824520390a2634582451fe9029e053903f0112417c82b803d1cee128c018900b1eee0a247f183ad24562c0c7fa8685067241ac16191fa8513022482f9057007a39dc053903f094600c48058f77047a3fd4345850506ca22f497b9067053237bc825870b21aa41aa053cf7720ae00f473b808920be128c018900b08c61a24053901d038a1afc91587d91fc61c0493f83270afe2ce411e8ff526764c1a053c08920be3ddc82b803d1cee00c480580a7040709447f140a7835a22c201ed057007a3f8c05380312016022482f8f77048e09747fa93d7203908069038ff4814f022482f848b093a40fc825891b074a2c3c833403d8062094c80540318062022482f803d09662eba01ec03d207e022482f9057091600c40538fe31eee095c80e81af0152288201ec203006300f47938089006240fc82f84db04020a2226dcbaf20bd00c673b808920be2ebc26d8f770062022482f95d320ad136e044905f014e3f8c386906b0cfe19646bf90668513129496b40a7807a3c9c04480a71016419c73b905f051240fc247871700c2412ca2e81031dd90a2601c8ff520be136c35582c9261d029e82f80cd12362eba01ec289007a39dc25484b30ee900f6144847b014e3f8c044905f1eee00f402d942d28ba20fc3ed8eed20ce488c33b84f9113a0a1404884da907f0224405c71320bd0a260538fe30112417c4058e7700b61c4c833931d1dda5174144870d091e003c8359237207d202e024828910163bb240cd207207d0a2632f80b3051223e438984d126e6419a405d31d019b1c4c83340a79eee19fc053803700623bb473b8203207e142482584b31199029e0538e770482029c73b867f0112417c7fa935510321f8c101903f0a12412c259891b244a233483384d11dda02cc06642038112417c10182018d46136a053c08920be3ddc45180a704022f1c81f42018cfe1c4c288850920ce41ac6bf904a814f20fc7fa9225240e40fc389850920ce13bc82540899eee029c79380892016080481f87651cee00c4a0a8ff500723f8c916807f1f3a327412c901c8403022480580a71e4e3ddc100904b283e12c477680370fce305c9128e771fc62eac82b47e790163fd4a0f8eed016613442779067019a1f9c4098243040a3f8a405d41f1dda12c434b80391fc65784912906709a20a340054201814e2b3a044c08904c239da044d057014e3c9c7bb808500b600c40d6825f04aa092480e8fe30626021c825849f011214243ed903f2446129c103866510b20452043cff51e4e016ca0f8eed010e1f6c3ec92230e0208041038205050a18a48338225196624023bad03f0a12412a053cf77014e01dc037807b00f23e7473b903f1fea00c440540a7a0ae48b4053903e852f095480540a7852e3f8c12d8e7704863fd47bb81ad0062017c053947b091a3e742bf808d0fb21c046189463260d0a5e7bb82971fea092480587752096507c9fd8eed207e415c4a38bab851200f40d680611942021c83787db2446313c3c0901c8eeb3ddc14b8ff50a3a0924805803d0ce2415c3ba847b096a129c73b811d207e06b40308507000e41ac83386c109f2) (ReplayFast.packedGroup 6 0x415ca2680592096005c82f803d1fea1a2c016900b000e40bc45b8041164200ec7764059805a0184805403d805a402c017801720be00f4344903f095a2eba01ec02d2016001c817801720be197401e870d0e2e41ac82583a500b20106003902f002e417c32e88b923ee11242ab88b724fe00bc2569057207e1cac62092bd20de3ddc7ce81b70d02048c40a8fe2807b001c817804104823f8a017c081010e40fc003902f005e39dc01a801720be22f41b28089007a412a044c0891dda022c087900a811722f41b288b70e02021c81f8007205e00bc73b8035002e417ca168f2728aa4b5c83586ab0f223fd2044c007205e00bc73b8035117a0d94043903f285e3c9c96b86ab2d523fd2043c007205e00bc73b8035002e56c482f403d97b23c9ca2a803c8103001c817801720be197496186b1010240fa041d20704d9020600b905f0d160802017c01720be020481f8689005e3fd4003902f20ae09041258fe3203a1f443f68f77117222dc340927f141d0206017820080cb0c0caa5402f805e3f8c003902f002e417c129900b00ca3c9c32e93550e0222dca274065805e3f8c129900b00c2041c8254061802e2c42016c007205e005c016905e8063488c44e91f70da6311a017c01720be00e48058007205e00b64f79056802f005c73b802d005e3fd200bc031005a3fd4003902f006a018400b881f06ca080a00bc02d1fea001c8178035002e020c42f401780ca3f8c0168ff500be001c8178035002e40fc0438f9d00fe415c9108c2d209641bc04486290cc6089404090668113001c81784471882135426b8f7720ce19f47764087802e40fc0328fe3005a3fd402f8007205e00d419f93f30c5a08843488447055641ac9c6906709aa412c12a93fb201632747934017805a3fd4003902f006a005c43380838fbe080a00bc02d1fea4c1c19d8c310556227c0328fe3253e005c833938d0dde41aa00bc05f000e40bc01a81f119ea198c13b84470a7e17dc2628017112e1f6c3e98c8f0b250206155802d1fea09549c692272015005e2628f9d03ee001c817842f19ea14fc22185f7112e1f4c2c98c411eee022402887c9016203cc00b8f2680cb00b47fa805f000e40bc01a8cf50cd6018403287db0fb247dc911870124fe30d43aa8083040e502c2fb8285061a0c44040904b010e4fec81f8c31260e4a7c139833d0a7e13144244087a0de19bc1428007205e30d42688701005a3fd401c900b010e02448338473021e3bb2044c543024226da043cff520d62404a014081800e40bc61a84d1005a3fd401c900b00be00d419283b71dda419c99c810120d650047934065805a3fd4003902f00c200d41014061800e134c817402d800e40bc1278e7709a601947bb8007205e090c7f1866b049e39dc01a824d203a092480581f9005a40fc03088331dda021c3ed91f7244630d44de808301021344833828520964ce462a4087800e40bc01a942d1762029a040c007205e090c7f1866b0492402c1278e77005a40fc03088331dda00d44de808320ce0a149b4402d800e40bc1278e77006a093480e82431fc602043ed9223281600b2040c0651eee001c817824f1cee00d4126901d0492402c1218fe303f250b45d88f271f3a4fec450904b175a3bb2032c007205e093c73b8035049a40741218fe303562304409836528e63c9c032903f27f6412c24a894e80cb120c35f4031a03a1e0c839402da0de1df48394007805a39dc003905f0062093c7fa4031800e417c0168e77005f098412d900b00723f8a003c0311fc600b473b80070966412c017903f0a123c9c0328ff5048e022202cd2c3207d00c6003802d1cee00c402c906f0ae22094943832b01d202bc0b34059800e11ec017903f0d12415c02c8f9d257a219445e88c680b300b473b805904823fd202cc02d1cee001c0188123036e0164837865b00e211ec0178817207d01662b88814805f00b473b87650952001c82f402d805a417c0408f9d005e40fc03f922c805f00c4016905f00b23f8c12c901d01023e741218ff50246415c0d881f7091a021c793807711423bb4017808f28f61f642bf8701260e0ce40cd408780b23f8c016905f04863fd482b848d04b240740d8829706e63212040c02d20be415c02c8fe304b24074040903f0186090c7fa4081806200b482f80591fc60964042816f0386415c80e81b10ce2014c253922d282a4fe48de845f00363fd483785570c660c2c60880e902c50166016905f20ae016481f84a7282a3fd4a088f9d034e020442e921e810300c4016905f00b240fca0a8ff50072402c25391bd20de00cc040904b010e097c18a901c810300c4016905f00b240fca0a8ff50072402c02f84a7237a41bc0199057093e02343ed92232816097c80e4059805a417c82b848d00c20204019808b1fea01647ce81a7011a1f6c3ec922324fe4af4347906b01ce3c9c284904b0fce092480540e784920b24805938d137a419a02cc08b1fea07e4018802d20be415c04084d10066014c091824d00fa40740158c8b00b202c43ed906f0fc646f4258904b159e07e412488a12016505c776408b806200b482f9057091a014c045904b283e04c477690670cca0a3c5d9408b805a022c82f4081806200b482f867100a64fe422e903f0962412c0408ff5011714241628f26810300c4016905f20ae014c9fc903f104a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2044ef85b9138105b60bf8cdb02da164220ac327120614dc2ff808111fe539420a438b81020e2c47f86012a3a1056293833b12210e2ea6f8601064e02041c5951d078a4b4420a896708860f3c20e44438b720f0c4f1441d938a4e3c4a64415936a16e44e643c38a4e0cea1c5c60107860f14968838a878b0c9c28e8537067627521e1c601064e182c3dd968f29420aa44e643b780aa17b219dc43108660cea1d6c471243618dc007845c874316e4154438b92160aa44ef437ba7e2159a193c3f1064e27b44c884d106490aa6154816d2ca10c9e21884330a460c9ca70433d81ee0d32192c9d1064a24cc2fe951d067a1e4c4f643738b7e0dca192c37b126617ec1ea83f1010210bc4e089d90a5a0c941c591a910ea079c0f4816f01da0e8442887c703a649d4097890b19a206f404e845a87430f541f88431086633bc20c895d05ba25dc62b9504871717ec1ea842f08661fd443481d51876503c26f80c112ba263c3668c28864b0f541f88435086620d4422832510a61fd40b7895303a649d41b4812f037e242a1bdc9ed12661e4c19ec5fb07aa0fc421a8433106a211419288eb10a61fd4434816f12a610640e98369067a04bc0d09543037e24421b9c42f086a17e409b87f924e904e60978139195e263a1b2c2fd06f631aa1acc297111216421abc53925d90d3621884330a2a07a219ec42f08661c2438784de86770c9c9f04335aa060c9e375887a864b10d421985cf1012079a040c08111650b1e0bb82c38dd648ca040c2c3033a10d421887bb13da02044ef81770f8226b4b288913239e48cc40191a9131e267437687d3109e0bf41be89770b2e0aa467784070e9216cc4ae923b06c227640738dc900fa1b74a1395d9018502063dd89ed058e0b0c30487bb13da4efc930816f133a1d8c2d385d301010c664a9884f23520fc44d0926102de1b6c4ce4315815a1762163c807058d0c46300861e861f17fc90542c5815606f2161c90b0586182c4f685392a0623b43eb80ab058a03b407b811b12ee0b94175895d19de26b2162d50311d21f5421884330dd6146a161c43508660c3c29c8625058a26b41f887bb13da1e4c161430f8bde14e430f42c5886a10cc3df82c4861b02ac0e042ff8e1246da163c8eb2a050b164f6879307fe0b0e41a8b1a85730fc420a42b585522244404829707522e8a154c435086205dc2c842a78a3a189214cc40704560b3434683c106d2209a14bc433086a1fa2147c4072ac10a261e8813524ee073a13bc07b24c9097eb1d922884af07f479780be84a3050c0fe42178d6a08248cc821712de09f439e8088849713bcb00424585be1c6a120c40b05ca479211fc7bd0f6508f616e9196844f1eec0b042258dd62fd201ac6750d86022200ac0150069088600a8992842b00544504207802a26e204dc0150135081600a87dc840700543214201802a1cd20fec0150fc907ee00a886c83f300543a741f7802a0bfa0f8c0150e6107b600a871e836f00543814131802a1b82090c0150d5903ce00a86a881cf00542f440cd802a177a061c0150b5902c600a8568814f00542634091802a12aa046c0150889022600a83c480570054015406980d24c22020c5ff0c3e17745f180df004753ec287401d834606bc7d24015808200543ca801d004626aa043c5350239009e30092d0803b01043ca82b8802b010400a82b5057100564d58041002a021c02081fd069a4a2401140159356022431f8041002a009c0fb8163011a0d343e18023120e0a141c5801d1ff21de447d408d8082021e043900c811301045e4408785be007202dc3e512cd010617989ab01122424020808713ca0fc416b808d1262071c1f880912352213c20c9187079e016c4cd409187e207e40fe925f24c259440f38975133627740b7840b1b31023e29486ef01ee0f0caf6408ba4c246ac8c340898112279416b83f1011a24c404595f50832214c43e8c0b139e46445f185f113ad02362fa83d505ae2ee420c4087932207b2020c0870dd602344d5808729b2010449483e5083a41b2020c3f305ae465c4f2871d0d9a0104afa408d810e1baca6c906d135607b43e1408b88960102044c9292aa607b2043c9b105ae0fc4174897b24be4a4c8d483a12889020629c92d080c30f443da405f877a17843db404183f607dc06e804080b71e6420491d680b3102c3ab40479b121062020c3e7054d00f60d481a51cdd00d63818034807301442bc40358c0a12ac8d74031842a1cca017c26d008e099a016c35906ae0f3200bc11f00c61f12003c01720be001c817802d092e415a016c017000e00b401784c10072402c003902f005a39dc01a801720be415c01e868b0d0a0a247fa906b203a57740d8823d20ce3f8c0848f2700b61fbc01887da807b00e4805803d02123c9a01ed057002e417c003902f005a39dc01a872b20de197401e86b70aae4bfc0168e77002e417c003902f00b631f47bb942f0fde3bb40ce81b1034e012c80e82a91f3900f600b905f000e40bc32e91ec8073415c00b905f0e1a41ac0668017000e00b401784bd00723fd48178e77006a417c360864f05923c9ca1687db23ee30b4623906f09a24d7201cc007205e005c82f865d289e00b473b8007205e005c82f905700723f8c0fb805f116e22f4380836526aa1fbc4a48f2713d63bb2016c01720be001c817803d1fea) (ReplayFast.packedGroup 6 0x2661c882e104120264ab5455f87a2157a071c1890b59035606a80e28b9f0dac50945c7831253722e2c5490c06269226fc4c52aba137a2d6c185005511b623684ba88970fec07b844a813700ac04d955a8b570a7c151866d290d165e00d800f02d1164e2de8b928ae31baca5b456984560e14a9640e381c600aa2b3c30300550cf62a6833c8ac71bbc960454f86fa4fb228dc5f30049145637789da8a1722bc1e885c68a0b0f640ea44fd8c764dda27bc6ed0cc113b622084e0895b0fcc25644e987ce56e2208c2e30821136e26384d289af05d4583408187e60fb45aa40178102005a006c0810019135604087c489a7020431a44c781021f3a259c3dd295512c6a1d87cb25cd12b61f78af8895717d453544a597be2d4a239c4050f7a54ba182d1d5053e19e418288ac889f1ef4a66444b8de61484a5d444388020dfc65d44358dde03dc92f91b513b50d2e1a5926088670f4c9c7443187e60f4caa382d9232910be16e83ef24b9023e16e808e882b0b7402343c58636302a1d1c3f105b2586c92f438b85fa0de4413433d8296480219dc74912bd0cd62fd83ff106e4f1cb154325889e5622189c33d0111020604083250bea0f14189838b066a0c92189c33b13be0e2c19280810bea0c4a19dc33b07460c9404085f50b6a2704217880123521f1c45281d503a6185c060812f0a3a507420a442f86760c942db890b0afe0ea41c5843103ce336c0b78587133a0e243ae836323fa378a20acc0713a10e2e1c589ec8677020419285f506750f0e3a2834487170c9404085f5086a10ccaca969486631d14198437b85d256821a6c3d502fe268219ec54f1a990af637783fb05790c661f3829781ba078a040c32512660cf43c98319010227642f885bd0b76242c4e080ab052e200443b834d13a2037c29a811501da4eea1a6c5210dd60d3219ec319010227b419ac9d90be216bc4ef83138a520c4c22186e51a8a25da18cc081066a27b418c890b067a2f8c4e8433d8632242c0a986050a5e17cc217843306f6302c36988a712ba21ac1f38d0b09c10c662db89df067a152496a860d131e0f441b8831886f710bc21985f30a5e21ba1b9c44d0a6a5a2427e43358c0a0dcc8f9833486e703043c9842f086a10cc06f89d10be60dea19ac33513590cee21a8433108a2042189c44b232106d61ce918a82db05449f3953d03fa062404981bc810305b404089de82bf14a409cd6712a0502060da8139010247d44e8408181020c943c9815e82730c4c04083250f2606d44d6890b027227440afc5f3067504e61f9879f027227641b9815f131e0f4421c8371109e214c68091a910fa105430c43738c0e36c41c541398c0e04e41b9437b908a21a444d431381020c943c981b502da277c1bd831313b217c419d43139b82319c60d92091ee24164608898f1fba1dfc189901486f704bc0a9837a810305b44f68081067b277c28b89ac8103277c1f8808113ce14a430c833d114a25dc43a83c31a89112e452887506990f0e372834d886210cc28941b5836a0ffc0da8081125e10c421986eb236e23a43ea85290a2506d60b6892d126e06d428b8922836b24dc1f88081125e10c42198529088618641a6891d114a22bc076840b10ea1f5c2898cef0dca191448b416d926606d41e181532ace05b44ce8389088b1114224c0a9037511160c1818703f90f0e1e18325088a17c42f989c8888b0c941e2cbe7086a10cc66f8844878706d40408be31396279c097837b93b20dce66f837282db10d4218816c86e710bc21a84330be20dea0dac1b512150d661f094be867710d421993c2836b05dc0da43358a520cea154c5290c3106d621884350b2222443f988090552079c1d483590bde24cc0f383fb07d626b49ca812f036a0da465d82eb12ed0c9604089e6856b01d4b2085aa854f0df4a03408186e6020415a8335054e0f0c19283c5126e1804a3e939507c20304097844512ce2752222c42f086a10cc22243c581020a9c1e283c281030ad419a8449064a02041b985b1138a232449242b5856a0dce1b989de856b0cd422589ed064a17e41e1842f086a10c43fb87490b1e222444182b51216159caa7813f131d112e1e18325010216c42d989c511fe553c3b089872ba2265a1e2d253078a1fda224c7c107850a9e1e187c1054d0f16372874907890c962248325066a26cc5dd89a688930cd44ec89ed0c1652921e2c435086210cc289888d0b1d0cd619a832501020f144d143358f82189428e843108660cd2223c7d511d2540a222c5f709c2194c2b3444387f60cf220ed543082b142c9dd43c5886210cc293833486e70dcc1e1c32513590dce217808106e613441e187c120b240c4a95924708b6418402484a31cf10f0e04089c08743132404443738f821824040842f20b240c4310952b0c4a13b422c87cb139219ec7bc856320e10d6621a843106b10c9e053802b08ae15d2192c32701020dcc192860129be554ca8e83c5259610741e1804181ca0102192c3a10f760c9431243c3878627521d0c081071711144f64373871610542218372864b14dc192437381020dcc2ff853725a253944f183a113890dce1938081136a2754493860b0f7652741b94443889217fc223879f078a4b4422144478f3e0f1422485ff25a2111a1b9c3731391112619389d0888f0aa404083c3137511161e189c08887)) (q (ReplayFast.packedGroup 6 0x1f8c6778880907f032c41f801f129658346074881a4c22a3a42fc6d305be217a43dc2df2b99217e1e995cd074e0a4a285c50b1815216606088588197032c42f85170a5221ec2f98617115e1f5c50f8cef13fd21ee065885f003e14a428b82e51a8a1bd429e85f30c2e229c3e3860f143e57b4076887b018258ac4f9485f819600a451746d987e659ea2d6c88111491586203929a8a7b0f9c06e82e523aa1b641f3827901ba558a26ac2790ac10a9e4c186850b5a06420b9c15d029605c607c80fb0055032e605853d054e17cc00f88a5115e46a43eb92610a5e13541f8918d19de57b421c8a9702e205cc45291a924c214bc453886b039a0f9c13c80dd05ca475436691d312fe032a26ac53d0a5e217c3f240cb8be603c462f94ef00761354065453d981614f400f88a5235246340b786458ec630f2182c407038e0f9c13c80dd05ca0c143224883870e0ba411580ad28e1159e07c80fb0acd14f642f801f0052302c45287630be614a45bb860d1a8a1b9429e486f87ce09e406e82e523aa558c36c86c129e90196203860523524684a6788fd076609fc11b809100ca078a3f6c46326650a9e42f801f054e222460583f1114a229c45791a90f8e1f5c930918d087205bc3f6886f110622366778a3491071d8c44193ec9113302c52c88a70f8e30ec552488386d20df44a983d3146521ee08c8113015a14ea100c37d04010a9e42f801f054e302c3ad801f1a8a1b9430688a50be614a429e42a7854e302a38dc3d510f61c6c4a987f5035224e2153c5f3114a229c45791a90f8e1f5c9308883231a1fb4153802514a5220e45291a924c246841539503166d0a9e3b182a690f7463c1ea871b035e254a153c407114a229c45791a91baa1f1c3eb8b7707e2463421c816f0fda0a9c526486f87e210e4436ccef1465217e00f894b10bd218e1f095c1255e07f242fc01f0a2e00a453885f31926302c56288a71c7a1f1c62d8b2c902f229445391a90f8e498440b485d914a229c8d487c724c2316c58645e586ee179218ec0c1063920c643e883090b3540ca568c5e909314bc69c42939876032414948458b822cfa3ecc5bd18991ab629586ac8d7f23cc4478898803f1afc3ec801f107f145c5c646bf8d361afc60747af8f5e18523ecc5210fb2007c28b85f31073303c57f453d90ea46a4262851308c6168c2d4853d02de21141d481e6856317cc41c42ad9ffe0ac415647af8b821eba41cca072cfe2b523edca532cfe27d2156c0ed1ffe0ab43ed46758cea1c0241bd655022520ce36989fe904f1b4c54b481985e6467a40bca5318762a623a7c74f0b45205637586ef1411204eb3f8ad690230f4c557464b8342192a1a6c3f706990dce301837285130dc414442178726085a38dc5f512a90ca638a871a863f0ca418f4569880e15a2405c3e32a1512a62d78838856b12a415a447387ba11ca3a3c4070e8d179617192a48407101c101456d8bca15b218ed24b04f2100c1718c0307be0c723fcc3f1064108061f182008fef02fc01547ef8bea0f5419647e78a4214945ae47ddacfe2cd200fc5290fba1f9c3f78aff0d7e007a3f9c5f50be628fa3f7c7e70fba2b6c0148ae48fcf023c3f347ed87aa463c0d089528fcf1f7435585f30d362da2032c06503f91f763ee83f10fce1afc30b88a5115e46a43eb81e702de281c5ef84390fd72b540dc8aca8fcf023c3eec7dd15c51f96af98617114a46a450f926116691f8e50c9261165d032e3f080ca8fbf1fac00647ddabe61aaa3edc11b2092388c7f547d98be61aae1fd86aa8073489401c47d187de0b649824283811a474a0dbc6050ae615d40db828301211d0e92b874301110a0e26682828f9f51940ea47c9982212f23e2c7790b4d0c6e294831b0c311ce637687388f6b107c14f46fb8d821a6437d47b3872e09b23d7d261167d0c7618e829e8f2b06947e047918ba24be213ed30f04f91e163068e128eeb1c34824476584f602fa3abc049008a15d213ec27d0df91d56038807529ad1d3e11d85a48e7b0a94ab186d880cb063403247358d3a09b2398c1b70f091c0e86890bb09323a2a33ac6750e051cb60e2882509791caea0885a2833306647288e67035e39ba394c51d2bd51c9e31b93b88e3b37742d146798e3a434a316c2790c5a19e49c3820b28da00aa38fd43d0e5a1e2a38ec71b22c21c348b2471b8e121c4c8b1412583920492381d48905451c0610486e19ace474a36dc5f314491b5e7be90b503423ea236ac777097915f62e98643298e168a0c7c237031e15f235fc5f315dd1ae68fd87770d3e56ec2d446b78bea16ec64846b38946125c75046b18b762e0a356c5c10ed51aae07b95ea8d530c6c8c846918ba63352347c5292bc51a3612781c28d174b8493346858a92168c03f92ee8d0313543f0467f8bea296233ec5f50be22952337c5a70b46062491b466b965a2e5ca078a708cd301249b946658cca19a424089708cd340dc24d8e6a8ccb4084813848f1cd109f613e82a48cc71e6413c89148cc303dcaf2465f854a0a8c028841e8cbb02ec267465990a621f46054653acc2481c490464f8a4231c231fc63f18cd190e2e993ea8c7f53a46e046358dae1b54044463387e610e2316c27905c20a7a18fc009063d18a61f983fd159917e635986b9011117a61b783711619177e903945523c916b601085512919) (q (ReplayFast.packedGroup 6 0x6547d644f381ee52da26ac5fd0aed10ee21d8470898f0f94657814903fa0782066c0cd0f7112b61748a74869b0dac1a644a585be0182229c70f20b9114688c915709323aea221d21925ae57c221dc85707f1108e37f881520d90fe63519207059d0e7e260869d09750a5e51682970f820fe4512899f073d0fe651286df106641a214bc297145a1d84512839f14261eecab48a2b032a327a1cfc435140d0d663dd9568844f1d6c1134297945e0a5c5168a1f29be0cd621989fe852f28bc14b8a25143e27cc1f983d510f627fc11e951f140d0a5e14b8a24858f28ac153ca2f239e284a14bc297142628bc50f89f307aa0cd411e80c10192281c15389fe852f28bc5098a1f13e6283437583d506d634020c7c359058e020400f8377031e0f945c485b7112e0fc45a2836f2cfe18c449a85ef102204bc14b418f831e58341bb82c70102262445291a90b6e594444b437786b211cc0db4359858e007c0ca81b701022e242db8b2302ee0d64489889686b31ef47cf42c786ee0d6416381b70102007c60081b92bce05bc1cf8b63170a16f43fc4377836e0d6416383e5038e4ed407ac3770f7a1d74103921d28421b2407a43798d1e214a1acc2c7036e020400f835917120de400f8081036e0b1c5c48359073d0de6af9891316450b1eb06801f01020b1c1bc839f931222948d4965116cd0de65b1864b14c10b1eb06801f01022e24163837707ba0204065953f15dd0b1eb06801f01022e244c488a70f8e0b1c62d8b22858f020453141b7810206dc5c641e38b6e0fe43a681790b922b9a0dbc081003e0b1c5c4418f8102007c5c44179986e05e40db40f187c252aa040c659003e03c404085f313c233bc55e4081831e03c4040801f0be6278460588a523520f1457b853d0dea1294172879908121d7418280fb0f7217440f142b187a60ac20f1c27907ce037426a80f903c60144092802a863b0f4c171c5f30563148416f862a831f03c42f9801f13c2192c53540f5abae1bf4352890e81e30b8c0c782b10dbe17cc2db8615114e21ac4528875235202043cf8529098a31fcad2967f0fca2a944d483a901ea03c436993c329de317c2a285470076131c46a875d20ce1d442c486e90a250b8e00f8b710563328c040421384260482153c27905ca474a100c5210d55063e0c7801f04020a9c2f985b70fb90a9e2f98521054d080610095450101080e1ef84268403063c00f82030be616dc06582b0831f02040c783790f320b94100418f86f221bc00f82e3031e17cc2db8615114e1f1c18e418f8be61dbc0c742e386f202041ef82e3040d0de6040801f08460e7c1bc4423aa6e02021bcc23106f10e7e2f980cb15c50de61e28ade869f03dcaf4431d962e154c52c423187be0bc4103c7bd0845063e52b8c5b1625039e1f8843881030c74103818f0be6007c11880e713c22d5455f836f07a602046908b5481cf17cc1a783f118fe037468c80e6869f0fc42f485f3173616dc19683d1165908c618e8207031e17cc00f8231069e0de44f082fd157e0e7c429887d180223cc5c9439f87a617cc1f8841706d22fec441816f0d5a2dfa1bcc2310be627842f98abf15f212b41e98378869f007c0c782070be6278459483f1069d0de616c852f24b908c62f989e107e20d3c59481ed81ba0bbc1bc820923a6221413d81ed012a08c4a7f434f8cb210e218ec01f031e081c2f989e10c9629b2160c2dd0831081e28d818e836f1d34a86418f840e00a45bb801f129617cc0c7852f036e16dc0658812836f13cc5aa418f87c206dc5cd85f3031d0a9e2798b3084730bcc2214207803e00a41038b77047217cc2db8615114e1f1c63f80cb0fb6205c42e839f10260c740ea42398be616dc30a88a70f8e032c53885f31926316c5968aff0bca2b12103c5f316e629b46058c93114a229c55f91a90f8e0bc49308c5b16aa467459442038be62d4c0ba864e836f0baca61418f81962bfa0aec3ff18fd039e2c9967f16a9032e1fd8c7e803f007c0658a2480cb039c1e58200803f223c38d80cb003e22840328d4510221bd40ae83f1031e579c449418f8eb618343cc81c70c0a0a9a0aec15b02ba0fc4af3881116460dc45de415d8eb6351430685490c0a260c07985770b461a142b9815d246e4fe4228878b069e081a032c8a1003e1c6c447883f019601940c78ab107a6080a0c7c01f019620fc38d888f114201940c783d3113e4b543f188f31559063e065871b111e007c450883f00ca0fc40c788a30fc623ca0c7d2d5031e105c42791a908662202032cb8d0c1e1f0c36f815b113e1d8c1f8806505ae106442788532352468443e918d2776550c0b780ed0dca476411b82390582153c8d4918d02de152421d957f036e481c365845327f21cc2032c15b164618cc427885310fa01942a7d5e72321080e1f88631168d063e1b8888882b71d8c20381c707ca0df410182fd24ae153c0c7928b0112063409892e502b600ac197827f063d228600f871b1142351437a853c9143007c38d888f01962282456c1750585228e3788b40914309e406e82e510de22841e891d3164522865a286f11719227e1e983d1150522761f88630912f57ccb3f8b2e912714a492e82df155d2246b4b85528e37223c0658a630c970f542fa83f10e361854196864b0641223e41f80cb16cd22261b78b048fc7229445791a90fae) (ReplayFast.packedGroup 6 0x3a40c7404781021fac21585c90a7a287c1f795ff008d172621585c8916714c45b045c9819617d433f8a3b05ba0fecb0d9650885710ac29e83fb143e172460d8a268b9317c42d788b324b510ae60d83fb174646a4452884f019612a4b0e87d1156d0f0e16e808a867704bc1fd857f019605dc2e4891908560da43a494072c9e48ea06bc32102de28ac5cd967f15ce0cec5a940818fd60f0c06b892701020f7417891db0772101432a88b91712112c5cd48b997e212ac17891db080a038404396571251020604088b9124524a639c8b9a924f1fac06b892709a2020436f8abd0a5e1fec36982db200a411c535810f2a79020626880811455249e3f583c301ae2e2445cd1f509561aa22e2c5f50d51035e1e188b90fd617141c680d7124d24560b789648b8b171448a46b18d622e5a48ac38d01ae24522f0c8a70f8e22948d483db0bc2074a06bd3e702a254f406780d703fa038c04981ba924f583435448b991720f0a47ccb9711f229c245cc8b90fd5243eb058615114e1f1cb3f8b4d152e226452848b98a2e03dc00f83fb03d2201c47588b9121e551c45148b987f607a48d488b8924b08540e147ab974a1eacb2b4923831e288a3a7d1fb0e9d24862f88b90923b27fc3258a3a921f1a6c51749098d362e5a35fc119299604721e1c3c30fd6023c5b843c38fd6023c3f583c32be61aa21e1c3c30fd5108e5528a1f16da1afc52c43c3921e0f0c2e289088787183c3e1890918360f0c354905908461704b18490f921e05b42e28915ac161aa2487c90911a718343ad89830786152445886850b46483490f88d29213587435448d981c20a8a45cc8a5055120e66cf81e68fd703d4565473785be4b2209ecc370e9a05fc45c40878156021a07ac73701ea04f22f0c12f122904f609e896115fd04f652191c70bde20e207ac473027900b60dc946f101e03d42f0802c8cb302a4a7f417b8a5231c209ec65915c61cdc09e8bf111b2290a09ec737027a0824704413d8e6e2fc452185f507e22bcc09e8af72c8e0c840b7817f0fd504f65f88a430bea0a141b2875b15aa04f4577852f193631c416b816f0b5202a48fd95b2827b17d44b984d1232217d41f888a5114e46a43e3918d03d2463cb15806302f604f448746818d022f6a32cc65914862b8c1228a7a8cb31cdc9e88aef0cb2242248bc283038924561c681e702de1122488c5f50be22902487cbdb01661a02483c52f120d242e8d0880daa062912309c53f02ee16f42f885290c261dac45288a7075246a444387e9101a5692476c5f1181d1cde5658737140e11cc4768aff12c2290a476d1f506ed1cde503873715c6192c5214737831e1cdc5e68901121616f44768adc92172f34480967f121607b456a490b8c2a22bc3eb890995c633bc53d4737831e2f3448089092cfe185445291a915c61cdc3f549098b7a2bca483c17f18e1240eac19260920317c457948ff85be27da47ec2df1461158e16d85628147028c8f748fb88ca44da406c50d101923e644c8ac491db009457a48d98bea009457f48d5813e0472218c43114752326b059190918f17045be48b787aa22da460c18f145d22fe3a2814d8a9a05349a148bd872a02a48df48a38b8216dc2de8b8311462e6a45bc5f5116d22ee2fa8a4a9173524455348b78a5210ba180c3950e8a1954a68878f0f120c049ff48b387a627fa458c7452615228e1e18b968827358c8ee428f87e2104a094c22b080e0e1c3ae87672b7e55941479481024203e407d81290d7600bc015464f8c1a35143ad80f30c9d22860bf874d29e5227e1cb87b304ca1aecada489787f65322449c3c905990c9e3018326910b0bcc442488f825e462a442c88516e922260c194928433113410c9262910b0ba457d82ef0575115607b85628433132427f821906e50aee1d18ac083d71bbc07b82bb03d60874a7b43a189fe490422a83a091033ad476784811d5120fe359883e90f70ec49cd486f8026003c0cd46b390de1acc228486f8922127424f8ea490bb3dc47b181a71ca1215675d960309163ab241fd6691d7120ce029845c902f01fc0c948138eb61e32408c0112b89202e050809700551f9609192968fc7060c3a8454180fa070a26dc54109b51f7607c958e8fb70c0c0a394e28a0307ec280476f8a3a04523a8c0a923811cc6ac4807f09751c6e1c493188dd30bcca6146cb8b921642356c6b501111aae23c878a8a33149c28c450189fe140422b84cb00551a3e07681e92352213cb3d464f868a19ba2cfc52d12a10b461e0830105a1105e2cf84168133102c6de809883eb0ba40fa4145872205121fec3e709d203740ed8545028605c20a2c099028a202a1d5c0d1011a038ca6d42bf87fa05fc3a682bf11b223a41d594c08c670fcc42a45e985ee0dac99645e5836a14ea17dc0a9073a1bac17d92328b271bb416e90ee8b131ff40eb4445aace054c222454f85ca08ac9ef8985070a153a2bbc093005515a6174900484270e243ae95cb01520ba4adf822b27be09942b4828f01f2084c015454f81f603e44e3802a81330b9413c80988a8f1af429d451581ee14522a2c0a905d2044a17dc16f03850a0e0a281550055026604c828283eb0e14a3541f383e607d4421400d85f6003228fc0eb022913b62fb84c50a3e13b229ec2dd05b627ea279c3fd0dda131429184f28a43131428f8c868a37)))) (q (q (ReplayFast.packedGroup 6 0x2e0a062c30b05a203d434d8b76801b185445787d70fa2296430a88af0fae1f4445387c704e651943e780c516ee0fec190817d2afa03bc3c9800d2ca50b0618582d1010203d413f82a7058216bc05883950afe183c3e183ef02b21d143c48cbf0f1e265435a854b26850b061fd83210c2a05fc45787d70fa22cd2153c2a707ba1ba2153c30b05a2020415385af016222f41f742a786160b44040861501ea0fec190817f04fe02c42f08a5084ff0c2c16880f507f602c4040857f04fe0a9c0dc875d02de0c840f385b52352213c21b83a92bfe0b021d4c3950752255c54d4437901e0f743de8207049220f2153c27f06160b4407a80810afe0a9c23985b501620e5430787c3095257fc21b8745197e2aaa21bc23d086d12a61d48a9b0e8a53aa239c27f054e0c2c16880f50cc22a92153c2fd061602c41ca82d101020f7432a82a709522ada153c40105fa0a9c452427f88e60c2c16880f507f602042bf80b10cc618c42da827f02b21d1428695ff0f5e05bc0f391a9109e0b02286c50d198e2a6a318c3fb0c61198e95080b088e70c2c168808101ea02c445e83fb0afe11cc331873888e715fc2398436869f0c2c168834f01e91ce639c8a98801b1d2c00642d1816222f416848298a3a22cc64985d916cd1ebe054959e8e8f1d1c3d0cb7102fe2cd23a3c8a5235246340f383f716691bde8e78a508cc7473c0bf8437064118c6190817f152d1586af3898085a302c416881512a2514365468a9d120e2a8226bc5f1156d11ce2d791cf152110de55c85af157d0ea654f85af15410d1629788ca85a30b44b0580b12a422a941a2802515890d1616880b12a422a941f88a3b28ca2adcb0580b1072a0d142d785bb157a09c455543458162185419088a5114e05bc8d487c70372074c54b812f19b60d1455e400d8c2a229c45283212afa30cc421806300190b46168960b0c2a22bc3eb80b1075254846778a5887530b44b058615115e1f5c0589521075233bc5b643a98c2a02c4a9088af0fae0ea467784228753185445387c72c7a04bc45787d701620d1467780b12a421854452888723522dc429f8cdb166a06e40b78591064255ec1d4850d27850d161ca92570eb6351437b86f502421d0c9be878a85a30d14168960b181e29c21a2c2d101620e5453485af0b7629ac1388a5c85a3582c1688345048a108e6078b76868b0b440588395058e16bc2dd824516e209c45b042d1aa4202c2163c24516d90a9e6f08ac484ff16bc55b4271a4ae1d6c6a28db9024108de2fa8a3a82f72d3461b8b96816302c4185802d05ca0194058830b005a078c0bd81ef0db614a430b88a52352007c11b8a2a82f7078c0bd801f058d05ee058830b02f600b211bccdb142507be3cc840b1b7a0f8c17280e103de300c33141ef87c609e417280e11262011c152956305a200aa0f1c30b005a02c40c7817b84f20b940aec0e123a5035e2f88a26816302c406b818f0db627fc50f82b11449035e058818f08e6007c13888c0816305ec06b8c1b016227fc50f8a2702630b7c1e985f112b102c60ae80d702f64f3c0a48c1b10520f940e3961903c60c2c016840705fa0df494581310ac20cbc13f802b046e07bc10880b083c7078cb3f8b3512862d320aec30b005a035c0bd8c1b02b6078c0ae8b35169a2a5c16f83d30b7a4b220f1c5f12c3a2adc26b8b4c82f747d406b415d82ea05ea06bc15d01ae287c4f9824513fd057615380d702ba078c52c8a6b127228ea0f1c0d70bea192c2118b7116ee1d142db967f166a203c0dc807d029a064a0aec3ff03c6057452c893914d505762fa864b02ba2dc2153c2a7068a2474aff864b07e218c46778a7114a2213c49f81b8868b035c21188d316ed0a9e06b830b005a0ffc4b08a59147657fc3188cef14a2213c20382fd086d09c6185802d08e628ac3d082a681af11cc06b8a2f0676303a06bc34501ae2b141ff81e3957a28ec2fa8c7e81af0d1406b81e314e22e6c45185f5131259fc4538b5b0f8e1ebc19841e394e22e6c4c588f881af0d141c7830b005a1d1c3d080d70bea12ac0f18a5081af1d141ff830b005a100c63f80d714d62d4c2e082eb07b609c45be87f5198e1ebe09788b88e8f0c2c016960b05d61d1c0ee88a52c3218523a3d619121d0d163a38ac5061600b43d089470e8a0d1451d8a97155617d44df4747861600b448187af0ec61d1a3d7c9490e8a0d144588a71025e17d445c87f50f8e46a445387ae9293228c4874903861600b43d089470e8a0d1460785f52c6229442e085311205251eb058c0e92870fc42f888f318fe22bc4a18a929273594449bd1ab19dd24ce0c7801f145524c613f80f90996034c05f492f8a6a498a168c0fb05a124b65358cdb14a1158617e856100120cba494d3f5114d12ce3de84b2924f12248a14923859e0b2c34c83c892331bac5b749099f82163489b48b987b617d40e944f59c5613d4384870d22d913d68b9871322dd10ae08d84f50225011e172827907c64ae2016c7eb008e00b4239842b06761aa2215d1f5145e112c512429387b60a4a19dc5f513e500b604085b7008e1fac06585f10856100419d802d06622422215c3fb01962e8c40388eb0be217d423983ef1836551c53843ef972e473c5a6402d87ba1e64016404781021fac02383ef0855172635e826e8857023c50f43ef811e0fbc33f80ca87df) (ReplayFast.packedGroup 6 0x1d7400383630b1a162c6098cd718d10bfe2f98617114a468400192cb0c561b7c1f8860f0f8641a417f8ac4863b0b8c0318aae85c70b8c0318017058a018c2b042c582a6319c997804f019e18fc07182c485c70c740318b89002e0b8c031800303d22c8c2528b4485c70f4c171837a87db16bc592437b80c62e2403195e7170e0fc41e985af2bca4b24190832d01da0b5c16c816f02fe0da4577946b16890de61f6967485032cb41588b5a83d30e2422240ef86d60d0a031c0ef154a03bc03180171396050c07280df050103be00b896707660f3c4e5814301ca037c5f1860707e20de426b80ef01da05c40f495eb23521474427841905ae021c08e809329fa03f21bcc96707660f3c4e5814301ca037c5f183f105020b1c34780efa70e03bc015851d0126497416b8112858f023c480428182e21512077d3870aee045200bc2c701de0a042fa801701da14a4af5837907ee0fec546821314e50de60778281058e17d400b80ed2bd60fdc031821316690c363f5940f15b90b1e077813305010a66091816a850303bc52c427f87fe15c2122c0a92b5103be077801701da17d429495ec846f060c3ed40ef802e03b41f881e9100e23ac8d4884f000621b41e8855f083203bc11b8cef042628d211bc3f1083203bc16b83ef046e33bc51e4237aa861b9414c420181520dea0fac7f50f8e1074b2641eb96ce0804571413195c60b1c5b04117840a070a01bc52511f5005e01b8017022e28dc2e28a72822f00dc00b80638b3a2b8a01bc063002e00dc5528c9316cd00de0f58063002e04c4099803703ea2dc42da811716c107d62fa8747232107ae0f58063002e2a941a28b6683d707ac0318017026207d401b8b7083eb17d430a857f04261d1a0f5c01700c604ce2fa8422823f303c59b411781560ba4256822b070a568414087670bf1018e52c801780c6005c0988117023e04ca0a0c1cb08ad04ce45b8a7a823f04c400b8063048a045e08b808f1461045e677884f235246340b780ef022e047c4c18a6a823f46a492f890a822f33bc42791a9231a20ac8d08cdb022e29441f883890eba07ac52141178b0e543c538406380c6047c1ea85f507e2183c8c888a5114e22bc8d487c70fae46348c7962b12a610640b78116823f000c08f8a39146607d4605411f99de214c43e8c0b14c5018e00b813100c60aac1228961023e04cc01b8abc8277000c5444133848a16d455580ab0a6a176208fc5f500062a2c8c888a5115e46a43eb918d0abe05bc3024063802e04c40018063046e28cc0fa919080c733bc42791a9231a05bc429887d232210cc5388063130612aa031c9310afe16d44968a5d07121d742398535086100de2a4864e802f018c00b803706361fca01bc3f1006e185419087ef114e05bc1b487c7231e02a48e4401780c604c400180170bea17cc1bc8a46806f143413f40178c2a22bc3eb88a70f8e0fc4190816f2bca155c0ce860f2cf6005c01b852f07a2143464d832d231e58ac08bc2d706d204bc060830d0a7602a408b40638262047c268855700c617d41bc831b0fd5018e0ce95e50ff2185403188a7115e1f1c3eb8cef006e0f4428692c9231e58ac16e813b026602cc49d8680823f04c408f85f502820de615481f587a20fc445288af23521f5c8c6855f095210620a0c00306f221b208fc4d10aae005e30a88af0fae229c3e383f1064205bcaf2819d19de00dc286855f231e58ac09d80b317b61f8400b81f5128900de031800310da25048c7962b006e047c0a080b30fbd0b1e1fd80f70a4a57aa098c1310bc229541638a9e8bc304c433e8a5900065a543e3940f162d11561fd82db2a2e20c422a42b186d6329a13fc003148e0ac45194131826217d413f85e1054e464404788a5115e29dc8d487d7231a157c0b781f51521181654c81f514f91786122813084ff000c1228a88826328ec534813104fe0fc445288af23521f5c8c6855f260a12a60b784a88263000c52481311465152e06084ec857b0b6c15e441da352468420e45058f8e1412286c3f107a24b2430a8321065a22bc0b7836b0fae12a2282cbed0a0912a607781f5111911ce1c495cb080e222401544578c0617b42658326886f054c30292cf0aea1d04b21443182ae115ca3f939287df294c51a8433149d0ea623c86d4869f3f0c8ae8585227d0cc628e811a85a30e6c05482f31b1e227a07ac6ff01e907061e881c0858305f45c442a7a81e1f1c453827f8be246420e0c36b0c6505f657b8849157903d63778b5b158a0fd417b852904e60b6c30888a510860bcc6bc40ef85ba23f2062c61124aa16bc52d40818a7655ca006d53914c5000e05880031b9a0c2c058800305a20e54040857f0f560d3a001c30b05a203d41fd80b1072a020400685f52c1608dcb0681590e8a331cb188003018a19fc3e8884f17fa1eba062c7bd06621bdc538400d86160b4407a83fb0162020413f800d069e16bc0628a690f5e05bc0f391a9109e1f4452c40c586160b4404080f507f602c41ca857f018a02a43d7816f03ce46a442788a50fa220a430b40c587f65914b2b82d90fa21e94055884f025e46a441c400d81624a8413f830b05a203d404082a705820ce400680c506160b4407a8a7108622962062c30b05a202042da80f507f602c41ca80c505b21f443d2884f025e46a48d081e702de161c0e0950f0156)) (q (ReplayFast.packedGroup 6 0x463c63c816f025e0da42244035815614d42268373125e13fc1cf873b00690c862a184da863b18a457283f5166d0c06060851d02390bfe3b9864285c71aa457242e18f5219ba156c2ad2bd50b463ad866f0465086e903866483c714ac92a84411039026604c800d05e2183c0f1821b015247d406e811d0a760bc405480dd022647d4b3c839b27b6070c39380770583483ca38421b801a0264178844f04361a6c538421b9486078e00688f70133003404c8c1f07fa03a42f781eb0132003406e8c1f0bde03a41fe821b07a2183c160852f2bda18ac07682d703c50b060478aee84af172c46d409994b202640478a428133026412b960d2c160b04168814109550b4600683d105620b162a78a508583003404c8a7107a21bac680836b2a3e294212bc2570a520f442178a4284af003429495ed0c2e03b445787d70abe261452840999496086c00682570f32026212bc00d05ca019430787c304ae0b042f7960b095615244d242c1804a29c212bc00d07c615fc18083208437023c3f541f982de225a0f2c0d104f20b9402393e7011a038c04995fb2331078e0898cab0231077e2a2839d043e091406c8123075505063cc860d0a92260c0c2818902820c9a01bc5b5006d074e3018500836f17dc2cf4041803201020c7c3d106f1060e5f182c482530ba4094417d872219620bdc529052d011e06c804682af0f84a9f4147833a0dda09fc6db052d04f60ce81e2805b0c2c016413b833a06da062c19d031d0206170862c80a717442be40418042095a00bc5370081003600b80530bea00343548c0f14f604ec5624053802e014c0ef8a3b001b003417f8016801b003400b839b00a60204055918b038604f40a383ff018a324c5c6400d80a6005c04080ab0736070c8c58147018a1b7c0fc81df14c61b4c0068a710f7a41a2006ca630da60ffc0068a4305d605c442c8112818b14d42268219097601fc0fd4081802e0bfc00b805300060bcc05480c5079e091410f816f025e02042fa81d30fea1f1c8d488a703ca185c07683308103014c00b80a9072e183c00182f3113e091403e81f1043e051c0ab81df027e05ec13786af0102077c2988a7114860b6c27b417b982203d412193450cc904fe52f9631181d02060b88931010104ee175844e81eb090c11140cfa3c2086a062c8e129360bcc1cb80a90dd2227c122821f00fa055c0a3819b241e1ae431b8cfc80a7014c55b8053018a033c00b839b07c254fc8fa8aaf089629ea067c053018a005c4548ac4818b014c09d80170736000c0678517080a1ef421283cf027e03d4062413f80a628ea067c01700a604ec1cd8a3b07b2503c06287f50b7646a45628aab122a4efa062c5f1027e028a04dc9250389014e00b80c51152014c1cd91f507c254fc0be8b9680a7031400b839b02f6462c0a7814301560f84a9f80030136014c062801723ea05ec2d783e1073654fc16080170736462c0a7814301560f84a9f80030306026e04d871b019e47cc2e985d10e9e0bcc44f4183802e22a45cd417b802e0314454805323ea0f841cd953f02f61ac40bec3ff170e54e4579417b8b761ac41ff953b15d104f60e281c3025e05bc98688b8818b04f406280170a2e29a44b08b96827b014c062801700060e6c28b817b0156462c4b2818502d6014409e417b8b7623b45c1413d85e61722062c0c507ae014c00b800301eb582cb2b80f501560e6c171918b038604bc0b7818302d6012c0e987f50f8e46a445381e50c2e03b43b740f594d216bc53540c580a6031400b80030a2e582c6078b2c818b000c1f68b26814724a430a4053802e028c18e805300060e6c11c949b05e602a444f821f05a21ae4111826e8147014c00b80030c1e028c1cd82f30152091410f818502d6012c028811d0a8e09ba051c01700a6582c17980a9048a05bc0c2818903f6044c076957a80a7005c05188a900a617cc2978611114a468400b80a3063a031411c813d01ea05ea09ec17d173503d600b831d0da614bc2f9823907ae04f465280f4827b2b5409e8afe818b028c00b88a90006014c0518017063a03143f5431d87c22382062c3fb2a722cb2051c01700a6134436f80a30da61ef48bb40a3868a17cc29786110b5a29c2029c01700a647d45c4801723ea579c5c380171152005c8fa80a307020bac22a8aee8147005c8fa8b45027a2e32029c01700060c7419682ff2c16014c30a88a70f8e258433540538736582c5318a7114d203148c580ab0a6a070c0c1816b00a6028a062c3ff080229742988375018a290c45282eb2a7e46a48d083b10766520c8db80ed0dca52a2196c01705fe582c1908615114a229c8d087c7281e05ec5c8432194d62944538813d14d10c7600b82ff0006292c4b08b2c85ff1ef4a4d42e38736462c05595cf0386018e091819a802f0b8c5528017063a0b8c03186df05fe0b14369905119d214bc2f98b6d18162294453886b09bd0bfe00b82ff00c61b7c171831d0da65914828411faa4e047a18ec2e300c62d9a17fc153043d0b8e17182ff063a0c8419680ab0e36142c54b432d863a0b8c55585f30a56185c45291a9231a05bc122432180060b8c54442ff85c62af400192cb05c60c7409d82b105fe02ac54b8389038605bc3ff918c85ff0b8c55e82e3063a04ec0318aab00064b2c15885f307e214ac2da8321065a05bc1b482ff152e) (q (ReplayFast.packedGroup 6 0xd0c0b7889d1226000c09d819d014600dc053823f0551029e01b80df0c0e1d8c999920710f60782051c00317350036040802506e20f444a9884f23424f84012808106e20f444a9885310fa23cc1a1816f113a244c001800d169e19145c94081854e0202048c0c5004902060488081004a22b459a40918102000c012813b0c0e003404880df014608645b088b301e102460068025033a02444418a168123000c04080911232597c15440918be2303c040c2a700062dda012c01501020fcc03280b1001a00942e58a0d07a214a42b884330dd603b44ff8d01060a173a012c081004a0052040c2a7010100560328003145d003604880150fd6029c06185f50019030e06180151485030e00a8091014e030c3f5801f0196035c01b80f307a2039c1b888531a0221f400187b1123d03ce00f82a70196035c01b8ad90a5203c62e0813881af0a9c3f5800315be0f441b8892b1a01032e29489d281871fac60785f112220a9c23b8adc814f00540328a068123019400a800314121fac04882ad1489024600a800300ca28243f5801f054e2b9448980e715f2214c43e88f315ea00dc294864d15d500562e2869b002a023e0018a70802b1a6c153808f002900de06f85350185005600186ef05c614a412b400d83ea154a001c00d0162000c01b400d80ca003400a8091141a192c5254015801a007c03280e9019602445d08529001a000c966801f15122c9c16f80150c5617c45924091801a000c58b400d81220ab404880a706e20f44006891312a60d0c535885302de21f44c188c8814f00340018a5881230244032800d067627cc5dc80f08123000c040c065143d003600f80df01220f44040837101ae005405383f1113a254c8d6808f0a522d4c42980ed001a21f418286190432231a06bc09101020dc41e880a701ae10f42e585f11242351444e8953068614a43728b4d109e05bc43a87ed0a25035e1f8843910a621f41639190814f02444898081803e019404883d10102005451582b1011e029a040c06501220f4404080d712b627fa040c0f3003e181c06f806501220f4418583e70632165c29480d7145657b4217860d0eb603b4503924908160202079c06501220f442bf80f301ae586439b89fe81e7019404883d10a52035c15895ed085e284c0768305140d024600f80f3026600563ad860d038e1e642a492310b4613242658685002a02443519609279904ce001961d00ca078c09481ea81e701940018a1f16e216dc18d852915c6186445291a90252581a062c0e90189030e49784cb26b2113419e880b08da0242051c31902e60c12006c91315ed000e006954500ca007c006813323ea000c06588bb0a2e1ef41758a4b151214a459383db12fa05dc30985b7114e31c459280a30f8e2c2c09781d5040e48743ae838301820ec437a80f32782104c3c3857b0ce2030a099c1470a2e007c8fa8065001a0ab40998a6a828f14a4032801f001a145c51591f50676185c45291a919b604a450940cb80062832016c2e706fe5494a61400d801a067401682990fd6051c8fa88bb0a2e032c5934299853200340a391f5055a145c53542ad8bea224214cc00d131a051c8fa8a430b6e0c6a006d5370019086629a8218801b003414c800d140d0a9e8fa801e853316744ff423f908a28520f1cb3516da1f6450f413393e6184c534812902ee03142db857f14a224b42b283f70696200c09787490fa608fc09980f3198e29720e8c3b12cb905ee437829882834e2c90d813f80f6044a099c52508ca1b2c3b541318b9a144a08fc4372acd03c6032855f116e029e5098129140d0266a2f8572805314d418a401f80ca031400f8a2b018a01945128065018a04fc08f8029013205ec30b88a52352336c3de80f1014e08c4509411f80ca03141e28a06814f27cc64989fe813303140328a1f00ca026405880c5141902661e8806512660ac40628a13013204a4014409980ca031450383c5144900a603280c5145e01940628029144901960548099001a00dc17883df073610841dd806501c20a941f585f5085604740768728812706fc0e18093014d0196006803705e20f7c1cd842107d602642fa8065015624140e1812f02de079c40091a90f8e22940e883010c2d019601b800d05e20f7c1cd842107d6183c4709679013217d429d85290c2e57ac15688a701da14143f5403781320cb401b800d0262019409981ef16da0a9c58b4065806e003409882e5065a02642fa85290c2e22948d48141023e00345b682a7162e01941ca82712c0d047e196811f16ed050604c832d0a5200dc006813105ca17d430b88a710d62db45b38b610d6e110444d81e31ba22c5a08fc0990bea0cb42948617114a4684006811f026100de01b8131065a02642fa800d0a52185c45288a723521f1c6078141068a581a0a0c2e50712019458b888f2cd9047e6ea811e806f003409882e5006e0cb404c85f516c2108c0a0843b16e216d49d44037813217d419687e7001a04c4172860f0a76303c01b8653068900de5b0843b006e2dc2098c131061907ae3548ae2826300340f580e1006a04c2186c52901320cb42fa8617114a229c8d487c7061907ae19680990bea07aa1a2cb77166a32c44c1430da4be0c32098c0990bea0cb4098433185de0a8a077c16f01dd0cb629480990bea185c45288a7115e46a43e387d7231a) (ReplayFast.packedGroup 6 0x148428c8b6701ee14dc571801f226d01663d388e711d21f4c3ea81310b1d00960018b750c1202c4a8381b700ce189402c81110122287c01287cb073a0712012c00301622dd430480670c42174c0488a1f0c4a0164084810f16c2541c5b381b716da11040bd8a5905a22ddc37580b305ca2a9401286df01923bf2059cae30dfe03dc7a0409180062dd403386250c1218840db8b6d01622d842df80e7018d01660018b7500ce182431080b116c2541c5b381b716da110402c8a1f0b7e039c894405980062dd4304950716ce019c31284c50c42174c28e80b116c206dc5b6844102f629640a38ae300b203c40608091021a13b4434887310ea1ff4289949f08c62c5c2d293e70312023401286df0166123475340f18006019c5ba862501622d84304950716ce06dc5b686210ba6051c57180590a3a11040bd8a590bf6061c43b886b29de151407c80f0830f276c076854480b3000c5ba86e50dd601645bb40f180062dd430486cd004a03c415185df0b4a082c07141478a2a21dc43f886b101213b444b80c102de16942d386a7291e4b5c089406780062dd430480672a0e06dc5b6817b14b21eec5bb814703ae2b8a0a3cb7716ce02c45b0852d098a061ca81827f05ca2394076811910d6152a033c003036e05ec52c8b750c12541c5b380b10a3a13140a38b77030e075c571950304fe23ac07681df00cd075e0018b750c12541c2798b66836f000c5ba86092a0e1b8c28e952b0f762ddc3758b67098a540c47488eb0faa201c2898463173e535a0c3cb67098a17ec5528025019255bc271417b80062dd4304950716ce02c45b081c70c02537c30f8aa50a3a1b4c36f84c502f62ddc375950311ca23a443587d5118a06dc289871916da118c24585490ebe45ccacc86f882f7000c5ba86090c02546a0afc7691bf9051e00187bb16e904ee304830e8163000c5ba813b0c120c3c5b3800316ea04ec30480b1143e14e4968862525da174c5bb86eb0a46051c919816f03521f14809414780062dd429c90428277000c09d8b708163000c5ba81470bfa2db43008a590bfe2d9c2f780ab0a7205ec5b88523098a061c0f0815f01622f4427086cd087e075c0ee84c109b2157406c80d122b6038c17f40b18006057c5ba8539028e17bc2ff860114b217f45b6817b16e2061c5b380ab10d221cc43a87fd0a2a527c5718b1705ca4f9c02380b083af000c0af81e116ea14e40a385ef0bfe180452c85fd16da05ec5b8818716ce131429181dd0ab2156c270886910e621d43fe8515293e075c5718b17079e0b940f291d482bf000c5ba8539028e17fc5b384c50a46189405580c1022a03b413f815e83c3000c5ba85390c4a1e4c0af41dd80062dd429c81470bde17fc3008a590bfa2db40bd8b71030e2d9c26280ab136e211c3fe87d50a2a2b8c172811d01820794a4f8b16830f2d9c2918aa528ca009436f80c91bea2f448ac8b1d10e6156c2c4417b800604ee5ba85390c4a04ec0af4173823a045417482b282bf1eec5bb414780062dd429c92d116e2187c3058b7702771bacaa1813b11d5039e0018b750bfe17f4a1b847b28765804198800316ea180452c85ff16ce2a9401280c91e05031e0018b750c3a17f45b685ff16ce110489440b3804a1b7c8904067943e000c3c98b6d16c221c442689a916ea039c28e853716ce17dc22084ed098a1baca77851313b61b4401286cf00ce119c05994df14b2031c190883481cf000c5ba8b6116da16fc0738b7125a217fc3008b6714b211042968137222e1f2c7c040e7911605dc073413b900e15fc09d80ab028e05bc8e087a0828f000c5ba8539112e596c09ecae301da55ca09dc80719d6287a09cc79b0f3a0222099c3d526ae49d2079c40b28ad03c61d793d881cf14fc2d889628197483c03e94dc814701dca6e4093801a00d6001809301462cac5cc8a6f006a0d345ab40358006032c07380031656000c37780f7086a497c5c58801100a03843e387d5281e14645ca80351701032e00180cb01cf084c57d40cb80060aea051c003012622145958b99173a0f441f9823d01462bec1c481dd109e59ec2a78ac08147000c5958065119e2d5a049c0612a3a17f43b080ca80c3028c07380f105be2e6c596806116b603cc1d18cef15fe214449887c7012619aa079c85f171903c621980a281cf10cc5384093871214dc11b86e30126176c0c383268147028c17d8b9a81af39fc90d938b2b9e06f2051c2fb158a028c17d83d501ae153c14040d7814e2bfa06ad23d0231032e10f817b0489028e53580cb0a6e028c51d40cb9496032c51d8a710bd20b12065c0cb14ca28fcaa388eb100e07e412240cb94e213cc52140c580f64eca061c5ff1a5102c60b8811a814f0fc41ea8414814702a44e1409189e250ea047c83f0d66023c2288495223d023e250962e81030f9c20f80d5053d019600194ae806f2d842d88b6c804b2a943698b66803f572c90d401580062caa006cb750007000c03280b08007000c4b0800c8007000c01b400d800600345254003802a17d444885f500ca000c6078a2e802b005400f8065001a27cc2de85c114d200a452e401582be00942fa80152b0e154a012c08f001b0204051843301220034012813d1511028e0068025027a00de0018b2c801b0204012837107a2254c42791a127c20034012808106e20f444a9885310fa))))) (q (q (q (ReplayFast.packedGroup 6 0x28c510414594ba1f1c5558031163e503c5bd8bbb016103be2198aab04f6088410683d5053e2cf4378829707aa051412280ef163d0a7ea8f827b841a0f5411e8ae884430884219820d07aa1bac8cb8d01047a0b5c1b491a7246603b40b78ae9053e2aa4a35827a853f26145be827ba39e2cf2110cbbf016108360588a5d29be10cc55541ef8c161efcb4741b38b6604dc0d9927281a3067c14b40cf8bba1882065d691086a2de2051c359006900be054802f05de476c1c6841107760bbc10491d32b661724070853b01a100be1cd83f3080a0f7ca9f80030dfe38bc06580a907760ee4b3c82ef0146082c106802f0f6647ec06880cf0a6a038415295e1064e02c2067c0cf0a750346177811d02360344ae140cf8e5a59640e1402f85de1ad435e8777038a070c091816b284e0224486853b005e0472065c0a907360fcc1dd83df2a7e59e4177829f0542038439380cb04c9028e1cd82ef01520374089811d2cf20ff407493db0a761c9c05182c0808f14e40674031808e1e642058dbd02e209e417782cb03de0f8c13d822d044200c21a3c3471e210f360bf81be817b02f41e6415d82ba4d321edc40b0242224a197c3e5038e0bf49da876d0f0a4d8c35286c904231d0c108832e87af0ec4a6143d387f211d2175c7c105d50eae1d583d707a60f6c7574397872e238a175c2eb0c4d0e0e3698a6286ff04e432b40cf87de02ac017c301023500b6067802d005d033e1bf9442805f0dfc11583831856100c175842124960ecca94877704ce00bc0674423a1ca1c1c87343838706108a212d5312a05108e203953f0762356220fd40f03b9107636f82a721fd007636b801d1eca06a47bd40018d2a000220ac1af2021104e430862087f70fec7de90f9034a3aba1fdc3fb1f5e069c74943fb835206c472d41eb86de0dc40f543f78f260242196c7c300061bfc19643f5aaae084a1f9c2ef23bd0fbe055853902390fb67d88e95034e43f21edc3d7090e3b021ebc3ab07a612742428eb087a7128424f8926878b203c3e143ab90aa580c251848d22710e8e82e8e7527a640ea061c53701850e7e8298e75034e3e6a1c0ce571f2a06c47c6437ba0a640640d88e7486f33e6c82981a920310dde2e993e2835b53e428740cd881203320d1c1b11f29067e42e81a3033e06b47ca41a39cde068c72b4375a43e504400d800f038606f41ca816a86e71bac3778af0869b0fc41fd80c6869703dca628896814f081c0538236868b17549c8433d8bfe4f94a83433b842610d411b427b84f6034405f84cd0e790ca61ea83f10686079c1b488010ca2071216ed55300b60a5a13fc32901e20b7412b40598e9a016211fc23f05b609fa198c00d05ba08da196d0ef0652095c033859301e10ca616d82df018d0c9e4408327091e120c8964327a29a126c8874321a2a21c4c8a6431baae607ec29d4319854e1b7c29d852722d10c5618a968b1d190c563338499091a42e2189d5a30626431c25190c88627123424790d8861f45642468ebc861b0e5448b4179957a05e4aff823d14f6473c1874179957a0c3407c955313fe306c55b853f0b6605e4187c38b152d0c3607c9553157a27fc53d954711d6201cacb4305854e41a2180c0ff01350bfe9cc818e85f718dcaea42f1958a07963698b8c83bf07942df81de85cf1e2c9e086bb0d590846108831280630f8c1e687250062036417142e5865219e4387871722fd0b8e1d8921085a311c46098734858f051403242c58c8e084a0c0c4b50092117a000c3410e4606043a9800111ae208495342bb8c164ac430f400380062bf2158c00311090a5e0018296846b000c11a42ad800628a2154c00316b10a9e001958a8533000c468428180062d4213fc00313f9095e0018a78847f000c502423780062bea109c0031715081e0018a6e83f3000c2e141f580062e3a0f5c003161107960018b3a83c7000c59941e180062d5a0efc003169507760018b9483af000c55d41bf80062e620dbc0031439061e0018b6482f7000c505414780062c5209ec003142104c60018a2c823f000c54a40f980062b02078c0031545039e0018ab4818f000c57040b180062e02048c0031739019e0018ac2806f0e4c654402585de235200fc00301622d84293802516e211945ba801f0b7200dc50f85fd2a3a2ddc37583ff00ce05bc2c387a10f4e07a41c488e511d229640df87c70faa04bc0ac8513162e172cb36406780062dd40128b710162007c01b85fd16c216e450f951d16ee0ffc37580670bb6024429b954311d223ac3ea88070a32225c09e409180062dd401b85fd16c216e450f951d16ee1e4c5b3811f098a148452c88770faa17ec47487e90b021e9a00fc00301622d84293802516e211945ba801f143e05dc0488537206a02ce73f84710e4e1a8c34e8fc91f961c147e34091a26e39fc7e04067800600945b880b116c22dd4a838b67088e148200fc003004a2dc40588b6108ca2dd400f8b770c16541c5b380910166148443c87d300ce1652059c00316ea1b94377955515c502460018b75003e2ddc305874901221b94377924915c502460018b75003e2ddc0128b71012214fc5dd8b6c8123000c0128b7116ea007c5bb860b2a0e2d9c0588b610a4221e43e984650b22019e3b087a0803f000c0588b610a4e00945b8846516ea1bac1ff80590e921d3459a8389088e) (ReplayFast.packedGroup 6 0x69c7c6437d88ba46f43ab83a6828b1b4c0a2436587aa465c5004357a276089c88d434d8a66498a19ec33d206e413c1139026868f0d1c17c831320850d1e81281a120450d060789044867f04dc81a433d867a0ae41899020867b40d4119902486773c9479082271e3d0cbe2fe94ec819f175406741ad835a0362195d0bf2192089c86c4325a17a0ae485c431f8af215249a18c16863b0bbc1be41f988f607e218cc47b08d1028e24c80a2862b126c0514313892e028a187c52701450bfe24a80a285f3124c05142f5893e028a170c5b901450b662d880a285a7123c05142c5891a028a15cc48b01450a9624480a284e7121c0514271890a028a11ac483014508ce24080a2844f11fc051421b88fa028a0f5c4a30145068624e80a282f7485c0bd40d98a6e0cf2012c0d90049061e1ce8b00830306843bd417d85de23620b2d66b0639057e338818082bb0ffc20b4155801e0c920a8c60125ce011446f414995662e4c2198b6a827b19c4419412181460c54923831280a7089c02940f18922028a063c1eb0279014e063812901e2031c28b800d00a600541e882b100ca078444e813107fa03e416f8c0481e3145c0068053002a0f4410380f100ca254c1a1885102de1f1c4c1841e81e304a4063c517001a029c28b800d00a600541f88237018e0ac43ad800d07a203c409883712b6d03c606e8c1f015203a4321811d042605bc28e9494818f145c00680f9018e08dc02992cb07e209cc16c805305621d6c098801505fe0dc415c81e1109e21442048785070e20ac3728d5b05ea1f32063c0a901f2031c38d81e0818f08dc16c80a9073a067402982b10eb60ce4063836b0029031e85a90b71d0a08d485991fb04ca51c460880a3093242c2029c3930242031c1138053014e4f3c19d40c78a2e089c0064053844e145c0298271018e0544053800c818f089c28b800d044e014c0638271014d031e11380530a2e09c43ad860d065e05243dc83bb02aa06dc0f18175018e0d3407b8897100a20bc2b180f101ba0bbc8e94149844e014c28b875b065e09c41a6814907ca08dc0aa81b703c605d407b8897100a20bc3ea85630a2a03c40c380dd05de14d413e86a30d3211ac90a85a882ab04c411b83c303c1014e02981218c1a057c6a286f50e86495c090875b0d761e2a029c2270c1a1d6c0aa815d0436014c903880f0d1605f4408801b02c905f611b81e101ee0cfa029c75b0c1a086c0aa815d02fa05740aa875b0c1a086c9ee8053101e1024a0387850d4a06343f2930f03f61c720bec75b02f9086e10d923e82fb1a2c2d4415d80b6014e0aa82270a7604bc28b875b02ba48fc3e5817d065e023c0298095098d0576113815d02aa0a5c29d80a30a4e04bc28b875b02fa0cbc0a486b904664f4ca088293854a0fb2119c5a9242a53fc36f82a7061e44ea10dd2ef0a921caa0bec00d07e2081c16283d50f8e2144198841882b33f7c7f8800120c9055610d815502b205743ad82330efa0d9435c82270146183428b875b0d7602a40be845f04fe0a4c3dc963b04aa149c3814293814618342bf82e1271a1a44293841d054e459c83390a3116a3af2119c78b237a02a4047421b81461d6c119878b065646f4054821b04d508ce113815d02b205441b2860d0a2e1d6c35c877d04661ee41de963b0526028c0be80a904aa09fc1ba831484670d940ae86b9044e14ec0aa815927ce18343d682e11aee1a649c686fd0bc6179c22f86c904f60c7c6ee810f04c90576051822724ae183428b875b0f3208ccab482d307720ebc1de83410632204c34c80890a760574363827f24620d1c0a88969015246f41ba82f8868f14ec051900d00b6095413093dd2cce48dc17c4341ac4234f218cc2d30466028c113875b0f1a1e2434c91bd0e865a94360941102ba190c8c48318867f0d5c1a08f17067e3cf21a0c341068d0d5e7878f34844f089c3dd875b29420fe41ab91cd0c8510be2df80a2885b14e41bb80ab004e4b3c0a784610e61108e29c80ab0386462c11084c1104a1aaa209c42d0b0a160c7d544119f4e10b42c390cc8323048c0c88763256d0fe63048412878b14f447f42e585ca19e41e2842287df4ac496843c58cf21c2c38890ea875708540cc43a7838a066414b438d824e04ac1a440d1a7ba03421a4c1bd01a10b0627584cf0176044a058c2c1069202c21bec08d0f690da61ea8c7a854b0a940d887948037008400d80fc86b3026c08e408f811e130405142d1a7160b420d0c1a10352069472943498e2e1dd2193c327200a411c38b905a864f0c9c38887131ffd0c9e801871520890b06801845320890a9675c81a91cb90a7e2f185510eca00aa149c009244a50a42729230850b0d2400f424786fa1f0c0dc857f078a01f495b82471ece3fe40d79000848f091c0cc427b813e0254083810d0fed05ee8fe93530595057610482ef07720eec5d38dc902b904de23280a2826b04d409b8a84827b04f41b5817a844312fc1d580a2841b199405140ef8dda551c42582db11d220bc17a40b19ffe1c2c80340a38146525c05840a381462d82065c549269d028e0778b830146032c05840a395d2028c16f80b1041a028c14285370dbe2de43698568841b083497680b0841b03bc5c1414594360e9c14940a381de2e0c05880a329be2aaa051c14510a229741ea80b1155600c44a98b1f06e2)) (q (ReplayFast.packedGroup 6 0xa3c93a836f1699008e00082f305de0ac416b801f2596594414791a906de0dc44278b0b15121d8436c8b2c802f2eec1584001802e0ac400080232d2228bc20e853701be1e5c17782dd05f61b34188860913960b5ca8886eb061e0d7410c86af0b2e47fc04ec0ad0441008e1798023003e005c00082b12d2228bc17782d708660d92011c9f3002f0ac4000801705ba0ac429b950701561e4404e80d301b622f4011810904421af4b0f40ab856214dcb488625117a008c04e8d1d011e19b4177877d04aa1abc3668101018217fc96882d7072a02fc0e1963b1ace47741ba8249040a0b5405588e9118a0c3c39040ab85e605940e1816f26fe0bcc0e2812f05de1fd405580f7067502ae57195ff039e203204ec2b10a6e22f401185ff25a20bbc07d4023856214dc1a285ff021602ac04e802281f71e5c08a80fb102206b435e84bf05f64d4a07dc2b10a6e045449880fb06190426a8983912a120a0a05fc4bb2b12130403f87830385005e15880010bfe14dc1778345002e02ac968815509f61af411091fd030d005e15885370bfe4b4400b8035050901861069373004d002666e8ccf01460eaa000c00100c20ac416e82970ea205bc0044061856200043b08297000210741c280a9056246cc3f187510e360e9c03081e903fa053c0c18fa308b600ac73f83b1075e0ecc106824906be4edc08480bf0eee033a0c1c3e5056105ce891910f058a3aa2013c02702e60ae41698ec282e73acc0f5914480c759cc0a940279d9a45b4162914a80331e0c047400180020e7414b400185620a5c17780a90002009c29c918b0386018c091886f097608840cd8671104a006403b842d0a3d009e00082970152018c013416d90de053c0dd406383860e9c03f806282a739e481882352081009e000829701520ba415882ef03860e9c091819b003205b40b9965505ba054c15883111156182c17782d70dbe009c05e841d05e20efc1b581c1125610d20b6c29701520ac41d38001038605bc17482ef0dbe002416e81531322009c37f82f302ca043c17782d705e210741df8793259602f41b581c1031e0bdc4958abd109e210c1438ef8817b209c5a2400180020a5a020c0411d863a9c1898ecc8083010489081eb2255010618a80a322d9009e3e582f480130bbc16b841d2bfe37e2000c0a9038605bc17782d700a6002420e82f1000257fc9df91a9109e32da000c2ef0562002402982f1083a0004084851d05e60ba40b280a9038606240b783a70c121804ab8816d029e0efc07180410986178c3a7846704d64a1c3c587490f46239c41d8823104e0dcc1a58ad08013000408482b10a720bbc36f80a9038606241d3860905d2002430095710306053c25880e30082178c3a7846704d64a1c3c585a1004e3acc76182b91d99002617782b10dbe339c000853905d20bcc029840d0152070c0c281890c12088c2fe88bd03e254ac2a483e90e9e119c135871f001202f42f64223874e1f2c11182f5804e3acc76182271d4d088e1ba91fb08f2088c1354027804e4484162910c804f028c11a914480030bbc15886df0152070c0b783a70c1215fc17492d325a2009c31283770bde1d3c1f287cb08d209543bb877d0652419c0008ebd22b2028c88d400188d60bd47408e7b00023b4a17ac2ff05ea4482235ce9905fe43d2194c0a905de1074194838288d30e9c3e5808e88cf48843bb85a288cb06dc89544639cea40ec1629052886b3a6c88082a521f50e0e1c18a3a883b0bcc00f4135826a28ea1d5ce71086a39ba1a3c0ff07550d0620e90bd21a20bfc74642f9868e0d020f7c1ef05f2409c10d903685f30be4139902088c32b1c123c331201906e60068129048e014c04981b902de0da61f8820707aa0cc46f942478252014c0988369056206fc198824720190da61b48131001a0dc400a4369840e014c006813106d206fa22bc2370262565c0df44558f7a014c0ca8fb6836f0c4c113914a818f031c0a381b682eb05d40f0434da3ea03742d542bd826200540ee81e1040e0db41ec862f24e606fc3fa80532342549c04841efa066408c11990448187030c098829703de28bc375954311d220bc15e82eb140d030e5158131052e14dc17985ff069a27fc17580e102321afc40880bb26ce030c47794f8869b04c414b81ef145e1bac17982eb0dfe0d344fb8bb5266e27e21a6c53701c2046435f811d0176030c1a688dd026e0c3c89e43c58a7a0f145014453945e114609882970a6e188c14b444b886627c2224ce8d046a42f2223c2c5044e3a1a195c32b064b0c941198313218d11161d7932a83c740042c18ffc815f02bca75839d0f1a070c23c872c828f031c0f1836d028d11061ce826e887b18249cf434f869e24242c385831f7510e621c843d0b0e16347a3443d92d63c4a21ccf4d1eb6161478b44379da20c4c7554435862639a2218c431086a3d4c1388f48886b068415c8f4488633d447a382731ea9108e73582271cd105660ac9016883f02dc27384ce883b107417a80f11d0d107674580a32175105e024845d0c6e11d21ffd2d32086413c1f6827320690d068138341209d0fb69c5885702350f9635e842285b3406473a81a51f350afe37682be80b30b6409b805886fb18242fe86210a9259f42ba867b0efe1dc41d38b1906f9035614b80e10a6e0bbc06a43c38d0a48621dece67202a) (q (ReplayFast.packedGroup 6 0xe1c000869b02ba08da053c01f0122029c0d1c43301f1029e00f809103460734a8f80a683470f540e681e108661bac053889d01f234041638130833f587c033c0010092019a0c7c1eb21910626092816300a2012c17141879cae2a041de418584ca09b40289558830702141de81a5034505e6a1b82a30cee4d320bbc1eb014644ba0b2c4371d9505868f082e481cf09c48084099a72e02642bc4067809e047202cc067023e039c12b81d70de601620aad0cf0466431202dc195055a3e447cb82331f1d00f61fd805b05260a9401e8e96829f10bc17081f4829b42f41d690c68293104c208414587a20032011c023208d04ce393803a825b0b1415c82271cca400c60b8ffa822b098412782cc822303ec9e9811106ae03c4138910c82234564890821b228903ee08884b704b60e9408681070002093c80288f5021203ea088c3a5015a042a087c0010239042e08581b708ca0ae4886410ba24245b41199144821340a41139038820b0bb4a594101a18a433c11390e280770ebca58400b89ba0a3401d800a81f7448484291451eae206c85340f781ee39bc8128235206903de21180a3058a4082079d0cb2186089c86e40bb817602d428140db81b6445c75082c5220d036e06d80a3046a44da06dcead044e3ae2064c449218d02fe3048599017a55c441b40bd8c3a0eda055c16101e635da02ed63b103100fe1538fc88047008c10d82a51d4d008e88682ff1d65005e8008fff04e23ff2000c0ab002e0ba416b802300ba0004177841d2bfe0fc420c884f23422e6caa38af68003017401182ef157a0bbc20e80ab18364b2c02e8023000200fc1b8801705d22ca411e8ac8807f02ac60d805d00462c9c15880bf0156037c287803f017a0bbc17d805d08e2484c01182e91256118c12e9018817f0b5c20e841b10a20fc405e884f05de02ac60d92cb0aae008c36f80bf202e33a483490510ef21e0c3bf81f3000e416c8328723052209d406486870cb6134c44a81f8819306840f59047022239ca05fc43303c902f600b80aa816705e455f40ab80ba008c00082f305de0ac405580b315422dac52b88990fea46a405e876124c22cc205ec0230166017417982ef000202ac5508b6b14ae22643fa91a12a062dca059c0010046017405582ef05620b5c059860b0f761d84b4780bd14d6017401183f100020bbc16b813306de2a4c5a182e90ff62b4a05ecab314ce2d245c2836f028902ce011805d05e60bbc0a4805d00460fc417780ab00020b5caff841910a21f1c9398a6a815702ac15886012a3a01740118001033a0ba405686ff12560e7c9d8837a81570ac401182f305de0174300951d0292000421782e90dfe24ac829405d85de0ac4055805d0bde17fc30085fd0c3a1b7c05982f3208e007c158800105de0b5c30095ff0bfa17fc2f78cb710a21f1c05e852323f102f693980be8167000417782d70192107202ec2b10c12000417782d72a0e187c29c810f01664c847d183b1075e0f3c20e80db077e0dc48cb82f101160d0c05e816f0f0a1db41b3805d0b51036e17782b10c12541c36f861f0a72044406d40b38562182430f81110a720bbca8386df05ae014c20e80db01660bc206dd0511ce607ac05182c520b640a418b9038816757fc8cb40ab8562182405595712d1e02cc2f7800105e60bbc16b86df003e41a4064d5ff070632dc42887c724ea02fe0ea8ab701922e1a059d4a1056102aea9582b0807f113406c402381f602ac177803f0dbe414401182ef007e1b7c00081770afe3e649178c25202e06bc7b940ab800202ac15880b30a7200fc01182ef01f61b7c0bb857f017e39840d883931f6902fe0ce86dd245e036c03f8817256e04ac05f808f277a0ccc26a9436817f129cac440ab856202cc29c80db0afe008c0008177015600fc15880b30a7203dc05f40fb807e02ac011857f00020bbc20e82f12ca205e48d4884f0db102fe17786df1f8202fc7e440f7833a48bc03f92b70331036e35e8220817f0bc43839232816715fc0008177007e0b84059833e80b73ef47e082a51cbd00fe000805b00461d1401f844d05c205340bb857f033a02fc9c08f94817f016c15880230e8a00fc22685ff0afe0bbc05f850f05f611c429b837717e600040ce811504422d7c07d40bf8002016c15880230e8a00fc22682e1029a14dc0bb857f033a042c0fd80bf01ee08840ca922f00fa09549db8692817f00040ce88171f2900fe1588537007d016e158802300b614dc000857f017e036c08081090d3a023a06dc0bf0562042c06c40bf82020ac4000857f0046016c15a81090d3a0bbc17d863723fa041429b830b02ee06741bb850f01b6034c22f846f00561ccc09687e51f2a001c7c480bf1cae21041918f8c825b0664917812c821306748ff93dd00fe067a082c2b10a6e00040ce86a70c4a1de40cc93dd23fd0406158802300b614dc2bf8001033a189408086dd245e499c0cc810504a60ccc3b8800702123db420a90348213160c4b64101856214dc0008177020208840828f911f2614247864101856214dc07dd3b7175103de15885370c4a0004080810b04424edc3c1834f087214241fd40bf8afe47f41c9826a81570ac430587bb2d1e107417780230dbe02fc2bf8001033a0ac43b08195002e05dc16b80ab1f3102fe15886012642043ca7240abaca220043e395ff0706) (ReplayFast.packedGroup 6 0x20b422a809080b3016402ec03300ca1e7c00d824f049a00740298453055a06541c040598036090c126800108521df402e4033800200cc8ce8033003608ac000846100660bf400d8243049a1df48cd81c08067006c115833900b2026c13f801b048600047ea824f049a40347fc8e650efa00cc80096332011026e00d8243014a016403cc1b900c9016611c82070802006c115869f0d7604e4127824d003a0004a4c87770f7a01e400a809100b208dc1ec80ef02de060407c81d106c20f040c44079803a04c201fc1751f3d00c60188064803b007400d822b003a0e240ae801b007e093c35e8c1300aa1aec03c80010ea2087c180823b000a047440880fd0a76132c05c80f709de46f422f878905ce15bc9479408812703240db8447217100fe00e838901521af400081130236045c29d401d80361a7c127801d0736087c12286bd024601f4907803f01360c6a01fc01b003a09140b78001089e093c08980ed084a024200ec01b003a08b40cc803f0336048c10f403f80360934346401d80360934127869f0a82483a00dc01d0036098c054825b007e014c09880932a6e0ab405281bb0062034a052c00107ce037407485aa807f006c04f825b012a0074131803f00ca0f7c18e8001069a1ad40548429249604143be87770df604bc1838635052e000c1bc403fa9720192011d2fb0631007600e94990036098c054803f0126027c000802303460cb2011c01b04c602a401f8093013e0004011818d0ec603cc0b895be804700fc00e801b015230949c081c9060602942038022814b006c13180a9007e024c00e86b50d76096c1af81a50ee606c4079837f07920fa408a89cb2b560c12049c75d0812014c0e28362807f007400d80a90d6a098c35d8001007e01943cf805308a6029c156819504fe3edc20583db1a92051a01fd499003b006c04a80a90d7a098c000817f003a47d40ab8863054e1b7c60b8297046e04440ee842f21b6429c1579172803b006c131877702fe07343be809501521ad435e86bb00021f0c3cf805308a64e241568195012609fc1ed830703fa102c00e803e812700040528149050100fe3bb877d09fa509c397815f029e377401f401d8036098c3bb817f039a02a43e18053032a0ab43cf8453038e025435a86bd0d760ec41e0801d03fa049427e8d2b018e024c7da412580020f6c184827f1a3202940ef8fa8803b0f041d8813900020494a36801d07b609fa0e6c0a906c608e43e1840900a607161af8303270105fe3bb801b04c600040bf81c108020f5c1af41c183721f0a0bfc01b015204c40ba801b04c602a43bb825b0efa04bc0bf80f905be0a64161809082ff000405281e0825f01c40ca920d06660c7c15e41038f063fe2079c0010659036e06983cd03c1034e1b4801e812700047d28edf051a3ecc35e82e103ad0226032801f03c206fc01a817f00622c1c07c4059812218f411b401b80b2006a026c1cf01f1008e13f812e8037006c3c1802300770004123402380360004011825901120a8c01d82790596040c3c1804c8113006c00080f900b2007c16f8783201901661cc801a804719b400082590046102c02c8c0d04820f6c9a680e105c61e0c3c0924e80b3000417d84fd07b5008e1cc806480370164011800104ca006c33686bd0d6a022414e82950536082c08e811302e214ec31a946d08160192044c00109fa0f6c032405980460004132801b00b21af4044829d065902263e18001023a044c9fd95e102a50166011800104ca006c044829d29fe047435e80590a750226011800100361b7c21586bd00a609dc0e240238002099400d842900464aac9a086c52a9a1ef436f800108564aac36686af0d7a000c044851d023a4c7404d8341047e0d1c16c40898e32230c98b809080470004132801b0d9a1abc92583f3053a54dc1f5811d0a3a000c38c88c323425384048401b80020994000801b042e008c00d800101c24f6c032805981d206e40298093037604c2026c001201a41a438a904c80371af401180db0002006c08e811b009a034c04d805918c605c490f80f7117e50a202cc00101fa0acc03d81c50852467c3bb81cc8037008c06d8673000214740e0801b00b20cb407b805305a10166000842907ba46743bb842107720eec1f5840500061bfca0486b504220224238873f01e601640e7c2db046d006e0009429283e46fc08993fb00360714214919d233e1ddc95181cd880a16a400186ff05b2030a0e2c00104fe3ff480082c51cc9070601180db0002083c0e09429283e044c45f81708383036c00092a501ee10ec0ccc05300c9036e00081850332071409840238d7a489400086bd0d6a151c08d92d700460d0438a80da83770194063817500a64e720dbc0c9088e028c74441b18666309412f41a58eb254b20d1c00117f6159ca35418b800207fc134415d8ca6062c4b2415b80021a74221414580020374054811c825f000480640a780020ab428d40658122007c053820700ca0574098812f02ea0b0a097c3f7003e0244053820700ca04bc0df869b02b608da097c15d026205148e7812f03c230040ee415d97e24f441fa80f8828b0dbc0f0869b071608da097c5b3178a24d4109812f279d019600a81450122007c0ae806523850576048815d0d3608da0aec0a7040e024400f815d02620ff40d1415d8122005400f8371028a)))) (q (q (ReplayFast.packedGroup 6 0x35c00086df018e0cf402280810f061df412d86e10132059a0a4c055004a020406b80790d9a000402b9485009a02f41c681490aaa0d240a7856b0cda00520a7c349106603da0a4c055004a020406b86cd0002015c06585a92c021ddc00a40d78d9a000402b86df018e1c9c23a847124320134065800f00fe4c6c06881c3037a0e5406b402580021c9c2218149004a07ba0a4c06726e5009636f866d004a1174032413785c208bc09b4147a48e1164035845b0c6e17ac110413785c204dc89b4145846a3b12097c145228d0196032812e828b05cc0518eb482870c843868709229504fe189870d226103d63b9877d01e904ee38b8998819702e405780ca82731e0c0454083815204cc1ce80010105035e06b816b01720e342d341338152000400a9225088104c6437819b08b60e3408c4027804e13d43898709229a0b14767412fa04a40d410d90428253042c389914f22e2089c897403f862600fa05fcf3b06263cda001c0bf000502f605e8002815702ac0014125a642000a08fc37d000504661978002822f0ffc0014115887a000a088c13b000504160a8800281fb135400140f9835a000a067c0cf000503d61fc800281e7525c0014047808e000a078cbbb000503be188800281b3036400140ed87de000a074c3770005039e15d800281cb541c00140e3a5da000a070d4e50005037e3b0800281bb22ac00140dba5a2000a06acfa30005034ea508002819354ac00140c7a9be000a062d2e70005030e969800281771b8c00140b98c12000a057c5fd0005029e3058002814b14e4001409b8a6e000a048c7bb0005022e31280028113188400140878c3e000a040c61d000501e630d800280eb180400140738bfe000a032c0652066089c811406584e203c4810405d8006186c90d80e72025016e02d9033034240da02dc2710572411202cc059217a0c54746405983d60c4c743404d8d860b0201fc0030a6e00041d2841721821c14861403188a2000c01882eb0006013451782970a6e000401f805b234e0164225405b8006013400082970a6e28bc51d91a700b3037cabc404d800600c41758a2f009a0cd450f404d945e00c414b800101c209e400f86eb234e0f5468080ed130a474c509836b141900fe06a80028077031408d4037a6a647f416740318006205437f82970a6e28bc000900720da00cc018811901da4692019c7c1000500c614b80e1078900b63738002803b416c77484dd204d006e03a93b2802b12f4106400d8306061a001c031006600b4201801d003600340018001002a02440f08e1f05ee0db410e882c806708dc00e869b012100c6032801d80a6003400e82310036000c00f8015122606fa017c6a3005700a490c401d801a0004101800d003a09e40298001081605ec001819d0036065401781bb0ef22ea40df401d80a60cc4001819d032a0ab40008f8a80370e4c00d801d001a000c104802b01ba00c40e0801f02ea0da2018c01b003a00ea00dc38f003500be01f80028053000403a813e803700048ce919f00520074006801b041204cc039402b805200341f180010cea0a8a014c00d000203848e983bb233e0194001819d001a0f8c00080e123a60f04104801d003600a401b839300a602b4133966723f6016a014c00d03da06e200ecced0062003600e801f001a0134019802b0006067400d8001005a100c1cc805d0f7a109c02984b307660ab40ca802f02f63f447e78fbf0dbe1c3438b80291fa63f1411982d321aa5a1c755400d80560034016805900bb000c0ba82a903ce201c47595030121003600e800c80b3000c0ce87bd00a6029a026c02b003a252c00f403380560074001801f005a05d416180910006067400d80530532065405387131f9d00be015801d00060674006802d057900ae11b859d01f10076015801d00a603e4001819d126e115a015c01d0252000c0ce802b005e0ab4583402f80a60072015c02b0006022c08f402b85be03e200ec40f00c9000e09880330006272c0a180df01d2181c07293d117c60004043801b01520e74089826f04da05c4ae195bd285202ea001c39d0002006c054826d005e013436f82e5054e00cc0018059040208b4032801d081605b43ee802b0286179202cc001000609fc802404d8066006c00083fd17e20f9c06e95db028a02a4274853b03b6044c0a1839d038601dc040865f286e1c9c324826d015e0ea45db920e805f00cc00d8001005e0ff41f380dd2bb609f40a280a90a7605e435184bc805f1b7c1538001200a000c13f839d003608040548033000209b411693c92ae6151429d82510369000e01991f5052e0f841cd953f0002113c01786df054e1bfc0019062806700cc09880790002113c048802f005a03e40268225046d00ce019805908a6030c3cf806480b3006c000839d015209b410e805900ba113c01781e1012206fc02682bf046d017606d80598112000400d839d015209b410e844f2a42078404881bf002a0bdc45040338262016400ec05300ca0e6c000802f003602a41cb85c7048a0074019826f00a203d495a85a12a4224c43e4806080b3014c032839b000200bc00d82a701520e5c2e3801d006609bc49892b501e900ce1cd801b000202a41cb824504de0144071401d8036000405487b280370074098801b00b2005200dc03302ea017400d824d003a08740f0836d05ee) (q (ReplayFast.packedGroup 6 0x29404d845d001e00144198003009a0e9c1a48013071204c2009c09b014a20cc0018009000211740078005002601340c98348802b000c04d80a5003e005435d821f074e00cca024015805e002400081130136029401a802f00120004089809b014a35dc00a881108b9007e04d802f014a007c01c8d771066005201cc02f003e002400081130136029401ac2c904d2489400a401f805e026c052813d01ed000e004809b014a000400184590072007c12280a9073a087c01781230226054c020809104ca1bfc0288170803f029401a80390012026c000801f038e01d406280d5024a564c9288053020e093c0828445024e037402a4053807200bc0048125018a031c05280350006026c22c80010226010402f818480834f2416480df0dfd007e01880a50072000c020800900b2059c9ee8c29246e029401a803901e6000c020809b08b20024000806101f6096c00f8383127a2adc93a87f523524684b2893e1157a014c1784061814a026c001845901ed0166018809b00b20e4c1d3806102de029401a8039072600240018041185200bc079809b08b2000404280fb04b6007c1c18333127a57fc07a8abd03662ada030c393258d016601c802f014a00d4001809b08b201641d3805f8f06054a02cc039006200bc05280350006010404d84590012000407d825b054624f409a8f6b1eda089c7b84039814a026c01c800308b20084393802b008b02948209059044e40c201cc035007200d435780a50136000c22c8045001a021402c83a30e1240e202cc0590e1240ac113905280b304248284045814a026c0008ffd025a00048004039801200049e993fb022500d60528059240e00e4022809b00061164004800100be439477a90bf005600d484990d909ba1a8c08380a9017e439c1e98031056e10bc576405f80b200e4022802f23cd0166052809b0006116419e403981361c9c01580a50136000c22c80410042011401c9182808b029404d800308b2000401f80210e4e010401581550e1a017a020c09b269900fe052803f008a03ec02040458e260294000802f064900fe0528001007e1c1438990c3062613d201fc0a50002042c02084f5027e00fa001c0010006478402286bb00b218dc052806123064604125802b007300e48a781070a223d82030c0010006478402286bb00b218dc05280610e1a43b4125802b02a90186000800323c2011435d80590c6e02948c2824b0056017e899823322a5016602c87050e2643ba02cd1830e1243a2022c00323c218dc04d80a50002008401580590d7613d4085832b0e121c4c0a182272259000e02280910156017c0048001014e1edc1dd83af2ac6000c05286bb01361b7c03040038c7218dc04d80a500024b5c23a94bd24321fc4001406180b204a40804059a48e01ac0138120808b00bc02280a50d760cf2022c0a70012026c0528001248e01ac3e5845b0022003c9288005246e016405e80ab008a0cdc1a44059814a026c22d80130c76014c2aa405781e24782017c009014a00ba027c04f058a063a027ce8905723a3a015c009014a00aa026c0b9015e152402a404b8c8218dc066920c80671164419845d06920e9c08f8387032d0026052810d009e002405c807900c600ca004c009010202bc03a804f021a026c052804b02a6487ca08837501a1012e040804f021a02940b2817722e20c5489440098096002201cc039229e445418a8eb68097026ca1a8001021a013402780a50096024c006c2f50e120032025c0cf083e190404d80b7014a0d6c238807f2afe1ddc019c0a5021a013c019400d825e05cc113814480130024025804f021a029406980f70f0650440e1800d0061012e004804f021a0294b3980f68013016401880570012013c08680a50002010401a8015009639fc9ba8709073d012e052804f021a0054903809b071a00c400085490b360d240258169001a0d24191826880b3026c0528082807300e411982d31d55015e04d80a500420222004c0a50002015402b86cd014a0154027810d001202240528055079607240e381cb009e043404d80010f061df41d385730096076447880ea80ab02f4044404fa83e029404d943b000201644668639083e18dc027810d00aa0184389810d014a026ca0f800100b239c482782c5206d01664668639083e18dc98e9225287648641d680b90192152405e81c7076a0f1c150965480ab02bc02a8d711ade3a3c86c82c500b2432202ac0af087e01545e18e8d17820ae47448059a4320eb403f80b926364bba02ac0af03d60b4c6b58d6d029a431c05c931b0785011604d80a5026500e67688235225d00d602c90bf21b2028c7474033875600cc0f58315204900ce82780a3204d00968278583206d00863668055004a020406b804500e20264010878302661b740304021a90a0094366800100ae01e4038804d017a011401080990aaa1b7c0638033074e15b403e8039041200d40b1407d874e031c000826500fa0234089870116be00d601a801e81330094366800100ae01c402a808101ae032cb0080f680e31b340008057004a011401086df021a02a408380712702026404f829e8133009402280a90d9a000402b80212702015404080d7022a4852010c079004204acabb80bc808b0154012808101ae0524054891b052e011419e8783258d011601281490152246c08680550102) (ReplayFast.packedGroup 5 0x404a004c0050006002404e401d800639b2006c003001a02140048220801b004c018801d00063e4c04280030002046c08e82150019007600e801f802600c200ec003034e410a00bc1e3000d004e1ce8012802b1dfc07e40138002011c0024011802a00b2007c6bd001d00367b781ab20250016001800d0022051c0578087014e0014334804908ba003c000816080230014009938b001e000c02d800500264e2c007800d00060004008931d002e44dc09d90c6802f003c001800500264e2c00880ff0862003498e80170a12455a00bc003000209cc868871322b10046000800f000600340028049022e03e2007c00d000a305c039815f0006003c34c80e12426478c1d080ff000a003c0068c17000601cc07091e3003a1bfc1318013184a4e24000946b1c022ea40078005001a305c00e91bd04c6000c03980e123c6004c61286ff000251ac70086710152093c49183eb0d32096c78d921302be0e84060809503a6052c0be80f300624e24003801702b20a2c0088aa0801f0014009801d184a4e24054824f00060004018800f003e0b3c09b8af6803f00140548031001a004c9c4815f000601bc04580bb0f060de400f805d03523e4c1388f90803f410c2839034801f001405480310006003460b807301c2004c00e8c2527120aac04587770f06003a00ec00d000a057c60b801d0bb64d0c001877d01150076006800501ca305a00ac5492c6d004e002800d0172004c072806a8027000c061400580060004002811a802328ec0598289150d0016006800300ce043c008800504424e5c0cf80e9011600043c1877d06b24d0c018821507f60a4c138803c802302bc039943a801b000c032800302b6000c17c400b8006022a004c003027100160018001010e02e41f64003800602bc004809b014a00040028107001a481c9e9802b005205041e983a5291e02a434186370e4e02e42a492ef0eae0464025845d007e002c00e83728017439c783912d1ebe42bc005917e801b001404d800d182e000448d80a5002213d4aaf81430572479a008c00d014a026c002804908ba015c001400d814a0cf40228005000602bc008800d0d3203c43be86bb23c61bfc2b996890792153413d4011849e0012006c003000a01140068783015200c40838001059e03c43bb877d0af23094007c379175224aa006c0790a921d5423340058012026c052800102260054002800f0126054c010800c801f000c004809b014a0004015814110b6190432e804c800b00540528001000a18dc33886770056004a002c0150002000c04d80a510661174008800f000a0d6cabb80cf2c7e1df4009c027009e13d2002c0090002))) (q (ReplayFast.packedGroup 4 0x1c9a005c00f0022001400180011cca025c00584af276602c2005c0010016004c00b8f8b2002006480180310352040a00cc0012002005c7c58ffd000a004473280a10016000c7ff800d0d5e1a2425c8c4b0cee039c433882100321b041a986f9000e1a940348fe68033000400c4017801e004c0ca833900023ff400a82ab000a400400e8ff906a20d547f3801700da1a5c0118228803b00040078013002239946128f67035e00c200cc019200d005600280ad0029006600480010a0e3ff200ac011001a000c000811b1cda005403d8e6b0a0e39d49c68220802b000c000811b28c20472007c005001a0054056800e802b000c045800d01b6190c1a980010eee02c2008c015003200440008003010a047408d80b5001a0014110808f00f634740fb818a8033021400680150002000c08e80050442023c02191fd0cee03b200ac0110026000c018808b0f06060a008c085001a003e00080030236047410a80050116003c08880c3074e347400c400f800603a404580010236047403b8215000a562427c8d1d002a0e9a006c0030002003c1934009800600347c9801f0012000c0138020801b002400f8003001a004401490128023001405080970026000c95b80b901de0644008400d801a0072014c0032086000c0d78f6e804f06a482140218006) (q (ReplayFast.packedGroup 2 0x46c7368e751ce226bc4f440078006038c002800f0032002400a82ab001a4cc48f091e3242640dc2eb86830d423fbc0038c3100da207c43280250631002600580130e2e0022009c00f0022000c00c80171cda237400940198006000400d803a802f1c5c0054013802a003c8fe8001059e00dc00680ff01b2) (ReplayFast.packedGroup 0 0x1c004800f002200140018001015a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35811 : (runProg 6 (evenMask 217) (s35811,get4 s35811 0) p35811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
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
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h16 h39 h56 h62 h64 h72 h79 h80 h84 h103 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s35811 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,(R (R (R Z7427 u16 16) u80 80) u108 108),(R u1 Z3 1)⟩,⟨(R Z904 u20 20),Z4965,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1580 93),Z6054,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2359 109),Z6622,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3707,(R Z7532 u108 108),(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),Z5433,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,Z6224,Z1821,Z1821⟩,⟨Z2574,Z6813,Z2574,Z2574⟩⟩,⟨⟨(R u72 Z382 72),Z4084,Z7708,(R u72 Z382 72)⟩,⟨(R u93 Z1287 93),Z5587,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1974,Z6354,Z1974,Z1974⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7009 u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z536,Z4422,(R Z7836 u64 64),Z536⟩,⟨Z1445,(R (R Z5781 u62 62) u126 126),Z1445,Z1445⟩,⟨Z2192,Z6488,Z2192,Z2192⟩,⟨(R u124 Z3093 124),(R Z7265 u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3506,(R (R Z7444 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z957 u20 20),(R (R Z5019 u62 62) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1653 u80 80),(R Z6098 u64 64),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6656,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u72 Z180 72),Z3741,(R Z7605 u108 108),(R u72 Z180 72)⟩,⟨Z1143,Z5458,Z1143,Z1143⟩,⟨Z1837,Z6262,Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z6840,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z429 u13 13),Z4138,(R Z7749 u108 108),(R Z429 u13 13)⟩,⟨Z1344,Z5616,Z1344,Z1344⟩,⟨(R u39 Z2032 39),Z6390,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7073 u16 16) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z568,Z4512,Z568,Z568⟩,⟨(R u29 Z1470 29),Z5915,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2235,Z6528,Z2235,Z2235⟩,⟨(R (R Z3232 u47 47) u64 64),Z7320,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨(R u84 Z1018 84),Z5108,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1723,Z6138,Z1723,Z1723⟩,⟨(R u113 Z2511 113),(R Z6698 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z3823,Z7647,Z247⟩,⟨Z1175,(R (R Z5501 u62 62) u126 126),Z1175,Z1175⟩,⟨(R Z1870 u108 108),(R (R Z6296 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2708 113),(R Z6863 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z483,Z4317,(R Z7775 u64 64),Z483⟩,⟨Z1369,Z5673,Z1369,Z1369⟩,⟨(R u45 Z2089 45),Z6426,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 Z2986 124),Z7133,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4583 u62 62) u126 126),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1493 93),Z5982,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2260,Z6562,Z2260,Z2260⟩,⟨(R u124 Z3309 124),(R Z7370 u108 108),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨(R u84 Z1034 84),Z5159,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1763,Z6188,Z1763,Z1763⟩,⟨(R u49 Z2527 49),Z6774,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3880,(R Z7671 u108 108),(R u72 Z289 72)⟩,⟨(R u84 Z1228 84),Z5537,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1946,(R (R (R Z6324 u16 16) u80 80) u108 108),Z1946,Z1946⟩,⟨(R Z2785 u126 126),(R Z6931 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z505,Z4368,Z7803,Z505⟩,⟨Z1409,(R (R Z5715 u62 62) u126 126),Z1409,Z1409⟩,⟨Z2151,Z6456,Z2151,Z2151⟩,⟨(R u124 Z3034 124),(R Z7162 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4688 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1529 93),Z6016,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2321 109),Z6594,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3372,(R (R Z7407 u16 16) u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3467,(R (R Z7431 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u84 Z920 84),Z4978,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1592 93),Z6068,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2409 109),(R Z6630 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z163 u8 8),Z3718,(R Z7549 u108 108),(R Z163 u8 8)⟩,⟨Z1107,(R (R Z5441 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1825,(R (R Z6236 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u49 Z2578 49),Z6820,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z389 72),(R (R Z4114 u62 62) u126 126),(R Z7734 u108 108),(R u72 Z389 72)⟩,⟨Z1304,Z5593,Z1304,Z1304⟩,⟨(R u39 Z1984 39),Z6360,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2844 56),(R Z7030 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z547,Z4432,Z547,Z547⟩,⟨(R u124 Z1449 124),(R (R Z5805 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2203,Z6498,Z2203,Z2203⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7294 u16 16) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R (R Z7448 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z962,Z5042,Z962,Z962⟩,⟨(R Z1657 u80 80),Z6108,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2490 49),Z6664,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z3761,(R Z7615 u108 108),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1147,Z5467,Z1147,Z1147⟩,⟨Z1848,Z6270,Z1848,Z1848⟩,⟨(R u113 Z2616 113),Z6844,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4162,(R (R Z7753 u64 64) u108 108),(R u65 Z446 65)⟩,⟨Z1350,Z5642,Z1350,Z1350⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6400 u64 64),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u113 Z2928 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z575,(R (R Z4545 u62 62) u126 126),Z575,Z575⟩,⟨(R u29 Z1476 29),Z5954,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2239 u108 108),Z6538,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3242,(R Z7336 u108 108),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,(R (R Z7464 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u84 Z1022 84),Z5120,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1736,Z6150,Z1736,Z1736⟩,⟨(R u113 Z2515 113),(R Z6706 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z267,Z3843,Z7654,Z267⟩,⟨Z1193,Z5515,Z1193,Z1193⟩,⟨(R u109 Z1905 109),(R (R Z6304 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),(R Z6867 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z491,Z4326,(R (R Z7781 u64 64) u108 108),Z491⟩,⟨Z1381,Z5687,Z1381,Z1381⟩,⟨(R u109 Z2110 109),Z6434,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2999,Z7139,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4595,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),Z5990,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2298 45),Z6570,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3319,(R Z7378 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3671,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z102 1)⟩,⟨(R u84 Z1038 84),(R (R Z5176 u62 62) u126 126),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1789,Z6196,Z1789,Z1789⟩,⟨(R u49 Z2531 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z293,Z3884,(R Z7677 u64 64),Z293⟩,⟨(R u84 (R u72 Z1233 72) 84),(R (R Z5549 u62 62) u126 126),(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨Z1956,(R (R Z6331 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R Z6940 u16 16) u80 80),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z509,Z4382,(R Z7811 u64 64),Z509⟩,⟨Z1413,Z5724,Z1413,Z1413⟩,⟨Z2159,Z6464,Z2159,Z2159⟩,⟨Z3042,(R (R Z7191 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R Z4704 u62 62) u126 126),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R Z1552 u126 126),Z6024,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2325 109),(R Z6600 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3410,(R (R Z7413 u16 16) u80 80),Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R (R Z7435 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u84 Z924 84),Z4997,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1617,Z6078,Z1617,Z1617⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6640 u108 108),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3724,(R Z7571 u108 108),(R (R Z167 u8 8) u20 20)⟩,⟨Z1117,Z5447,Z1117,Z1117⟩,⟨Z1829,Z6244,Z1829,Z1829⟩,⟨(R u49 Z2588 49),(R Z6828 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z398 72),Z4119,Z7738,(R u72 Z398 72)⟩,⟨Z1318,Z5601,Z1318,Z1318⟩,⟨(R u39 Z1996 39),Z6368,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2852 56),Z7057,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z559 u79 79),Z4468,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u84 Z1453 84),(R (R Z5841 u62 62) u126 126),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2211 u47 47),(R Z6508 u108 108),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3105,(R (R Z7298 u16 16) u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨(R u84 Z970 84),Z5088,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6118,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),Z6676,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z194,Z3765,Z7633,Z194⟩,⟨Z1158,Z5480,Z1158,Z1158⟩,⟨Z1856,Z6280,Z1856,Z1856⟩,⟨(R (R Z2652 u20 20) u60 60),Z6850,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z460,(R (R Z4182 u62 62) u126 126),Z7759,Z460⟩,⟨Z1356,Z5657,Z1356,Z1356⟩,⟨(R u56 Z2047 56),Z6410,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2946,Z7096,Z2946,Z2946⟩⟩,⟨⟨Z585,Z4550,Z585,Z585⟩,⟨(R u93 Z1485 93),Z5964,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2244,Z6546,Z2244,Z2244⟩,⟨Z3258,Z7345,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R (R (R Z7469 u16 16) u80 80) u108 108),(R u65 Z69 65)⟩,⟨(R u84 Z1026 84),(R (R Z5136 u62 62) u126 126),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1752,Z6164,Z1752,Z1752⟩,⟨(R u113 Z2519 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3854,(R Z7660 u108 108),(R u72 Z276 72)⟩,⟨Z1198,Z5523,Z1198,Z1198⟩,⟨Z1924,(R (R Z6311 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u56 Z2746 56),(R Z6873 u64 64),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z497,Z4334,Z7787,Z497⟩,⟨Z1394,Z5693,Z1394,Z1394⟩,⟨(R u109 Z2122 109),Z6442,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3021 u60 60),(R Z7145 u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z4615 u62 62) u126 126),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),Z5998,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),Z6578,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3328,(R Z7391 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z116 65)⟩,⟨Z1042,(R (R Z5192 u62 62) u126 126),Z1042,Z1042⟩,⟨(R Z1812 u103 103),Z6204,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2551 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z3970,Z7688,(R u39 (R u15 Z315 15) 39)⟩,⟨(R u72 Z1241 72),Z5558,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1963,(R (R Z6340 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u39 Z2801 39),(R Z6958 u64 64),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u15 Z513 15),Z4388,(R (R Z7822 u64 64) u108 108),(R u15 Z513 15)⟩,⟨Z1425,(R (R Z5741 u62 62) u126 126),Z1425,Z1425⟩,⟨Z2182,Z6472,Z2182,Z2182⟩,⟨(R u124 Z3079 124),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4910,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6030,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u45 Z2330 45),Z6608,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3434,(R (R Z7418 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R (R Z7440 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z929,Z5003,Z929,Z929⟩,⟨(R (R Z1630 u16 16) u64 64),Z6088,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6648 u108 108),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u84 Z175 84),Z3735,Z7588,(R u84 Z175 84)⟩,⟨Z1134,Z5453,Z1134,Z1134⟩,⟨Z1833,Z6254,Z1833,Z1833⟩,⟨(R u113 Z2602 113),Z6834,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4132,Z7742,(R (R u72 Z403 72) u80 80)⟩,⟨Z1325,Z5607,Z1325,Z1325⟩,⟨(R (R u39 Z2002 39) u47 47),Z6382,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7067 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z563 u79 79),Z4476,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5855 u62 62) u126 126),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2229,Z6518,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7302 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R (R Z7456 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z980,Z5093,Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6128,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),Z6690,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,Z7643,(R u65 Z232 65)⟩,⟨Z1170,Z5493,Z1170,Z1170⟩,⟨(R Z1865 u108 108),Z6288,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2668 124),(R Z6856 u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z475,Z4188,Z7770,Z475⟩,⟨Z1360,Z5666,Z1360,Z1360⟩,⟨(R u72 Z2074 72),Z6418,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7111 u108 108),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z594,Z4564,Z594,Z594⟩,⟨(R u93 Z1489 93),Z5974,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2251,Z6554,Z2251,Z2251⟩,⟨Z3263,(R Z7361 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z88⟩,⟨(R u84 Z1030 84),(R (R Z5146 u62 62) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1759,Z6180,Z1759,Z1759⟩,⟨(R u49 Z2523 49),Z6766,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3861,(R Z7667 u108 108),(R u72 Z285 72)⟩,⟨Z1203,Z5532,Z1203,Z1203⟩,⟨Z1940,(R (R Z6316 u16 16) u80 80),Z1940,Z1940⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6882 u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z501,Z4350,(R Z7798 u108 108),Z501⟩,⟨Z1403,Z5701,Z1403,Z1403⟩,⟨Z2138,Z6450,Z2138,Z2138⟩,⟨(R u124 Z3029 124),(R Z7154 u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z715,(R (R Z4667 u62 62) u126 126),Z715,Z715⟩,⟨(R u29 Z1506 29),Z6008,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),Z6586,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3351,(R (R Z7402 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3683,(R Z7515 u108 108),(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),Z5426,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1817 u103 103),Z6214,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2555 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z329 72),Z4070,(R Z7698 u108 108),(R u72 Z329 72)⟩,⟨(R u29 Z1266 29),Z5576,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1969,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1969,Z1969⟩,⟨(R (R Z2834 u103 103) u120 120),Z6988,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z522,(R (R Z4416 u62 62) u126 126),(R Z7828 u108 108),Z522⟩,⟨(R u84 Z1441 84),(R (R Z5759 u62 62) u126 126),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2186 u108 108),Z6479,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3085 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4954,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2336 45),Z6614,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3454,(R (R Z7423 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,(R (R Z7428 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R Z905 u20 20),Z4968,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1581 93),Z6058,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2360 109),Z6624,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z139,Z3708,(R Z7538 u64 64),Z139⟩,⟨(R u93 Z1088 93),Z5434,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1822,Z6228,Z1822,Z1822⟩,⟨Z2575,(R Z6817 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z383 72),Z4087,(R Z7713 u108 108),(R u72 Z383 72)⟩,⟨(R u93 Z1292 93),Z5588,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,Z6356,Z1975,Z1975⟩,⟨(R Z2839 u103 103),(R Z7017 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z541,Z4426,(R Z7839 u64 64),Z541⟩,⟨(R u124 Z1446 124),(R (R Z5788 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2197,(R Z6490 u64 64),Z2197,Z2197⟩,⟨(R u124 Z3096 124),(R Z7271 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,(R (R Z7445 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z958 u20 20),Z5023,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1654,(R Z6100 u64 64),Z1654,Z1654⟩,⟨(R Z2485 u80 80),Z6658,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u84 Z181 84),Z3756,Z7607,(R u84 Z181 84)⟩,⟨Z1144,Z5459,Z1144,Z1144⟩,⟨Z1838,Z6264,Z1838,Z1838⟩,⟨(R u113 Z2613 113),(R Z6841 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4147,(R Z7750 u108 108),(R u65 Z434 65)⟩,⟨Z1347,(R (R Z5623 u62 62) u126 126),Z1347,Z1347⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6392,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u49 Z2895 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z569,Z4515,Z569,Z569⟩,⟨(R u29 Z1472 29),Z5923,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2236 u108 108),(R Z6530 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7323,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R (R (R Z7461 u16 16) u80 80) u108 108),(R u65 Z62 65)⟩,⟨(R u84 Z1019 84),(R (R Z5113 u62 62) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1729,(R Z6142 u108 108),Z1729,Z1729⟩,⟨(R u113 Z2512 113),(R Z6700 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z256,Z3826,Z7648,Z256⟩,⟨Z1181,Z5502,Z1181,Z1181⟩,⟨Z1871,(R (R Z6298 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u113 Z2713 113),(R Z6864 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z486,Z4318,(R Z7776 u108 108),Z486⟩,⟨Z1370,Z5674,Z1370,Z1370⟩,⟨(R u45 Z2090 45),Z6428,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2987 124),(R Z7136 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4584 u62 62) u126 126),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1494 93),Z5984,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2263 u60 60),Z6564,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7375,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3647,(R (R Z7479 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u84 Z1035 84),(R (R Z5163 u62 62) u126 126),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1765,Z6190,Z1765,Z1765⟩,⟨(R u49 Z2528 49),(R Z6778 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z290,Z3881,(R (R Z7672 u64 64) u108 108),Z290⟩,⟨Z1229,(R (R Z5540 u62 62) u126 126),Z1229,Z1229⟩,⟨Z1948,(R (R Z6326 u16 16) u80 80),Z1948,Z1948⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z6932 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z506,Z4374,Z7804,Z506⟩,⟨Z1410,Z5719,Z1410,Z1410⟩,⟨Z2152,Z6458,Z2152,Z2152⟩,⟨(R u124 Z3035 124),(R (R Z7173 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z722,Z4691,Z722,Z722⟩,⟨(R u93 Z1531 93),Z6018,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2322 109),Z6595,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3373,(R (R Z7409 u16 16) u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,(R (R Z7432 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R u84 Z921 84),Z4986,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1594 93),Z6070,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2411 109),(R Z6632 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3719,(R Z7550 u108 108),(R (R Z164 u8 8) u20 20)⟩,⟨Z1108,Z5442,Z1108,Z1108⟩,⟨Z1826,Z6238,Z1826,Z1826⟩,⟨(R u49 Z2579 49),Z6821,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z391 72),(R (R Z4115 u62 62) u126 126),Z7735,(R u72 Z391 72)⟩,⟨Z1307,(R (R Z5596 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u39 Z1987 39),Z6362,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2846 56),(R Z7035 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z548,Z4442,Z548,Z548⟩,⟨(R u84 Z1450 84),(R (R Z5809 u62 62) u126 126),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2205,Z6500,Z2205,Z2205⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7295 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R (R Z7449 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u84 Z967 84),(R (R Z5045 u62 62) u126 126),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1658 u80 80),(R (R Z6110 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2492 49),Z6666,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u72 Z185 72),Z3762,(R Z7616 u108 108),(R u72 Z185 72)⟩,⟨Z1148,(R (R Z5471 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1850,Z6272,Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R Z6847 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4164,Z7754,(R u65 Z447 65)⟩,⟨Z1353,(R (R Z5645 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2041,Z6402,Z2041,Z2041⟩,⟨(R u113 Z2933 113),(R Z7088 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z579,(R (R Z4546 u62 62) u126 126),Z579,Z579⟩,⟨(R u29 Z1477 29),Z5958,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2240 u108 108),Z6540,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3245,Z7341,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R (R Z7466 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u84 Z1023 84),(R (R Z5125 u62 62) u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1737,Z6154,Z1737,Z1737⟩,⟨(R u113 Z2516 113),(R Z6708 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3847,Z7656,(R Z268 u8 8)⟩,⟨Z1195,(R (R Z5519 u62 62) u126 126),Z1195,Z1195⟩,⟨(R u109 Z1906 109),(R (R Z6306 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,(R (R Z6868 u64 64) u108 108),Z2731,Z2731⟩⟩,⟨⟨Z492,Z4330,Z7782,Z492⟩,⟨Z1383,Z5688,Z1383,Z1383⟩,⟨(R u109 Z2115 109),Z6436,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3011,Z7141,Z3011,Z3011⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4596,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),Z5992,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2299 45),Z6572,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3320,(R Z7379 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3672,(R (R Z7484 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u84 Z1039 84),(R (R Z5181 u62 62) u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1799,Z6198,Z1799,Z1799⟩,⟨(R u49 Z2532 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z298,Z3885,Z7678,Z298⟩,⟨(R u72 Z1235 72),Z5550,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1960,(R (R Z6332 u16 16) u80 80),Z1960,Z1960⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z6941 u16 16) u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z510,Z4383,(R Z7816 u64 64),Z510⟩,⟨Z1414,Z5732,Z1414,Z1414⟩,⟨Z2171,(R Z6466 u108 108),Z2171,Z2171⟩,⟨Z3043,(R (R Z7192 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R Z4730 u62 62) u126 126),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1553,(R Z6026 u64 64),Z1553,Z1553⟩,⟨(R u109 Z2326 109),(R Z6602 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3417,(R (R Z7415 u16 16) u80 80),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R (R Z7436 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u84 Z925 84),(R (R Z5000 u62 62) u126 126),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1627 u16 16),Z6082,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6642 u108 108),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨(R u72 Z172 72),Z3729,Z7572,(R u72 Z172 72)⟩,⟨Z1119,Z5448,Z1119,Z1119⟩,⟨Z1830,Z6246,Z1830,Z1830⟩,⟨(R u49 Z2589 49),Z6830,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4120,Z7739,(R (R u72 Z400 72) u80 80)⟩,⟨Z1321,Z5602,Z1321,Z1321⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z6374 u108 108),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u56 Z2853 56),Z7059,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z560 u79 79),Z4470,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5842,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R Z2212 u47 47),Z6512,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7299 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3543,(R (R Z7453 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u84 Z971 84),Z5089,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6120,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2499 49),Z6678,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3767,Z7634,(R u1 Z195 1)⟩,⟨Z1160,Z5488,Z1160,Z1160⟩,⟨Z1857,Z6282,Z1857,Z1857⟩,⟨(R u124 Z2662 124),Z6851,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z465,(R (R Z4183 u62 62) u126 126),(R Z7765 u64 64),Z465⟩,⟨Z1357,Z5658,Z1357,Z1357⟩,⟨Z2067,Z6412,Z2067,Z2067⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7100 u108 108),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R Z587 u16 16),Z4551,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1486 93),Z5968,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2246,Z6548,Z2246,Z2246⟩,⟨Z3259,(R Z7346 u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R (R (R Z7470 u16 16) u80 80) u108 108),(R u65 Z70 65)⟩,⟨(R u84 Z1027 84),Z5137,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1753,(R Z6166 u64 64),Z1753,Z1753⟩,⟨(R u113 Z2520 113),(R Z6757 u108 108),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3855,Z7661,(R u72 Z277 72)⟩,⟨Z1199,Z5526,Z1199,Z1199⟩,⟨Z1931,(R (R Z6312 u16 16) u80 80),Z1931,Z1931⟩,⟨(R u56 Z2750 56),Z6875,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z498,Z4336,(R Z7793 u64 64),Z498⟩,⟨Z1395,(R (R Z5696 u62 62) u126 126),Z1395,Z1395⟩,⟨(R u109 Z2128 109),Z6444,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3023 u60 60),Z7146,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z4616 u62 62) u126 126),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),Z6000,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),Z6580,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,(R Z7394 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3679,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),Z5420,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1813 u103 103),(R Z6206 u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2552 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u39 Z316 39),Z4050,(R Z7690 u108 108),(R u39 Z316 39)⟩,⟨(R u84 (R u72 Z1244 72) 84),(R (R Z5570 u62 62) u126 126),(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨Z1964,(R (R Z6342 u16 16) u80 80),Z1964,Z1964⟩,⟨(R u39 Z2807 39),(R Z6970 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4413 u62 62) u126 126),(R Z7823 u108 108),(R u15 Z517 15)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5742,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2183 u108 108),Z6474,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3080 124),(R (R Z7197 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4919 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1557 29),Z6034,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2331 45),Z6610,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3439,(R (R Z7419 u16 16) u80 80),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R (R Z7441 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z934,Z5005,Z934,Z934⟩,⟨(R (R Z1631 u16 16) u64 64),Z6090,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2469,(R (R Z6650 u64 64) u108 108),Z2469,Z2469⟩⟩,⟨⟨Z176,Z3737,(R Z7590 u108 108),Z176⟩,⟨Z1139,Z5454,Z1139,Z1139⟩,⟨Z1834,Z6256,Z1834,Z1834⟩,⟨(R u113 Z2603 113),Z6835,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4134,Z7743,(R (R u72 Z404 72) u80 80)⟩,⟨Z1327,Z5610,Z1327,Z1327⟩,⟨(R (R u39 Z2003 39) u47 47),Z6384,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7068 u16 16) u80 80),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4506 u62 62) u126 126),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u124 Z1458 124),(R (R Z5862 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2230,Z6520,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7303 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R (R Z7457 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z988,(R (R Z5100 u62 62) u126 126),Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6130,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z6692,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3797,Z7644,(R u65 Z233 65)⟩,⟨Z1171,Z5494,Z1171,Z1171⟩,⟨(R Z1866 u108 108),(R Z6290 u64 64),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6857,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z476,Z4313,Z7771,Z476⟩,⟨Z1362,Z5667,Z1362,Z1362⟩,⟨(R (R Z2077 u103 103) u120 120),Z6420,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z2975 124),Z7112,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4567,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1490 93),Z5976,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2253,Z6556,Z2253,Z2253⟩,⟨(R u124 Z3296 124),Z7362,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R (R Z7474 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u84 Z1031 84),Z5151,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1760,Z6182,Z1760,Z1760⟩,⟨(R u49 Z2524 49),Z6770,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3866,(R Z7668 u108 108),(R u72 Z286 72)⟩,⟨(R u56 Z1205 56),Z5533,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1942,(R (R Z6318 u16 16) u80 80),Z1942,Z1942⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6894 u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z502,(R (R Z4362 u62 62) u126 126),(R Z7800 u108 108),Z502⟩,⟨Z1406,(R (R Z5707 u62 62) u126 126),Z1406,Z1406⟩,⟨Z2140,Z6451,Z2140,Z2140⟩,⟨(R u124 Z3031 124),(R Z7156 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4668 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1508 29),Z6010,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),Z6588,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3352,(R (R Z7403 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,Z7522,(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),(R (R Z5429 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1818,Z6216,Z1818,Z1818⟩,⟨(R u113 Z2556 113),Z6801,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4074,Z7701,(R u72 Z332 72)⟩,⟨Z1278,(R (R Z5579 u62 62) u126 126),Z1278,Z1278⟩,⟨Z1971,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1971,Z1971⟩,⟨(R Z2835 u120 120),(R Z6994 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u15 Z524 15),Z4418,(R (R Z7829 u64 64) u108 108),(R u15 Z524 15)⟩,⟨Z1442,(R (R Z5772 u62 62) u126 126),Z1442,Z1442⟩,⟨Z2187,Z6480,Z2187,Z2187⟩,⟨(R u124 Z3087 124),Z7227,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4955,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6046,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u45 Z2338 45),Z6616,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3455,(R (R Z7424 u16 16) u80 80),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3464,(R (R Z7429 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z906 u20 20),Z4974,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1583 93),Z6062,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2362 109),(R Z6626 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z141,Z3710,(R Z7547 u108 108),Z141⟩,⟨Z1095,Z5436,Z1095,Z1095⟩,⟨Z1823,(R Z6230 u64 64),Z1823,Z1823⟩,⟨(R u49 Z2576 49),Z6818,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z385 72),Z4088,(R Z7714 u108 108),(R u72 Z385 72)⟩,⟨(R u93 Z1293 93),Z5589,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1976,Z6358,Z1976,Z1976⟩,⟨(R u56 Z2841 56),(R (R Z7021 u64 64) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z542,Z4430,(R Z7845 u64 64),Z542⟩,⟨(R u84 Z1447 84),Z5796,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2198,Z6494,Z2198,Z2198⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7277 u64 64) u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3527,(R (R (R Z7446 u16 16) u80 80) u108 108),(R u65 Z30 65)⟩,⟨(R Z959 u20 20),(R (R Z5027 u62 62) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1655 u80 80),Z6102,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6660,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z182,Z3758,(R Z7611 u64 64),Z182⟩,⟨Z1145,(R (R Z5462 u62 62) u126 126),Z1145,Z1145⟩,⟨Z1845,(R Z6266 u108 108),Z1845,Z1845⟩,⟨(R u113 Z2614 113),Z6842,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4151,(R Z7751 u108 108),(R u65 Z440 65)⟩,⟨Z1348,(R (R Z5636 u62 62) u126 126),Z1348,Z1348⟩,⟨(R u39 Z2035 39),Z6396,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2921 113),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z573,Z4516,Z573,Z573⟩,⟨(R u29 Z1473 29),Z5935,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2237 u108 108),Z6534,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7332,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R (R Z7462 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u84 Z1020 84),Z5114,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1733,(R Z6144 u108 108),Z1733,Z1733⟩,⟨(R u113 Z2513 113),Z6702,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z264,Z3829,(R Z7651 u64 64),Z264⟩,⟨Z1184,(R (R Z5508 u62 62) u126 126),Z1184,Z1184⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6300 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2714 113),(R Z6865 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z488,Z4321,(R Z7777 u108 108),Z488⟩,⟨Z1376,(R (R Z5678 u62 62) u126 126),Z1376,Z1376⟩,⟨(R u45 Z2095 45),Z6430,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z2988 124),Z7137,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4587,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),Z5986,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2266 u60 60),(R Z6566 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3317,(R Z7376 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,(R (R Z7480 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u84 Z1036 84),Z5164,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u39 Z1770 39),Z6192,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2529 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z291,Z3882,Z7673,Z291⟩,⟨(R u72 Z1230 72),Z5541,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z1951,(R (R Z6328 u16 16) u80 80),Z1951,Z1951⟩,⟨Z2787,(R (R Z6934 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z507,Z4378,Z7808,Z507⟩,⟨Z1411,Z5720,Z1411,Z1411⟩,⟨Z2156,Z6460,Z2156,Z2156⟩,⟨Z3037,Z7176,Z3037,Z3037⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R Z4702 u62 62) u126 126),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1532 93),Z6020,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2323 109),Z6596,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3375,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R (R (R Z7433 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨(R u84 Z922 84),(R (R Z4989 u62 62) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1604 u79 79),(R Z6074 u108 108),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2420 109),(R Z6636 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3721,(R (R Z7551 u64 64) u108 108),(R Z165 u20 20)⟩,⟨Z1111,Z5443,Z1111,Z1111⟩,⟨Z1827,Z6240,Z1827,Z1827⟩,⟨(R u49 Z2586 49),(R Z6822 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4116 u62 62) u126 126),Z7736,(R u72 Z392 72)⟩,⟨Z1309,Z5597,Z1309,Z1309⟩,⟨(R u39 Z1990 39),Z6364,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u56 Z2847 56),(R (R Z7053 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z554,(R (R Z4462 u62 62) u126 126),Z554,Z554⟩,⟨Z1451,(R (R Z5816 u62 62) u126 126),Z1451,Z1451⟩,⟨Z2209,Z6504,Z2209,Z2209⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7296 u16 16) u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3538,(R (R Z7450 u16 16) u80 80),Z35⟩,⟨(R u84 Z968 84),(R (R Z5049 u62 62) u126 126),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1659,Z6114,Z1659,Z1659⟩,⟨(R u49 Z2494 49),Z6668,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3763,(R (R Z7617 u64 64) u108 108),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1154,Z5474,Z1154,Z1154⟩,⟨Z1851,Z6276,Z1851,Z1851⟩,⟨Z2626,Z6848,Z2626,Z2626⟩⟩,⟨⟨Z455,Z4167,Z7755,Z455⟩,⟨Z1354,(R (R Z5652 u62 62) u126 126),Z1354,Z1354⟩,⟨(R u56 Z2042 56),Z6404,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2934 113),Z7089,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z580,(R (R Z4547 u62 62) u126 126),Z580,Z580⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5960,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2241,(R Z6542 u108 108),Z2241,Z2241⟩,⟨Z3246,(R Z7342 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨(R u84 Z1024 84),Z5126,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1749,Z6156,Z1749,Z1749⟩,⟨(R u113 Z2517 113),(R Z6730 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3850,Z7658,(R Z270 u8 8)⟩,⟨Z1196,Z5521,Z1196,Z1196⟩,⟨(R u109 Z1917 109),(R (R Z6308 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2734,Z6869,Z2734,Z2734⟩⟩,⟨⟨Z495,Z4331,Z7783,Z495⟩,⟨Z1386,(R (R Z5691 u62 62) u126 126),Z1386,Z1386⟩,⟨(R u109 Z2116 109),Z6438,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3018,Z7143,Z3018,Z3018⟩⟩,⟨⟨Z671,Z4599,Z671,Z671⟩,⟨(R u93 Z1499 93),Z5994,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2306 45),(R Z6574 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3323,(R (R Z7382 u64 64) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3674,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z104 1)⟩,⟨(R u84 Z1040 84),Z5182,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1800,Z6200,Z1800,Z1800⟩,⟨(R u113 Z2549 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z3886,(R Z7681 u64 64),Z300⟩,⟨(R u84 Z1238 84),Z5552,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1961,(R (R Z6334 u16 16) u80 80),Z1961,Z1961⟩,⟨(R u56 Z2796 56),(R (R Z6944 u16 16) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z511,Z4384,(R Z7818 u108 108),Z511⟩,⟨Z1416,(R (R Z5736 u62 62) u126 126),Z1416,Z1416⟩,⟨Z2172,(R Z6468 u108 108),Z2172,Z2172⟩,⟨Z3044,(R (R Z7193 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z830,(R (R Z4731 u62 62) u126 126),Z830,Z830⟩,⟨(R u29 Z1554 29),(R Z6027 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2328 109),(R Z6604 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3422,(R (R (R Z7416 u16 16) u80 80) u108 108),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R (R (R Z7437 u16 16) u80 80) u108 108),(R u65 Z22 65)⟩,⟨Z926,Z5001,Z926,Z926⟩,⟨(R Z1628 u64 64),Z6084,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6644 u108 108),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3730,Z7576,(R u84 (R u72 Z173 72) 84)⟩,⟨Z1128,Z5449,Z1128,Z1128⟩,⟨Z1831,Z6248,Z1831,Z1831⟩,⟨(R u49 Z2590 49),Z6831,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4130,(R Z7740 u64 64),(R (R u72 Z401 72) u80 80)⟩,⟨Z1322,Z5603,Z1322,Z1322⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6376 u108 108),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u56 Z2856 56),(R Z7061 u108 108),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z561 u79 79),Z4474,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u124 Z1455 124),(R (R Z5845 u62 62) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2214 u47 47),Z6515,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3559,(R (R (R Z7454 u16 16) u80 80) u108 108),(R u1 Z39 1)⟩,⟨(R u84 Z972 84),Z5090,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6122,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z6680,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R Z7636 u108 108),(R u65 Z221 65)⟩,⟨Z1165,Z5489,Z1165,Z1165⟩,⟨Z1860,Z6284,Z1860,Z1860⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6852,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z471,(R (R Z4184 u62 62) u126 126),(R Z7767 u64 64),Z471⟩,⟨Z1358,(R (R Z5661 u62 62) u126 126),Z1358,Z1358⟩,⟨(R u72 Z2069 72),Z6414,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R Z2969 u60 60) u62 62),Z7105,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z588 u16 16),Z4555,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2247,Z6550,Z2247,Z2247⟩,⟨Z3260,Z7348,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R (R (R Z7471 u16 16) u80 80) u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z1028 84),Z5141,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1755,(R Z6168 u64 64),Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R Z6763 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z281,Z3856,Z7662,Z281⟩,⟨Z1200,(R (R Z5530 u62 62) u126 126),Z1200,Z1200⟩,⟨Z1936,(R (R Z6314 u16 16) u80 80),Z1936,Z1936⟩,⟨Z2770,(R Z6877 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z499,Z4344,(R Z7795 u64 64),Z499⟩,⟨Z1396,Z5697,Z1396,Z1396⟩,⟨Z2133,(R Z6446 u64 64),Z2133,Z2133⟩,⟨(R u124 Z3026 124),(R Z7152 u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4619,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1503 29),(R Z6002 u108 108),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2315 109),Z6582,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3335,(R (R Z7399 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R Z7494 u108 108),(R u65 Z118 65)⟩,⟨(R u29 Z1051 29),Z5421,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1814 u103 103),(R Z6208 u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2553 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4062,Z7692,(R u39 (R u15 Z318 15) 39)⟩,⟨Z1254,Z5571,Z1254,Z1254⟩,⟨Z1966,(R (R Z6343 u16 16) u80 80),Z1966,Z1966⟩,⟨Z2828,Z6976,Z2828,Z2828⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4414 u62 62) u126 126),(R Z7824 u108 108),(R u15 Z518 15)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5745 u62 62) u126 126),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2184 u108 108),Z6476,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3082 124),(R (R Z7198 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4920,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1564 29),Z6036,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2333 45),Z6611,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3451,(R (R Z7421 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,(R (R Z7442 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z936,Z5007,Z936,Z936⟩,⟨(R (R Z1632 u16 16) u64 64),Z6092,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2475,(R (R Z6652 u64 64) u108 108),Z2475,Z2475⟩⟩,⟨⟨(R u72 Z178 72),Z3738,(R Z7596 u64 64),(R u72 Z178 72)⟩,⟨Z1140,Z5455,Z1140,Z1140⟩,⟨Z1835,Z6258,Z1835,Z1835⟩,⟨(R u113 Z2604 113),(R Z6838 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4135,(R Z7747 u64 64),(R (R u72 Z405 72) u80 80)⟩,⟨Z1335,Z5611,Z1335,Z1335⟩,⟨Z2030,Z6386,Z2030,Z2030⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7070 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z565,(R (R Z4507 u62 62) u126 126),Z565,Z565⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5868 u62 62) u126 126),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2232,Z6524,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7305 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,(R (R Z7458 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u84 Z1016 84),Z5101,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6132,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),Z6694,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3799,(R Z7645 u108 108),(R u65 Z239 65)⟩,⟨Z1172,(R (R Z5497 u62 62) u126 126),Z1172,Z1172⟩,⟨(R Z1868 u108 108),(R Z6292 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6858,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z477,Z4314,Z7772,Z477⟩,⟨Z1365,(R (R Z5670 u62 62) u126 126),Z1365,Z1365⟩,⟨Z2083,(R Z6422 u108 108),Z2083,Z2083⟩,⟨(R u124 Z2976 124),Z7126,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4568,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1491 93),Z5978,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2255,Z6558,Z2255,Z2255⟩,⟨(R u124 Z3297 124),(R Z7363 u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R (R Z7475 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u84 Z1032 84),(R (R Z5155 u62 62) u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1761,Z6184,Z1761,Z1761⟩,⟨(R u49 Z2525 49),Z6771,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3868,(R Z7669 u108 108),(R u72 Z287 72)⟩,⟨(R u56 Z1210 56),Z5535,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1943,(R (R (R Z6322 u16 16) u80 80) u108 108),Z1943,Z1943⟩,⟨(R Z2783 u120 120),(R Z6900 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z503,(R (R Z4363 u62 62) u126 126),(R Z7801 u108 108),Z503⟩,⟨Z1407,Z5708,Z1407,Z1407⟩,⟨Z2144,Z6452,Z2144,Z2144⟩,⟨(R u124 Z3032 124),(R (R Z7157 u64 64) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4686 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1527 93),Z6012,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2319 109),Z6590,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3357,(R (R (R Z7404 u16 16) u80 80) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,(R Z7524 u108 108),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),Z5430,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1819,Z6218,Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R Z6805 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4078,(R Z7705 u108 108),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1281 93),Z5580,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,Z6350,Z1972,Z1972⟩,⟨(R (R Z2836 u103 103) u120 120),Z6996,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z525 15),Z4420,(R (R Z7831 u64 64) u108 108),(R u15 Z525 15)⟩,⟨(R u124 Z1443 124),(R (R Z5777 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2188 u108 108),Z6484,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3089 124),(R Z7231 u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4961,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),Z6050,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2356 109),Z6618,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3458,(R (R Z7425 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R (R Z7430 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R Z907 u20 20),(R (R Z4977 u62 62) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1590 93),Z6066,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2364 109),(R Z6628 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3716,(R Z7548 u108 108),(R (R Z162 u8 8) u20 20)⟩,⟨Z1105,Z5437,Z1105,Z1105⟩,⟨Z1824,(R Z6232 u64 64),Z1824,Z1824⟩,⟨(R u49 Z2577 49),Z6819,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z386 72),Z4094,Z7733,(R u72 Z386 72)⟩,⟨(R u93 Z1299 93),Z5592,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1983 39),Z6359,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2843 56),Z7023,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z546,Z4431,Z546,Z546⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z5800 u62 62) u126 126),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2199,Z6496,Z2199,Z2199⟩,⟨(R u124 Z3100 124),(R Z7291 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,(R (R Z7447 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z960 u20 20),(R (R Z5040 u62 62) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1656 u80 80),Z6106,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6662,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z183 84),Z3759,(R Z7613 u108 108),(R u84 Z183 84)⟩,⟨Z1146,Z5464,Z1146,Z1146⟩,⟨Z1847,(R Z6268 u108 108),Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z6843,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4155,(R Z7752 u108 108),(R u65 Z441 65)⟩,⟨Z1349,(R (R Z5641 u62 62) u126 126),Z1349,Z1349⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6398 u64 64),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2927 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z574,Z4527,Z574,Z574⟩,⟨(R u29 Z1474 29),Z5939,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2238 u108 108),Z6536,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3237 u47 47),Z7334,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3594,(R (R Z7463 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u84 Z1021 84),Z5118,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1735,Z6146,Z1735,Z1735⟩,⟨(R u113 Z2514 113),Z6704,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z265,Z3830,(R Z7653 u108 108),Z265⟩,⟨Z1192,Z5514,Z1192,Z1192⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6302 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2719 113),(R Z6866 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z489,Z4322,(R Z7778 u108 108),Z489⟩,⟨Z1380,Z5679,Z1380,Z1380⟩,⟨(R u45 Z2096 45),Z6432,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2997 u126 126),(R Z7138 u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4588,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),Z5988,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2267 u60 60),(R Z6568 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3318,(R Z7377 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3651,(R (R Z7481 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u84 Z1037 84),Z5172,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u39 Z1771 39),Z6194,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u49 Z2530 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z292,Z3883,Z7674,Z292⟩,⟨(R u84 Z1232 84),Z5545,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1954,(R (R Z6330 u16 16) u80 80),Z1954,Z1954⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z508,Z4381,Z7809,Z508⟩,⟨Z1412,(R (R Z5723 u62 62) u126 126),Z1412,Z1412⟩,⟨Z2158,Z6462,Z2158,Z2158⟩,⟨Z3038,(R (R Z7190 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R Z4703 u62 62) u126 126),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1534 93),Z6022,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2324 109),(R Z6598 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3378,(R (R Z7411 u16 16) u80 80),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R (R Z7434 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u84 Z923 84),Z4996,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1606,(R Z6076 u108 108),Z1606,Z1606⟩,⟨Z2435,(R Z6638 u108 108),Z2435,Z2435⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3722,Z7567,(R (R Z166 u8 8) u20 20)⟩,⟨Z1114,Z5445,Z1114,Z1114⟩,⟨Z1828,Z6242,Z1828,Z1828⟩,⟨(R u49 Z2587 49),Z6823,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z395 72),Z4118,Z7737,(R u72 Z395 72)⟩,⟨Z1316,Z5598,Z1316,Z1316⟩,⟨(R u39 Z1993 39),Z6366,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u56 Z2850 56),Z7055,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z558,(R (R Z4463 u62 62) u126 126),Z558,Z558⟩,⟨(R u124 Z1452 124),Z5838,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2210 u47 47),(R Z6506 u108 108),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7297 u16 16) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,(R (R Z7451 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u84 Z969 84),(R (R Z5056 u62 62) u126 126),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6116,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),Z6674,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3764,Z7619,(R u84 Z187 84)⟩,⟨Z1155,(R (R Z5479 u62 62) u126 126),Z1155,Z1155⟩,⟨Z1854,Z6278,Z1854,Z1854⟩,⟨Z2628,(R Z6849 u108 108),Z2628,Z2628⟩⟩,⟨⟨Z459,Z4171,(R Z7758 u64 64),Z459⟩,⟨Z1355,Z5654,Z1355,Z1355⟩,⟨(R u56 Z2044 56),Z6408,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2942,Z7091,Z2942,Z2942⟩⟩,⟨⟨Z581,(R (R Z4548 u62 62) u126 126),Z581,Z581⟩,⟨(R u93 Z1484 93),Z5962,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2243,(R Z6544 u108 108),Z2243,Z2243⟩,⟨Z3257,Z7344,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R (R (R Z7468 u16 16) u80 80) u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z1025 84),Z5127,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1751,Z6162,Z1751,Z1751⟩,⟨(R u113 Z2518 113),(R Z6747 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3852,(R Z7659 u64 64),(R u72 Z275 72)⟩,⟨Z1197,Z5522,Z1197,Z1197⟩,⟨(R Z1920 u103 103),(R (R Z6310 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2737 56),Z6870,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z496,Z4332,(R Z7786 u64 64),Z496⟩,⟨Z1389,Z5692,Z1389,Z1389⟩,⟨(R u109 Z2121 109),Z6440,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3020 u60 60),(R Z7144 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z4614 u62 62) u126 126),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1500,Z5996,Z1500,Z1500⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R Z6576 u108 108),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3325,(R Z7387 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,(R (R Z7486 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u84 Z1041 84),(R (R Z5185 u62 62) u126 126),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1801,Z6202,Z1801,Z1801⟩,⟨(R u113 Z2550 113),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z3967 u62 62) u126 126),(R Z7684 u64 64),(R u15 Z314 15)⟩,⟨(R u84 (R u72 Z1239 72) 84),(R (R Z5557 u62 62) u126 126),(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨Z1962,(R (R Z6336 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z512,Z4386,(R Z7819 u108 108),Z512⟩,⟨Z1419,Z5737,Z1419,Z1419⟩,⟨Z2180,Z6470,Z2180,Z2180⟩,⟨Z3051,(R (R Z7194 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4732 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),(R Z6028 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2329,Z6606,Z2329,Z2329⟩,⟨Z3427,(R (R Z7417 u16 16) u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R (R Z7439 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z927,Z5002,Z927,Z927⟩,⟨(R (R Z1629 u16 16) u64 64),Z6086,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6646 u108 108),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u72 Z174 72),Z3733,(R Z7581 u108 108),(R u72 Z174 72)⟩,⟨Z1133,(R (R Z5452 u62 62) u126 126),Z1133,Z1133⟩,⟨Z1832,Z6252,Z1832,Z1832⟩,⟨(R u49 Z2591 49),(R Z6832 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z402 72),Z4131,(R Z7741 u108 108),(R u72 Z402 72)⟩,⟨Z1323,(R (R Z5606 u62 62) u126 126),Z1323,Z1323⟩,⟨(R (R u39 Z2001 39) u47 47),Z6378,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u56 Z2859 56),Z7066,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z562,Z4475,Z562,Z562⟩,⟨(R u84 Z1456 84),(R (R Z5852 u62 62) u126 126),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2215 u47 47),Z6516,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7301 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R (R Z7455 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z979,Z5091,Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6126,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6688 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,Z7641,(R u65 Z227 65)⟩,⟨Z1167,(R (R Z5492 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1863,Z6286,Z1863,Z1863⟩,⟨(R u84 Z2664 84),(R Z6855 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z472,Z4187,(R Z7769 u108 108),Z472⟩,⟨Z1359,Z5662,Z1359,Z1359⟩,⟨(R u72 Z2071 72),Z6416,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2970 u60 60),Z7108,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z593,Z4556,Z593,Z593⟩,⟨(R u93 Z1488 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2249,Z6552,Z2249,Z2249⟩,⟨Z3261,(R Z7352 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z87,Z3620,(R (R (R Z7472 u16 16) u80 80) u108 108),Z87⟩,⟨(R u84 Z1029 84),Z5142,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1756,Z6178,Z1756,Z1756⟩,⟨Z2522,(R (R Z6764 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z284 72),Z3857,Z7663,(R u72 Z284 72)⟩,⟨Z1201,Z5531,Z1201,Z1201⟩,⟨Z1937,(R (R Z6315 u16 16) u80 80),Z1937,Z1937⟩,⟨Z2779,(R Z6880 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z500,Z4346,(R Z7797 u108 108),Z500⟩,⟨Z1400,(R (R Z5700 u62 62) u126 126),Z1400,Z1400⟩,⟨Z2136,(R Z6448 u64 64),Z2136,Z2136⟩,⟨(R u124 Z3028 124),(R Z7153 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z696 u13 13),(R (R Z4666 u62 62) u126 126),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1505 29),(R Z6004 u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),Z6584,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3339,(R (R Z7400 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3682,(R Z7505 u108 108),(R u65 Z125 65)⟩,⟨Z1065,Z5424,Z1065,Z1065⟩,⟨Z1815,Z6212,Z1815,Z1815⟩,⟨(R u113 Z2554 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4064,(R Z7696 u64 64),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u29 Z1255 29),(R (R Z5575 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,(R (R Z6344 u16 16) u80 80),Z1967,Z1967⟩,⟨Z2831,(R Z6981 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4415 u62 62) u126 126),(R (R Z7826 u64 64) u108 108),(R u15 Z519 15)⟩,⟨Z1440,(R (R Z5752 u62 62) u126 126),Z1440,Z1440⟩,⟨(R Z2185 u108 108),Z6478,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3083 124),(R (R Z7200 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4952,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6038,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u45 Z2334 45),Z6612,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3452,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨Z954,(R (R Z5010 u62 62) u126 126),Z954,Z954⟩,⟨Z1650,Z6094,Z1650,Z1650⟩,⟨(R (R Z2483 u80 80) u108 108),Z6654,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3739,(R Z7604 u64 64),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1142,Z5457,Z1142,Z1142⟩,⟨Z1836,Z6260,Z1836,Z1836⟩,⟨(R u113 Z2605 113),Z6839,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4136,(R Z7748 u108 108),(R u1 Z408 1)⟩,⟨Z1341,(R (R Z5615 u62 62) u126 126),Z1341,Z1341⟩,⟨(R u39 Z2031 39),Z6388,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7072 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z567,Z4510,Z567,Z567⟩,⟨(R u29 Z1468 29),Z5899,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2234,Z6526,Z2234,Z2234⟩,⟨Z3211,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,(R (R Z7459 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u84 Z1017 84),Z5106,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1712,Z6134,Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z6696,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z244,Z3800,Z7646,Z244⟩,⟨Z1173,Z5498,Z1173,Z1173⟩,⟨(R Z1869 u108 108),(R (R Z6294 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2682 49),(R Z6862 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z478,Z4316,Z7774,Z478⟩,⟨Z1368,Z5671,Z1368,Z1368⟩,⟨(R u45 Z2084 45),(R Z6424 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2982,(R Z7130 u108 108),Z2982,Z2982⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4582 u62 62) u126 126),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1492 93),Z5980,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2257,Z6560,Z2257,Z2257⟩,⟨Z3300,(R Z7369 u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R (R Z7477 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u84 Z1033 84),Z5156,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1762,Z6186,Z1762,Z1762⟩,⟨(R u49 Z2526 49),(R Z6772 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3875,(R Z7670 u108 108),(R u72 Z288 72)⟩,⟨(R u56 Z1216 56),Z5536,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1945,(R (R (R Z6323 u16 16) u80 80) u108 108),Z1945,Z1945⟩,⟨(R (R Z2784 u120 120) u126 126),Z6921,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z504,(R (R Z4364 u62 62) u126 126),(R (R Z7802 u64 64) u108 108),Z504⟩,⟨Z1408,Z5710,Z1408,Z1408⟩,⟨Z2150,Z6454,Z2150,Z2150⟩,⟨(R u124 Z3033 124),Z7159,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4687 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1528 93),Z6014,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2320 109),Z6592,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3359,(R (R Z7406 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3688,(R Z7530 u64 64),(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),Z5431,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1820,Z6220,Z1820,Z1820⟩,⟨(R u113 Z2558 113),Z6809,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z380 72),Z4083,Z7707,(R u72 Z380 72)⟩,⟨(R u93 Z1286 93),(R (R Z5586 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1973,Z6352,Z1973,Z1973⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7008 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z531 15),Z4421,Z7833,(R u15 Z531 15)⟩,⟨(R u84 Z1444 84),Z5778,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2189,Z6486,Z2189,Z2189⟩,⟨(R u124 Z3091 124),(R Z7264 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z883,(R (R Z4964 u62 62) u126 126),Z883,Z883⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6052,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2357 109),Z6620,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3460,(R (R Z7426 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35811 ok35811)
