import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s37457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 1130534361642156102) (lf 57349)) (node (lf 33538393350157) (lf 105564055699520) (lf 936857579513495600) (lf 33538393350157)) (node (lf 5302214667) (lf 810742496564248620) (lf 5302214667) (lf 5302214667)) (node (lf 15638241449) (lf 1144031961552699470) (lf 15638241449) (lf 15638241449))) (node (node (lf 11342520453) (lf 3539297) (lf 118759604944904) (lf 11342520453)) (node (lf 134702591025301) (lf 136350381572180) (lf 9076897092324469669996) (lf 134702591025301)) (node (lf 15101206729) (lf 7527136368864564609070) (lf 15101206729) (lf 15101206729)) (node (lf 16577880275) (lf 1107970729612066824) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 918823944785068062) (lf 118756785569806) (lf 14161191059)) (node (lf 1548349) (lf 810734799580200990) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 963869282075836468) (lf 1810643) (lf 1810643)) (node (lf 136905775554793) (lf 936833944576983060) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8191210140077751713934) (lf 1144008874291871788) (lf 118758261964836) (lf 8191210140077751713934)) (node (lf 125907840344261) (lf 819750800967778350) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 963875879145553984) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 138004279394342) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3440961) (lf 138004548747372) (lf 1335443)) (node (lf 26941189316623) (lf 1144019866924638272) (lf 1044943977549987910) (lf 26941189316623)) (node (lf 100344827885064449117683724) (lf 8265006130714777223212) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478765) (lf 1144052852273938516) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5167489029) (lf 3342701) (lf 1062968268442927112) (lf 5167489029)) (node (lf 11437512780695877238806) (lf 1117015863829921888) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51132995510293) (lf 9298077843139431333934) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641205941) (lf 891797947766325260) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 98966046916740) (lf 1144001175226966046) (lf 738671705299648532) (lf 98966046916740)) (node (lf 1135012671898681516) (lf 7527136360068471586846) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510321741) (lf 864791189650931766) (lf 6510321741) (lf 6510321741)) (node (lf 16712016057) (lf 137998776008726) (lf 16712016057) (lf 16712016057))) (node (node (lf 10773348927598900822020) (lf 107214061338670) (lf 118759605174308) (lf 10773348927598900822020)) (node (lf 98531217821735768159698950) (lf 900819992307105846) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852597349) (lf 9371954901322555981888) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 138002668585008) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 1108015261108060268) (lf 13221568645)) (node (lf 130853629149326) (lf 112161125417036) (lf 8707755023276515573828) (lf 130853629149326)) (node (lf 8707800064226900869260) (lf 1116987273641574444) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324271) (lf 698134917183275016) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 43433863536647) (lf 3539321) (lf 118756651433996) (lf 43433863536647)) (node (lf 106115288703145) (lf 1144052852273938499) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311441748167) (lf 9298167915131978907694) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975260727) (lf 698140415144149006) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782145159) (lf 123156577935456) (lf 972885281584218132) (lf 118209782145159)) (node (lf 17114325175) (lf 9298077834343338311710) (lf 17114325175) (lf 17114325175)) (node (lf 6510338079) (lf 1008906378532208694) (lf 6510338079) (lf 6510338079)) (node (lf 14020088513050138345532) (lf 90168208261156) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 56628540203047) (lf 107214463991860) (lf 9002947946860493013028) (lf 56628540203047)) (node (lf 57729796874309) (lf 1144024267790205000) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 9371954905720602493000) (lf 15369543845) (lf 15369543845)) (node (lf 3522841) (lf 138002669437008) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617434119) (lf 3424597) (lf 675614713446580232) (lf 2617434119)) (node (lf 16308936883) (lf 117660831105102) (lf 1062968272603676742) (lf 16308936883)) (node (lf 100949364644900102929465358) (lf 810743595673223214) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960209) (lf 882790748243132424) (lf 16040960209) (lf 16040960209))) (node (node (lf 14026924173) (lf 3539327) (lf 6051207674188580175886) (lf 14026924173)) (node (lf 1564861) (lf 8264916051025648255006) (lf 1564861) (lf 1564861)) (node (lf 9076798001593970114710) (lf 9298023803242437673012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323383) (lf 1044920335231418382) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6241296397) (lf 900814494413422636) (lf 972867689532129302) (lf 6241296397)) (node (lf 1597507) (lf 9371909846634584522782) (lf 1597507) (lf 1597507)) (node (lf 193520556818512) (lf 9372080996614564446262) (lf 193520556818512) (lf 193520556818512)) (node (lf 2089209) (lf 1130534359360454692) (lf 2089209) (lf 2089209))) (node (node (lf 1400875) (lf 100066497511478) (lf 118760543928358) (lf 1400875)) (node (lf 114912455598217) (lf 1144052855092527228) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 9298122895628379537484) (lf 16577847527) (lf 16577847527)) (node (lf 3326245) (lf 1130531062973005892) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 138003206504528) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 963875884313002048) (lf 1044949469739221040) (lf 90673421238059478307651596)) (node (lf 15772246155) (lf 9371756731943835041836) (lf 15772246155) (lf 15772246155)) (node (lf 136904835670185) (lf 1135043453861691470) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1006739467) (lf 3260771) (lf 972885280778911752) (lf 1006739467)) (node (lf 9002857885867424759972) (lf 138551552344148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 8265006131814288850990) (lf 1728595) (lf 1728595)) (node (lf 68727597867109) (lf 1130484879725854732) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1220629) (lf 86867056025630) (lf 118759604994062) (lf 1220629)) (node (lf 8389140541) (lf 9150395795362336374814) (lf 8389140541) (lf 8389140541)) (node (lf 1827027) (lf 1144013269855010868) (lf 1827027) (lf 1827027)) (node (lf 16712130777) (lf 1044920335634071572) (lf 16712130777) (lf 16712130777))) (node (node (lf 15033958558) (lf 819750793317302307) (lf 101166076002340) (lf 15033958558)) (node (lf 918844288368394372) (lf 95668786544686) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925351) (lf 1144019866924728384) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 138004682096678) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3178821) (lf 138005219836022) (lf 872488965)) (node (lf 61026049810471) (lf 918844288233209928) (lf 127557845844072) (lf 61026049810471)) (node (lf 130305886871749) (lf 7527172396562072010796) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429720636300764741676) (lf 9298276023513268551766) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13758472331) (lf 3285391) (lf 828743704692031500) (lf 13758472331)) (node (lf 135802102669463) (lf 1135030259721961539) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544308438262509879316) (lf 1008901980485697582) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135043461982863540) (lf 118757658820620) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 2080563207) (lf 95668787241006) (lf 7674584206371291693076) (lf 2080563207)) (node (lf 4362592287) (lf 9150449838557864919070) (lf 4362592287) (lf 4362592287)) (node (lf 8389369941) (lf 9298023804341949300790) (lf 8389369941) (lf 8389369941)) (node (lf 2056315) (lf 1130512368188047382) (lf 2056315) (lf 2056315))) (node (node (lf 125905692598437) (lf 1116988376039227438) (lf 972885282657959972) (lf 125905692598437)) (node (lf 1035945575462789314) (lf 105564391194688) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693637) (lf 918844280381472840) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 138004279394352) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 1108016360619688046) (lf 11074183301)) (node (lf 35737416622125) (lf 1008918477656555596) (lf 8707800059272789360708) (lf 35737416622125)) (node (lf 44535523139655) (lf 1144008871808499756) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826438094895) (lf 698139315229851656) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9961593105863866925062) (lf 3391869) (lf 7674728317161321299980) (lf 9961593105863866925062)) (node (lf 864792845495992488) (lf 900812295054622750) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804250415255) (lf 9372080992216517935150) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975031351) (lf 137998239055886) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870385950048390) (lf 138551552704636) (lf 972891878654083092) (lf 963870385950048390)) (node (lf 9371810785588483047582) (lf 1008893184392675358) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8523604047) (lf 1008906378532257846) (lf 8523604047) (lf 8523604047)) (node (lf 9335178535360133824700) (lf 882795697320525860) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10847144912192639614982) (lf 1008905283517022260) (lf 1071975469576732708) (lf 10847144912192639614982)) (node (lf 114912455614661) (lf 1117004869049188428) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986815079) (lf 963882476215320652) (lf 7986815079) (lf 7986815079)) (node (lf 3473693) (lf 138004548485228) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 7674584199774221926408) (lf 10134560903)) (node (lf 1482805) (lf 136352529055822) (lf 9076843028238220197958) (lf 1482805)) (node (lf 53331750412365) (lf 9150395804158429397038) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941737) (lf 936833943771676680) (lf 1941737) (lf 1941737))) (node (node (lf 1155209) (lf 13086916643) (lf 738668406764765198) (lf 1155209)) (node (lf 2056381) (lf 6641611579735509680158) (lf 2056381) (lf 2056381)) (node (lf 123159866687688) (lf 918833285265195060) (lf 123159866687688) (lf 123159866687688)) (node (lf 9372063017957968363702) (lf 1130534357884059662) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 156136825651212) (lf 918841537910636588) (lf 1071939182068547606) (lf 156136825651212)) (node (lf 680003) (lf 9298275992726942973982) (lf 680003) (lf 680003)) (node (lf 1843421) (lf 7896107289032050409536) (lf 1843421) (lf 1843421)) (node (lf 2089153) (lf 10402267174) (lf 2089153) (lf 2089153))) (node (node (lf 11611234443) (lf 1008906383028650038) (lf 130856380121126) (lf 11611234443)) (node (lf 128107668971721) (lf 7527055302971760164908) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 9371954907919625748556) (lf 1908841) (lf 1908841)) (node (lf 3260711) (lf 1130534361507938372) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 1130533262801600592) (lf 1597573)) (node (lf 846771849111306380) (lf 1008913531800387648) (lf 1108015258624950320) (lf 846771849111306380)) (node (lf 42336231399437) (lf 819749695819005996) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261412394) (lf 1117010363385823316) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13624254603) (lf 3211625) (lf 8560181037701221892104) (lf 13624254603)) (node (lf 9002857885867424645268) (lf 139651063988308) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102158438002440724053245970) (lf 7527172397661583638574) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329169461) (lf 85221546704908) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 172037) (lf 1008893184392585246) (lf 972885281181564942) (lf 172037)) (node (lf 499757) (lf 7527091324072197799966) (lf 499757) (lf 499757)) (node (lf 1728715) (lf 9150593965840568942644) (lf 1728715) (lf 1728715)) (node (lf 136905775325369) (lf 1071941933398343700) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 352291) (lf 878307492130979886) (lf 118758262046756) (lf 352291)) (node (lf 1630279) (lf 1135002774884286510) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1135012667535818816) (lf 1990891) (lf 1990891)) (node (lf 3416479) (lf 138005219033126) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1130534363923857512) (lf 1409392645)) (node (lf 91276186993368266130636814) (lf 109964249694280) (lf 135254427238518) (lf 91276186993368266130636814)) (node (lf 130306155323589) (lf 918828887621337132) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676909) (lf 9372063005305799114848) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835717) (lf 3195253) (lf 738667307253137420) (lf 112711552835717)) (node (lf 1107986675685277846) (lf 1144037463741677664) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 47834326425623) (lf 1008901980485746734) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 1062934733606715404) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 109962438402120) (lf 118757188304916) (lf 47832447049751)) (node (lf 8523341879) (lf 8265042151815214858270) (lf 8523341879) (lf 8523341879)) (node (lf 1024093) (lf 918834384776822838) (lf 1024093) (lf 1024093)) (node (lf 1007723) (lf 1130531059885998102) (lf 1007723) (lf 1007723))) (node (node (lf 99517413499013) (lf 819754099167117364) (lf 8560181053094384680996) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 1144019869743693888) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 1008916274136907848) (lf 16443580645) (lf 16443580645)) (node (lf 3162383) (lf 138004682096688) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3342673) (lf 972854494452875272) (lf 1105927)) (node (lf 167130062790700) (lf 1135019267223158860) (lf 1044953873959944260) (lf 167130062790700)) (node (lf 52232238784527) (lf 9150593961442522431532) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040943791) (lf 738675560167014408) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671480967) (lf 3506557) (lf 972891878117212172) (lf 10671480967)) (node (lf 1116998273120764072) (lf 6420241643651337650206) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 135804653068487) (lf 9297978767246163886132) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672215) (lf 882790748645785614) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 153933104447496) (lf 783720904101576748) (lf 1098997066267262996) (lf 153933104447496)) (node (lf 175926223028284) (lf 963857187447930910) (lf 175926223028284) (lf 175926223028284)) (node (lf 17114587351) (lf 8265105215404137693238) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544365527102) (lf 1130512369127571492) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 128104447385737) (lf 1135006070465912884) (lf 12348424230) (lf 128104447385737)) (node (lf 119311039013063) (lf 123156577386580) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449927751) (lf 1144026463994495052) (lf 7449927751) (lf 7449927751)) (node (lf 3408159) (lf 138005219573878) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3473755) (lf 118756382916616) (lf 13355901063)) (node (lf 11363716799950764785684) (lf 139651063988302) (lf 1071975472529522768) (lf 11363716799950764785684)) (node (lf 1513262256791076940) (lf 7527091332868290822190) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 130857723298000) (lf 1044920334828765192) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 114358739894408) (lf 878296495940796446) (lf 7305649321597894688782) (lf 114358739894408)) (node (lf 2056383) (lf 7895990176750040891422) (lf 2056383) (lf 2056383)) (node (lf 136354476007624) (lf 9150503893848021368884) (lf 136354476007624) (lf 136354476007624)) (node (lf 9372058511608756486326) (lf 137998641709076) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1288081174635470870) (lf 107213927120940) (lf 118759605059606) (lf 1288081174635470870)) (node (lf 1728707) (lf 900814494748966956) (lf 1728707) (lf 1728707)) (node (lf 1843409) (lf 918839882334961728) (lf 1843409) (lf 1843409)) (node (lf 2072801) (lf 138001863180326) (lf 2072801) (lf 2072801))) (node (node (lf 15771984011) (lf 1135014320695902262) (lf 129754720993328) (lf 15771984011)) (node (lf 7969930299079227113608) (lf 8264925065921484406828) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282196222757368004680) (lf 117653516222542) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3309867) (lf 1130517868967493702) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 1130538760359821392) (lf 1597575)) (node (lf 8707709974640019669132) (lf 1135012670153392192) (lf 1044942878038360132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 7527136367765052981292) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 1135030259721961556) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 3457387) (lf 8560226073697495678984) (lf 1155085)) (node (lf 65424633258007) (lf 1135024764781297750) (lf 65424633258007) (lf 65424633258007)) (node (lf 1089988771729391762) (lf 918829987132964910) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676543674628493180980) (lf 101165472776204) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5704687637) (lf 1134996726899245086) (lf 972891878251429902) (lf 5704687637)) (node (lf 12953559213) (lf 8264961087021922041886) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 9372080995515052818484) (lf 1663131) (lf 1663131)) (node (lf 136905641238745) (lf 1130493676490096662) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1466531) (lf 918841538044854318) (lf 1098968476816900132) (lf 1466531)) (node (lf 56630151012359) (lf 98967321477172) (lf 56630151012359) (lf 56630151012359)) (node (lf 1990819) (lf 9298122889031309770816) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 138001863180336) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 1071986464089030764) (lf 4630814725)) (node (lf 131403384971407) (lf 1135017070347386952) (lf 1108015263054217324) (lf 131403384971407)) (node (lf 121509793800333) (lf 9371864818334892130348) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 90170356359204) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43432789794827) (lf 3342711) (lf 7674584201973245181964) (lf 43432789794827)) (node (lf 101717107974313) (lf 1144050655733727352) (lf 101717107974313) (lf 101717107974313)) (node (lf 12617996332616565440534) (lf 9150548926545760272430) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 69827109511223) (lf 1098963530625744908) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118209782145171) (lf 11275624526) (lf 118759605043220) (lf 118209782145171)) (node (lf 12953575607) (lf 918821191039942686) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 9150503894947532996662) (lf 1826911) (lf 1826911)) (node (lf 2056427) (lf 1130538756467507222) (lf 2056427) (lf 2056427))) (node (node (lf 8412490009117514285188) (lf 918841538447507508) (lf 972891879727824932) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 963880282695057480) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 9298122893429356281928) (lf 15906676933) (lf 15906676933)) (node (lf 3375385) (lf 138005219033136) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3293523) (lf 7231790284410349322248) (lf 4764803079)) (node (lf 7717969971) (lf 10939433038) (lf 972891882009526342) (lf 7717969971)) (node (lf 52232104501263) (lf 9372062976718496792620) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203773452463) (lf 85221278351368) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96217938911367) (lf 3408255) (lf 6051198666989325418510) (lf 96217938911367)) (node (lf 516147) (lf 7527046288075924013086) (lf 516147) (lf 516147)) (node (lf 8191327264458147414166) (lf 864790090139303988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310421719) (lf 936833944174329870) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1302683) (lf 819749701120606252) (lf 738672805482364950) (lf 1302683)) (node (lf 1581247) (lf 1144001175227105310) (lf 1581247) (lf 1581247)) (node (lf 1585320401457348688) (lf 9150593966940080570422) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17114833145) (lf 1130531060825522212) (lf 17114833145) (lf 17114833145))) (node (node (lf 127554691563656) (lf 900819991971561526) (lf 134152767569958) (lf 127554691563656)) (node (lf 119310502125705) (lf 1117015864165466208) (lf 119310502125705) (lf 119310502125705)) (node (lf 6912794663) (lf 1135019264605585484) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 1130517868833275972) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4899020805) (lf 3408225) (lf 118756382998536) (lf 4899020805)) (node (lf 103916265447589) (lf 123156241842260) (lf 1071986468182671468) (lf 103916265447589)) (node (lf 14027432137) (lf 8264961095818015064110) (lf 14027432137) (lf 14027432137)) (node (lf 7986896979) (lf 1071941932593037320) (lf 7986896979) (lf 7986896979))) (node (node (lf 5570207763) (lf 864780749256523806) (lf 8707601871202370748430) (lf 5570207763)) (node (lf 1400987) (lf 9371729702649489375262) (lf 1400987) (lf 1400987)) (node (lf 778323) (lf 963869282075787316) (lf 778323) (lf 778323)) (node (lf 1693419988264583272) (lf 882790749048438804) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12819095703) (lf 1008900885470511148) (lf 101166075920420) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 1008900885806055468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843843) (lf 9150503900445091135552) (lf 843843) (lf 843843)) (node (lf 1843393) (lf 138002668584998) (lf 1843393) (lf 1843393))) (node (node (lf 24741897609229) (lf 918841539252813888) (lf 891820483057057840) (lf 24741897609229)) (node (lf 8560262142083443753096) (lf 6715425585324827770924) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257865) (lf 139646433132622) (lf 15638257865) (lf 15638257865)) (node (lf 3457327) (lf 1130531063107223622) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 286725) (lf 3277107) (lf 1130537660177088582) (lf 286725)) (node (lf 59926672416781) (lf 105558753960000) (lf 118760543928368) (lf 59926672416781)) (node (lf 99740291179273090748661770) (lf 8264952087519248678956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016073) (lf 1117015860944044110) (lf 16712016073) (lf 16712016073))) (node (node (lf 13490004101) (lf 3162467) (lf 1044936277747367944) (lf 13490004101)) (node (lf 103915996881045) (lf 136347495596099) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206729) (lf 864786791201767470) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056519836713138) (lf 1130538755527983112) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 918841536971112478) (lf 101164599607310) (lf 12013723795)) (node (lf 4362575925) (lf 810734799982854174) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 1008905279020630068) (lf 1810635) (lf 1810635)) (node (lf 136905775554777) (lf 1130517865612050452) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1581215) (lf 1144021519279570988) (lf 1044925280483065892) (lf 1581215)) (node (lf 112713432342661) (lf 864786797241565230) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 1008911876090347584) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 129752774836262) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3506497) (lf 130856380489838) (lf 1597587)) (node (lf 61026184060967) (lf 1144021520621748288) (lf 118761215950928) (lf 61026184060967)) (node (lf 100344827939109294114947084) (lf 9150449846254446313516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429645) (lf 9150593984532266614870) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5167751181) (lf 3162479) (lf 1071975467697684488) (lf 5167751181)) (node (lf 11437512784544503480342) (lf 1117015860944044099) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 64327135043605) (lf 9371864819434403758126) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 1130512367516958732) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12080816260) (lf 94569275613228) (lf 738671705970737172) (lf 12080816260)) (node (lf 1564735) (lf 864777995511398430) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 7896071254737473241142) (lf 8389402717) (lf 8389402717)) (node (lf 16711884985) (lf 138001058545686) (lf 16711884985) (lf 16711884985))) (node (node (lf 88255274414894044026257412) (lf 963865988708352046) (lf 1044936279626416164) (lf 88255274414894044026257412)) (node (lf 127008023060679) (lf 918834390816620598) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 9298276011418640646208) (lf 7047258181) (lf 7047258181)) (node (lf 3260681) (lf 14496784432) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 1108015258960576620) (lf 10000375941)) (node (lf 1071961176664260750) (lf 112163272900684) (lf 8781541999571487998020) (lf 1071961176664260750)) (node (lf 8707854109071898132620) (lf 1135001672419491884) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438291535) (lf 1130480481410842632) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 43433863667727) (lf 3187075) (lf 118759604977676) (lf 43433863667727)) (node (lf 136902151184565) (lf 1144052856904466556) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610110881991) (lf 9371954891426951331886) (lf 122610110881991) (lf 122610110881991)) (node (lf 65428660084791) (lf 738675560569667598) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 819742003734659206) (lf 123158389915744) (lf 8560172037099036901396) (lf 819742003734659206)) (node (lf 12819226783) (lf 9371864810638310735902) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 1116992771199713334) (lf 6376054863) (lf 6376054863)) (node (lf 16980549869) (lf 137999715532836) (lf 16980549869) (lf 16980549869))) (node (node (lf 10846928735012479320070) (lf 963869282075574307) (lf 9076734923155465437220) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 112161461010508) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 9298276015816687157320) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375389) (lf 16846094520) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764917767) (lf 3539285) (lf 7305586267904576503816) (lf 4764917767)) (node (lf 12282388627) (lf 123151745400899) (lf 1071975471858434118) (lf 12282388627)) (node (lf 100949364644899552838074382) (lf 810743596075876398) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958121) (lf 1130511267736879112) (lf 1958121) (lf 1958121))) (node (node (lf 1171593) (lf 13087604771) (lf 675618011981463566) (lf 1171593)) (node (lf 1548467) (lf 9150359766565317345310) (lf 1548467) (lf 1548467)) (node (lf 123709622509769) (lf 9371810779537410097204) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310192311) (lf 1130531059349127182) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 156134677839884) (lf 900827139401121836) (lf 8560027923010472411158) (lf 156134677839884)) (node (lf 565315) (lf 9150593953745941037086) (lf 565315) (lf 565315)) (node (lf 193520556802128) (lf 7527172407557188288576) (lf 193520556802128) (lf 193520556802128)) (node (lf 17114800353) (lf 1130537657895387172) (lf 17114800353) (lf 17114800353))) (node (node (lf 3154485291) (lf 100066497560630) (lf 1044943972181000230) (lf 3154485291)) (node (lf 128107668906181) (lf 6641611587432091074604) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 9371909871923351961676) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 1062957274601717828) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1044949473161969744) (lf 1138821)) (node (lf 95119232770189) (lf 963877535526600768) (lf 127557845188656) (lf 95119232770189)) (node (lf 1053954476615417994) (lf 7084369473998944649260) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9150634525732254580904) (lf 1144050653250650190) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5033271307) (lf 3309923) (lf 8560172030501967134728) (lf 5033271307)) (node (lf 9002857885867424759956) (lf 139646433132579) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 9150449847353957941294) (lf 5839167571) (lf 5839167571)) (node (lf 68727597867093) (lf 698140415009931276) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 172051) (lf 89620801552414) (lf 1098979473678565390) (lf 172051)) (node (lf 4094074925) (lf 9297969747952281223198) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 9150548929844295155764) (lf 1827019) (lf 1827019)) (node (lf 16712130745) (lf 1130531059751780372) (lf 16712130745) (lf 16712130745))) (node (node (lf 1335331) (lf 819750800632234030) (lf 882795691481890852) (lf 1335331)) (node (lf 8412634141899923931268) (lf 963865989043896366) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 963875879145603136) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 134150821412902) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1062977065811017832) (lf 1409359877)) (node (lf 61026049810447) (lf 109962102161480) (lf 129756869099628) (lf 61026049810447)) (node (lf 112713566560397) (lf 900814488709169196) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726093) (lf 9372062999808240975958) (lf 15906726093) (lf 15906726093))) (node (node (lf 11610988677) (lf 3342703) (lf 972858892767887372) (lf 11610988677)) (node (lf 855785096552530070) (lf 1135030264486920288) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 12544308438262509764628) (lf 1116988373153202222) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1117027414004498612) (lf 138003205947404) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3691241495) (lf 98967322124340) (lf 972867689397911572) (lf 3691241495)) (node (lf 8523358271) (lf 9298023791147809767454) (lf 8523358271) (lf 8523358271)) (node (lf 761941) (lf 9371810780636921724982) (lf 761941) (lf 761941)) (node (lf 1024123) (lf 936833944711200790) (lf 1024123) (lf 1024123))) (node (node (lf 99517145063557) (lf 1135002774548742190) (lf 8560172045895129923620) (lf 99517145063557)) (node (lf 963880284776317062) (lf 105564391243840) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693605) (lf 918844280784126024) (lf 7315693605) (lf 7315693605)) (node (lf 3195149) (lf 129752774836272) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 1130538762373087342) (lf 13221666949)) (node (lf 167129056133164) (lf 1008918479804039244) (lf 8781587035567761784900) (lf 167129056133164)) (node (lf 44535523139599) (lf 9150548925446248644652) (lf 44535523139599) (lf 44535523139599)) (node (lf 13503584176538450182190) (lf 1130484879457419272) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 9961593105864873598982) (lf 3416479) (lf 972885281047347212) (lf 9961593105864873598982)) (node (lf 1116998273120780468) (lf 92369580621854) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 135804116164807) (lf 7084369478396991160372) (lf 135804116164807) (lf 135804116164807)) (node (lf 113038991888536552793096246) (lf 85221681004558) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 963870386419851398) (lf 139649252352126) (lf 8781587009179482718228) (lf 963870386419851398)) (node (lf 1581121) (lf 1116979577060179998) (lf 1581121) (lf 1581121)) (node (lf 6375989279) (lf 1116992771199762486) (lf 6375989279) (lf 6375989279)) (node (lf 14093884496544902529118) (lf 1130511269615927332) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88859811120685952352403462) (lf 1008913530995081268) (lf 1108004266595762212) (lf 88859811120685952352403462)) (node (lf 119310502125765) (lf 1135019267558703180) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274567) (lf 1008918473160114252) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 130854233006190) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 972867688592605192) (lf 13355786375)) (node (lf 64324987412501) (lf 138549404860494) (lf 9076861042636729712710) (lf 64324987412501)) (node (lf 53331750412361) (lf 9297969756748374245422) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906709713) (lf 1130517864806744072) (lf 15906709713) (lf 15906709713))) (node (node (lf 14026907785) (lf 136350381572163) (lf 738668407435853838) (lf 14026907785)) (node (lf 1564851) (lf 6715398556030482104350) (lf 1564851) (lf 1564851)) (node (lf 136354476007638) (lf 918833285667848244) (lf 136354476007638) (lf 136354476007638)) (node (lf 9372063017957968232630) (lf 1130538755930636302) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1279072875734794252) (lf 94568939372588) (lf 101165136478230) (lf 1279072875734794252)) (node (lf 1614019) (lf 9372062969021915398174) (lf 1614019) (lf 1614019)) (node (lf 15101272273) (lf 8265042170506912530496) (lf 15101272273) (lf 15101272273)) (node (lf 2072825) (lf 16844718118) (lf 2072825) (lf 2072825))) (node (node (lf 15772000427) (lf 1116992774085738550) (lf 1108015258624950310) (lf 15772000427)) (node (lf 119311039013001) (lf 783720898397323308) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282196222757368004680) (lf 9298276018015710412876) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3309863) (lf 1130537660042870852) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 1071971070926241872) (lf 1138823)) (node (lf 1062952877763674276) (lf 1116998271643877440) (lf 891820490707484740) (lf 1062952877763674276)) (node (lf 59928551710733) (lf 8264961094718503436332) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 1135024762163740756) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3228009) (lf 8707754990291166740488) (lf 11476787339)) (node (lf 1499191) (lf 1008923977362178134) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 900815588220796974) (lf 16309215443) (lf 16309215443)) (node (lf 112434676557187077582389332) (lf 137998104838156) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 434197) (lf 1008913529518686238) (lf 8560172033800502018062) (lf 434197)) (node (lf 8389107757) (lf 819741998834958366) (lf 8389107757) (lf 8389107757)) (node (lf 2056403) (lf 9298167918430513791028) (lf 2056403) (lf 2056403)) (node (lf 16712114409) (lf 1130534358286712852) (lf 16712114409) (lf 16712114409))) (node (node (lf 417827) (lf 900815593925050414) (lf 1044925280483147812) (lf 417827)) (node (lf 47834058006599) (lf 1144009974139043886) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925315) (lf 1144019866924777536) (lf 1925315) (lf 1925315)) (node (lf 3449251) (lf 12349300784) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 1099005862830047336) (lf 2483134469)) (node (lf 91277957943850287122169894) (lf 1008916280780783688) (lf 1099005864776204392) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 8265060173910305767468) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484301) (lf 9372081019704308629600) (lf 16980484301) (lf 16980484301))) (node (node (lf 918828891447050372) (lf 3277173) (lf 738667307924226060) (lf 918828891447050372)) (node (lf 1107989974287310998) (lf 1135043456478969976) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426781003799) (lf 1116988373153251374) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511283) (lf 1130533258238197772) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 84023517546408279781031942) (lf 109964250382408) (lf 882806691967041556) (lf 84023517546408279781031942)) (node (lf 4228243487) (lf 9150485867354883948574) (lf 4228243487) (lf 4228243487)) (node (lf 15101305037) (lf 918834385179476022) (lf 15101305037) (lf 15101305037)) (node (lf 2072827) (lf 1062934734277804054) (lf 2072827) (lf 2072827))) (node (node (lf 125906229502117) (lf 864790088797028387) (lf 8781541981979301953572) (lf 125906229502117)) (node (lf 1646665) (lf 918844286421270600) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 1117002666804412488) (lf 15638241477) (lf 15638241477)) (node (lf 3211535) (lf 134150821412912) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1006706695) (lf 3162451) (lf 7674485120582419595272) (lf 1006706695)) (node (lf 1466419) (lf 1135019269370642508) (lf 1062968272469459012) (lf 1466419)) (node (lf 61028331806735) (lf 9298167914032467279916) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114718439) (lf 1130493675550572552) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745222791) (lf 3539325) (lf 1044953870201847820) (lf 11745222791)) (node (lf 516157) (lf 6641602572536254922782) (lf 516157) (lf 516157)) (node (lf 122609976533143) (lf 9371765743541136310324) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775440087) (lf 1130511268139532302) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 18790662164) (lf 878297596391964716) (lf 9003056024455457079316) (lf 18790662164)) (node (lf 1441187619047702576) (lf 1008893184392724510) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14967038111) (lf 9150548930943806783542) (lf 14967038111) (lf 14967038111)) (node (lf 115457101795695841518534718) (lf 118758262923300) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 128105521160329) (lf 1144013272338382900) (lf 114354578391078) (lf 128105521160329)) (node (lf 128107132035271) (lf 136350717116500) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 963882476215369804) (lf 7449927719) (lf 7449927719)) (node (lf 3440927) (lf 891820488761327684) (lf 3440927) (lf 3440927)))) (node (node (node (lf 891795199122014343) (lf 3490139) (lf 882780298319101960) (lf 891795199122014343)) (node (lf 11363716799950764670996) (lf 117653516222499) (lf 9076861048134287851600) (lf 11363716799950764670996)) (node (lf 1513262256791076936) (lf 819750794927980590) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7986913395) (lf 1130531058946473992) (lf 7986913395) (lf 7986913395))) (node (node (lf 1204243) (lf 783715955963707422) (lf 7674584203072756809742) (lf 1204243)) (node (lf 1466539) (lf 8264925058224903012382) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 9298077846437966217268) (lf 778333) (lf 778333)) (node (lf 2039929) (lf 85222083657748) (lf 2039929) (lf 2039929))) (node (node (lf 1288081174635470862) (lf 963864884028997667) (lf 972891878788300822) (lf 1288081174635470862)) (node (lf 1613893) (lf 918828893258481708) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 918839882737614912) (lf 843877) (lf 843877)) (node (lf 2072769) (lf 108862053597222) (lf 2072769) (lf 2072769))) (node (node (lf 8633859947400709554314) (lf 1144014371850010678) (lf 130854232637488) (lf 8633859947400709554314)) (node (lf 8560226109437932765320) (lf 9150368781461153497132) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621361843598311496) (lf 123151745450062) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3375405) (lf 118760544624710) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 127557845606504) (lf 1204363)) (node (lf 1062952877763625100) (lf 1135012667535679552) (lf 1098986073566904388) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 864785691690139692) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 1144037459110920276) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3020005387) (lf 3195245) (lf 8707800026287440527368) (lf 3020005387)) (node (lf 65424633159703) (lf 1135024762163740739) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158341) (lf 7896125293534955274286) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641320629) (lf 138001058463756) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 98966046916740) (lf 1134993975838007326) (lf 1044953870336065550) (lf 98966046916740)) (node (lf 12685058221) (lf 9150404802561591132190) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956932425629850) (lf 7379562420672666271798) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905641238713) (lf 85222217793558) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1351717) (lf 95668451000366) (lf 1107975676205858852) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1008905283852566580) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8929278100447367282850) (lf 9371909865326282195008) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3383707) (lf 108862053597232) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 1130534364192292972) (lf 9463472261)) (node (lf 131404458745999) (lf 1144024267454660680) (lf 7674737355146901635140) (lf 131404458745999)) (node (lf 130305886822541) (lf 94563637772332) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 10402881584) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 43433863536651) (lf 3375481) (lf 972867688861040652) (lf 43433863536651)) (node (lf 136901614297269) (lf 1144050653250650179) (lf 136901614297269) (lf 136901614297269)) (node (lf 12618104422856248672278) (lf 9298122879135705120814) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528440279127) (lf 1130537656284774412) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 100615985488007) (lf 13087604814) (lf 1044936278552674324) (lf 100615985488007)) (node (lf 12953575599) (lf 7896125284738862252062) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 9298077847537477845046) (lf 6510338135) (lf 6510338135)) (node (lf 2072701) (lf 90170355662884) (lf 2072701) (lf 2072701))) (node (node (lf 8412526037914533249156) (lf 107214463942708) (lf 8560226089090658467876) (lf 8412526037914533249156)) (node (lf 57729796874311) (lf 1008916278968844360) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 9371909869724328706120) (lf 15906676901) (lf 15906676901)) (node (lf 3408153) (lf 107764488822852) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543626759) (lf 3342675) (lf 7305577260705321746440) (lf 1543626759)) (node (lf 92487031301390908245950482) (lf 5637783619) (lf 8560226107782356140102) (lf 92487031301390908245950482)) (node (lf 61028197523471) (lf 9372080991117006307372) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144045712696983726) (lf 137997836484616) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 783713206178758790) (lf 3441023) (lf 828743704826249230) (lf 783713206178758790)) (node (lf 1007679) (lf 774706002561171486) (lf 1007679) (lf 1007679)) (node (lf 9076798002144061571222) (lf 7896071253637961613364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310421687) (lf 1130517865209397262) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269907) (lf 864785690750451747) (lf 828752501456273430) (lf 1269907)) (node (lf 12953559225) (lf 8265105202209998159902) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457348688) (lf 9298167919530025418806) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2089213) (lf 1062939682415673380) (lf 2089213) (lf 2089213))) (node (node (lf 1044936279962452104) (lf 900827140072210486) (lf 891820483057057830) (lf 1044936279962452104)) (node (lf 128106595147913) (lf 1135030262674980960) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 1144026463994544204) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 118760410406980) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188989884648439812) (lf 3440993) (lf 1044909887320358920) (lf 1188989884648439812)) (node (lf 134702859493557) (lf 123151745450051) (lf 1108015265201700972) (lf 134702859493557)) (node (lf 15101206733) (lf 9150404811357684154414) (lf 15101206733) (lf 15101206733)) (node (lf 7986896947) (lf 1130534357481406472) (lf 7986896947) (lf 7986896947))) (node (node (lf 3422740499) (lf 878307491057238046) (lf 8781388847497343172622) (lf 3422740499)) (node (lf 2056363) (lf 6715425577628246376478) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 1008905279020580916) (lf 680011) (lf 680011)) (node (lf 206716307161192) (lf 1130511268542185492) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14966579351) (lf 1008913530458210348) (lf 882795691481808932) (lf 14966579351)) (node (lf 97926681079912863791333380) (lf 1116987276863143980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942147) (lf 9298077853035035983936) (lf 942147) (lf 942147)) (node (lf 1144052860462039232) (lf 14496784422) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 59926403964941) (lf 105564055650368) (lf 936856480001851440) (lf 59926403964941)) (node (lf 1663051) (lf 7084360466799689891884) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 1008923970718318670) (lf 15638257833) (lf 15638257833)) (node (lf 3506479) (lf 1062958374113345606) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 90119) (lf 3309875) (lf 1130538759688732742) (lf 90119)) (node (lf 33538124849165) (lf 107215269298240) (lf 1044943972181000240) (lf 33538124849165)) (node (lf 15772262603) (lf 9150395803058917769260) (lf 15772262603) (lf 15772262603)) (node (lf 16712016041) (lf 1135030259721961550) (lf 16712016041) (lf 16712016041))) (node (node (lf 13490266249) (lf 3195235) (lf 7305793433487435923464) (lf 13490266249)) (node (lf 134702322458773) (lf 136352529055828) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712329) (lf 864786791604420654) (lf 1712329) (lf 1712329)) (node (lf 2007157) (lf 698136016963354636) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 86866653634590) (lf 118756785651726) (lf 14161207443)) (node (lf 4362575917) (lf 7896017198347805163550) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 1116991671688134708) (lf 2056413) (lf 2056413)) (node (lf 136905775554745) (lf 118757658886164) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1843359) (lf 810743593928343587) (lf 1071946878649942052) (lf 1843359)) (node (lf 125907840311429) (lf 900815594260594734) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876163) (lf 1116998268757852224) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 138004547862566) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 138004682965102) (lf 7158066364012550996100)) (node (lf 61026184060943) (lf 918844280247222307) (lf 1044949475108126800) (lf 61026184060943)) (node (lf 100344827939109294114897932) (lf 9298023798844391161900) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792429613) (lf 9298167937122211463254) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9887797121270128132100) (lf 3211631) (lf 9076861008551869251592) (lf 9887797121270128132100)) (node (lf 135802102669491) (lf 1117015865977405536) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544308438262509879364) (lf 95663149400110) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1135043461982863588) (lf 936833944040112140) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1237015) (lf 94569274826796) (lf 828752501322055700) (lf 1237015)) (node (lf 4362592311) (lf 7896071241543333707806) (lf 4362592311) (lf 4362592311)) (node (lf 794717) (lf 8265006136212335362102) (lf 794717) (lf 794717)) (node (lf 136904835801273) (lf 882790749182656534) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 99517413531813) (lf 1008901984982138926) (lf 7305793448880598712356) (lf 99517413531813)) (node (lf 118210990497927) (lf 1008906383364194358) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 9372062987713613070400) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 16846094384) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3359055) (lf 1130538762238869612) (lf 11074117765)) (node (lf 130854635823246) (lf 112161125466188) (lf 972891881875308612) (lf 130854635823246)) (node (lf 8707854107422429315212) (lf 1144008871808450604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438291503) (lf 698136016694919176) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961448981879698046982) (lf 3219847) (lf 1098979473544347660) (lf 9961448981879698046982)) (node (lf 136901614280873) (lf 774711505488019486) (lf 136901614280873) (lf 136901614280873)) (node (lf 135804250415303) (lf 9298276001523035996206) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975162455) (lf 1130493675953225742) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 963857191810515078) (lf 136352529449080) (lf 7674737328758622568468) (lf 963857191810515078)) (node (lf 17114325167) (lf 86867056377886) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 1135007169977630774) (lf 8523604055) (lf 8523604055)) (node (lf 16980549853) (lf 101166076878884) (lf 16980549853) (lf 16980549853))) (node (node (lf 10847144912193109418018) (lf 963869287243235380) (lf 1044953871812460580) (lf 10847144912193109418018)) (node (lf 57729259970569) (lf 963882481718313036) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 9372062992111659581512) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 138004280049768) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 738665108900970504) (lf 4765048839)) (node (lf 16308953267) (lf 123158389325902) (lf 8707908146763358076998) (lf 16308953267)) (node (lf 1712209) (lf 7896017207143898185774) (lf 1712209) (lf 1712209)) (node (lf 16040927441) (lf 891797947497889800) (lf 16040927441) (lf 16040927441))) (node (node (lf 14026924169) (lf 95668450910254) (lf 675618012652552206) (lf 14026924169)) (node (lf 1548459) (lf 9297933719155262193694) (lf 1548459) (lf 1548459)) (node (lf 136903762043081) (lf 7527172400960118521908) (lf 136903762043081) (lf 136903762043081)) (node (lf 135805189939383) (lf 1062934733740933134) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 156136825323532) (lf 918828887084204067) (lf 82466593619990) (lf 156136825323532)) (node (lf 581699) (lf 9298167906335885885470) (lf 581699) (lf 581699)) (node (lf 1843423) (lf 900825483825446976) (lf 1843423) (lf 1843423)) (node (lf 17114800321) (lf 1107975678689460260) (lf 17114800321) (lf 17114800321))) (node (node (lf 90068884478223274941366282) (lf 100061195821110) (lf 118761215098918) (lf 90068884478223274941366282)) (node (lf 119310502109321) (lf 7084333445201925619756) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 9150593979034708475980) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 1130533261996294212) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1130531063778312272) (lf 1204357)) (node (lf 130304812884133) (lf 1008911880586788928) (lf 129756868476976) (lf 130304812884133)) (node (lf 1679437) (lf 7527091331768779194412) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 1144052852273938510) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 3342691) (lf 7674737322161552801800) (lf 9597722763)) (node (lf 9002839869819446395028) (lf 139648916504660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933395) (lf 9298023799943902789678) (lf 5704933395) (lf 5704933395)) (node (lf 68727597867061) (lf 738675560435449868) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3556941843) (lf 86867056287774) (lf 7305793436785970806798) (lf 3556941843)) (node (lf 499765) (lf 9371756724247253647390) (lf 499765) (lf 499765)) (node (lf 2056415) (lf 9298122882434240004148) (lf 2056415) (lf 2056415)) (node (lf 136905775456473) (lf 1062934734143586324) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 303139) (lf 864786790262095907) (lf 891802890870849572) (lf 303139)) (node (lf 1026930679425286276) (lf 1008901985317683246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892547) (lf 1008911876090396736) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 138005084799014) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 1130533264412213352) (lf 2483101701)) (node (lf 34637770711055) (lf 109964249645128) (lf 130856380727406) (lf 34637770711055)) (node (lf 130305886871693) (lf 8265042159511796252716) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726061) (lf 9372081014206750490710) (lf 15906726061) (lf 15906726061))) (node (node (lf 13758472325) (lf 3482023) (lf 6051207673089068548108) (lf 13758472325)) (node (lf 1107989974287311026) (lf 1144037461594194016) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1761367) (lf 1135002771931119662) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 1044920335097200652) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5838725143) (lf 105564391891008) (lf 101165002178580) (lf 5838725143)) (node (lf 4228309039) (lf 9371810767442782191646) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 900819986669961270) (lf 8389369933) (lf 8389369933)) (node (lf 1040507) (lf 138003206029334) (lf 1040507) (lf 1040507))) (node (node (lf 125906229469349) (lf 1135014320159031342) (lf 7674737337554715590692) (lf 125906229469349)) (node (lf 1035937878814244998) (lf 1008911880922333248) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 9150503904843137646664) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 138004547862576) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 1130538762775740532) (lf 13221798021)) (node (lf 1369129474381430828) (lf 1117004865827602467) (lf 9002947964452679057476) (lf 1369129474381430828)) (node (lf 61028331806791) (lf 9298122878036193493036) (lf 61028331806791) (lf 61028331806791)) (node (lf 13503516619794991923246) (lf 698140414741495816) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671480971) (lf 3441021) (lf 972886380558991372) (lf 10671480971)) (node (lf 1116994424628740264) (lf 1008898686111711262) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 118211661586583) (lf 7527091336166825705524) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775538391) (lf 137998239137806) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7896026205551422750854) (lf 139651064332414) (lf 9002947938064399990804) (lf 7896026205551422750854)) (node (lf 1441187619047702576) (lf 1134993975838097438) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8523603999) (lf 1135007169977679926) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544902529086) (lf 891802896575283236) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101716168319113) (lf 1116991674574110772) (lf 9003056033251550101540) (lf 101716168319113)) (node (lf 128106595147973) (lf 1144026466813460556) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 1117004865827618892) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 138004682702958) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 891787497707978760) (lf 10134610055)) (node (lf 64324987297813) (lf 138546787237955) (lf 1044953874765250640) (lf 64324987297813)) (node (lf 53331750395977) (lf 9371756733043346669614) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941713) (lf 118757658787848) (lf 1941713) (lf 1941713))) (node (node (lf 1712269) (lf 92369916772382) (lf 828752500919402510) (lf 1712269)) (node (lf 1564843) (lf 7084333437505344225310) (lf 1564843) (lf 1564843)) (node (lf 136354006221000) (lf 7896125296833490157620) (lf 136354006221000) (lf 136354006221000)) (node (lf 9150697582724241866934) (lf 1130493676355878932) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1302559) (lf 107213927071788) (lf 118757322522646) (lf 1302559)) (node (lf 1630403) (lf 9372080983420424912926) (lf 1630403) (lf 1630403)) (node (lf 15101272273) (lf 9150485886046581620800) (lf 15101272273) (lf 15101272273)) (node (lf 16980582625) (lf 16845832230) (lf 16980582625) (lf 16980582625))) (node (node (lf 11745452171) (lf 1135007172595253302) (lf 114361557975088) (lf 11745452171)) (node (lf 128107668906121) (lf 783720898799976492) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621361843598311524) (lf 9372062994310682837068) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3326247) (lf 1130538759554515012) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1130534362313244752) (lf 1204359)) (node (lf 1062944631225090188) (lf 1116998268757762112) (lf 936856486981271620) (lf 1062944631225090188)) (node (lf 59928820162629) (lf 9297978762848117375020) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 1144031961552699476) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 3309929) (lf 8781541966586139164680) (lf 13624270987)) (node (lf 30239992635415) (lf 1117010366271782998) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134419) (lf 8265042160611307880494) (lf 14430134419) (lf 14430134419)) (node (lf 112434676557187077582389300) (lf 85221546786828) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 696341) (lf 1116982328389730334) (lf 972886380693209102) (lf 696341)) (node (lf 1024061) (lf 819741999237611550) (lf 1024061) (lf 1024061)) (node (lf 1728667) (lf 9371954894725486215220) (lf 1728667) (lf 1728667)) (node (lf 16712114393) (lf 1130537656821645332) (lf 16712114393) (lf 16712114393))) (node (node (lf 1351843) (lf 900827139535339566) (lf 1062939679261065252) (lf 1351843)) (node (lf 56630687948871) (lf 900818892795478068) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925283) (lf 8265105220901695832128) (lf 1925283) (lf 1925283)) (node (lf 3482023) (lf 16845832240) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 1130537662458789992) (lf 4630618117)) (node (lf 91277957943850287122169870) (lf 1117002669690388552) (lf 1108013064030961768) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 9150503889449974857772) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484269) (lf 9372081032898448162936) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 3309941) (lf 828752500785184780) (lf 1171471)) (node (lf 1107989974220161174) (lf 1135043453861691459) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 65427317907527) (lf 1135002771931168814) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827109511271) (lf 1071941932861472780) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 100615985488019) (lf 112161461657676) (lf 891813891221798932) (lf 100615985488019)) (node (lf 8523341871) (lf 9371846796239801221150) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 7896125297933001785398) (lf 16980353229) (lf 16980353229)) (node (lf 2089211) (lf 1071941933532561430) (lf 2089211) (lf 2089211))) (node (node (lf 6641602578041397330052) (lf 864790095440904244) (lf 9002902910864219226148) (lf 6641602578041397330052)) (node (lf 44535120453701) (lf 109962437705800) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 1135017065582329928) (lf 15638241445) (lf 15638241445)) (node (lf 3244303) (lf 138005084799024) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543577607) (lf 3227987) (lf 972855593964519432) (lf 1543577607)) (node (lf 3691421747) (lf 1144026466477916236) (lf 1071975471724216388) (lf 3691421747)) (node (lf 43435743043599) (lf 9371954890327439704108) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 85221278269448) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745353871) (lf 3359103) (lf 1062968268711362572) (lf 11745353871)) (node (lf 499763) (lf 6715389548831227346974) (lf 499763) (lf 499763)) (node (lf 135804116066455) (lf 7527136372163099492404) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775440055) (lf 891797947900542990) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 18790662152) (lf 810742494416699427) (lf 9076861015148939018260) (lf 18790662152)) (node (lf 175926223028272) (lf 1116979577060229150) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114587295) (lf 9298122883533751631926) (lf 17114587295) (lf 17114587295)) (node (lf 17114783983) (lf 138003206144036) (lf 17114783983) (lf 17114783983))) (node (node (lf 101166412497032) (lf 864791194952532022) (lf 14495907878) (lf 101166412497032)) (node (lf 114912455614601) (lf 138549740404820) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798663) (lf 1008918473160163404) (lf 7986798663) (lf 7986798663)) (node (lf 3473695) (lf 1130512371275055172) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3318163) (lf 891787497708060680) (lf 1122313)) (node (lf 101716973740197) (lf 117658683621460) (lf 1062977069904658536) (lf 101716973740197)) (node (lf 1513262256791060552) (lf 819750795330633774) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7852679251) (lf 1062934733338279944) (lf 7852679251) (lf 7852679251))) (node (node (lf 1543675923) (lf 810737553727979550) (lf 972867688995258382) (lf 1543675923)) (node (lf 1466523) (lf 9150368773764572102686) (lf 1466523) (lf 1466523)) (node (lf 761939) (lf 9371864822732938641460) (lf 761939) (lf 761939)) (node (lf 66528440393833) (lf 101165002874900) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10551960982613777367054) (lf 963864889196724268) (lf 9076861016248450646038) (lf 10551960982613777367054)) (node (lf 46734412161093) (lf 94569274916908) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 7896125303430559924288) (lf 876645) (lf 876645)) (node (lf 2040033) (lf 138001997414438) (lf 2040033) (lf 2040033))) (node (node (lf 1417261) (lf 900825489529700416) (lf 134152767569968) (lf 1417261)) (node (lf 8560262138234951729288) (lf 9297942734051098345516) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621361843598295112) (lf 136347495596110) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3457325) (lf 138003206422598) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 138004280311912) (lf 1335435)) (node (lf 1433647) (lf 1135014321366990912) (lf 936857586492899398) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 864785692092792876) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 1135043453861691476) (lf 1941613) (lf 1941613))) (node (node (lf 5167489035) (lf 3244397) (lf 8781587002582412951560) (lf 5167489035)) (node (lf 11437512784544503578662) (lf 1135024766928781398) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 46734814781461) (lf 8265060175009817395246) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576181) (lf 882790748511567884) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10000416900) (lf 1135014319085289502) (lf 1071975468100337678) (lf 10000416900)) (node (lf 16980091061) (lf 9297978755151535980574) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 7527136373262611120182) (lf 1810525) (lf 1810525)) (node (lf 136905641107641) (lf 137998775926806) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10773132750418740527108) (lf 107214061289518) (lf 891813892295540772) (lf 10773132750418740527108)) (node (lf 98531217785703672605851654) (lf 1116991674909655092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 9150593972437638709312) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 138001997414448) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3162443) (lf 1099008061853302892) (lf 10000343173)) (node (lf 104465350082702) (lf 1144024269602144328) (lf 972886384317087812) (lf 104465350082702)) (node (lf 8707854109071898132676) (lf 963864884029276204) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 107762542403652) (lf 1957999) (lf 1957999))) (node (node (lf 25840603750407) (lf 3424633) (lf 8560027917512914272268) (lf 25840603750407)) (node (lf 106115288719529) (lf 1144050657881211000) (lf 106115288719529) (lf 106115288719529)) (node (lf 12618104419007622332438) (lf 9371909855430677545006) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 66528440148023) (lf 1107970729880502284) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118208171532423) (lf 13087604820) (lf 7305793440084505690132) (lf 118208171532423)) (node (lf 12819292335) (lf 8265060166213724373022) (lf 12819292335) (lf 12819292335)) (node (lf 6510338127) (lf 9371864823832450269238) (lf 6510338127) (lf 6510338127)) (node (lf 14020088513050675347548) (lf 137999715450916) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412526040113556504708) (lf 98961684070435) (lf 8707800041680603316260) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 1117002670025932872) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 9150593976835685220424) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 138001864130628) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3375445) (lf 7674512142180183867400) (lf 2617368583)) (node (lf 12282405043) (lf 13086916686) (lf 8707800060372300988486) (lf 12282405043)) (node (lf 100949364644900102929465414) (lf 7084360467899201519662) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960233) (lf 101165472743432) (lf 16040960233) (lf 16040960233))) (node (node (lf 9597722761) (lf 3473791) (lf 7674512145478718750734) (lf 9597722761)) (node (lf 417835) (lf 774706002963824670) (lf 417835) (lf 417835)) (node (lf 9076770979996205891734) (lf 8265006135112823734324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805995245751) (lf 118757658837006) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269899) (lf 864785697394393132) (lf 7305649325995941199894) (lf 1269899)) (node (lf 1581245) (lf 9150548917749667250206) (lf 1581245) (lf 1581245)) (node (lf 193520556818524) (lf 9371954895824997842998) (lf 193520556818524) (lf 193520556818524)) (node (lf 17114833121) (lf 1130533259848810532) (lf 17114833121) (lf 17114833121))) (node (node (lf 127555698237576) (lf 918834384642424867) (lf 936856480001851430) (lf 127555698237576)) (node (lf 119311039013061) (lf 1144037461929738336) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577798375) (lf 8265105227498765598796) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 138003206406212) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11342520455) (lf 3490145) (lf 882806691161735176) (lf 11342520455)) (node (lf 101716973625493) (lf 123158389325908) (lf 9076861061328427384936) (lf 101716973625493)) (node (lf 15101206733) (lf 9297978763947629002798) (lf 15101206733) (lf 15101206733)) (node (lf 16577896691) (lf 1098963530357309448) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570224147) (lf 900809546275553310) (lf 9002749776382260445198) (lf 5570224147)) (node (lf 2056347) (lf 7084360459103108497438) (lf 2056347) (lf 2056347)) (node (lf 12765696389844770111562) (lf 1135006070466002996) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 206716307144808) (lf 891797948303196180) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 14966579343) (lf 1116987276527599660) (lf 891802890870767652) (lf 14966579343)) (node (lf 97926681115941660810297348) (lf 1144008874627416108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 9371864829330008408128) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 16846094374) (lf 3162371) (lf 3162371))) (node (node (lf 26941055082509) (lf 105558351306816) (lf 118760409694256) (lf 26941055082509)) (node (lf 5302231115) (lf 7527082324569524437036) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 1117010363385823310) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178801) (lf 1130533262130511942) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326259) (lf 118761215713360) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 963875879145439267) (lf 118761215098928) (lf 59926403915789)) (node (lf 13758980235) (lf 9297969755648862617644) (lf 13758980235) (lf 13758980235)) (node (lf 15638012073) (lf 1144037459110920270) (lf 15638012073) (lf 15638012073))) (node (node (lf 900812293645844612) (lf 3228003) (lf 7674728314962298044424) (lf 900812293645844612)) (node (lf 6936804533563976614036) (lf 138549404860500) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1843409) (lf 7896071250339426730030) (lf 1843409) (lf 1843409)) (node (lf 68727597867123) (lf 698139315498287116) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7748434236364146507923) (lf 107212987547678) (lf 1062927584633159694) (lf 7748434236364146507923)) (node (lf 532541) (lf 8264952079822667284510) (lf 532541) (lf 532541)) (node (lf 1810587) (lf 1135006070466052148) (lf 1810587) (lf 1810587)) (node (lf 16712130793) (lf 138003206012948) (lf 16712130793) (lf 16712130793))) (node (node (lf 1843393) (lf 810743601377476654) (lf 1107975676205776932) (lf 1843393)) (node (lf 1026932878649893058) (lf 918829992770109486) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876131) (lf 1135012667535769664) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 130852286480422) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3547567) (lf 138005085618292) (lf 1089541)) (node (lf 25841409253391) (lf 918844286085726280) (lf 1062963873617641552) (lf 25841409253391)) (node (lf 114912724082885) (lf 9371810775139363586092) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 9371954913417183887446) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11610988683) (lf 3244399) (lf 6051171644292049518604) (lf 11610988683)) (node (lf 105015777091735) (lf 1135030262339436640) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544200348022960848916) (lf 963865983540903982) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9298276040563618513076) (lf 1130517865075179532) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 2080563219) (lf 107213927809068) (lf 7305649324896429572116) (lf 2080563219)) (node (lf 4362592303) (lf 8265006123018195828766) (lf 4362592303) (lf 4362592303)) (node (lf 6241820749) (lf 9150449851752004452406) (lf 6241820749) (lf 6241820749)) (node (lf 9187586568371679461560) (lf 1130511268676403222) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 95119098552453) (lf 1008913530592428078) (lf 7674728330355460833316) (lf 95119098552453)) (node (lf 127008023044231) (lf 900825489865244736) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852630117) (lf 9372081002112122585152) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 127553751547952) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3408207) (lf 1130537662861443182) (lf 13221601413)) (node (lf 1071961176664260750) (lf 112163272949836) (lf 8560226106682844512324) (lf 1071961176664260750)) (node (lf 8707854109071898083468) (lf 1008900880974118956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61029808201775) (lf 1130481580922486792) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 9961593097067773902854) (lf 3375485) (lf 7305793435686459179020) (lf 9961593097067773902854)) (node (lf 136902151184553) (lf 864783498035593246) (lf 136902151184553) (lf 136902151184553)) (node (lf 119311441649815) (lf 9372062977818008420398) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975162423) (lf 85221680922638) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 963870386419851410) (lf 138549740724348) (lf 9002902902068126203924) (lf 963870386419851410)) (node (lf 17114325151) (lf 963857187447881758) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 1144014369366589494) (lf 6376054815) (lf 6376054815)) (node (lf 16980549821) (lf 138001058660388) (lf 16980549821) (lf 16980549821))) (node (node (lf 10847144907794593103878) (lf 1008905279020367907) (lf 1062968270321975332) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 1008918477992099916) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 112155823816780) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 129754721378412) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 7305649318299359805448) (lf 9597689991)) (node (lf 16308920467) (lf 136350381572174) (lf 8781695123058330501190) (lf 16308920467)) (node (lf 44535523156041) (lf 8264952088618760306734) (lf 44535523156041) (lf 44535523156041)) (node (lf 1958097) (lf 1130512367248523272) (lf 1958097) (lf 1958097))) (node (node (lf 1712271) (lf 105564055560256) (lf 8781325797102559870990) (lf 1712271)) (node (lf 1548443) (lf 9371720695450234617886) (lf 1548443) (lf 1548443)) (node (lf 136904298930377) (lf 8265042163909842763828) (lf 136904298930377) (lf 136904298930377)) (node (lf 9372063017957968363734) (lf 1071941932995690510) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 156136825651220) (lf 918828892922937388) (lf 891795194289373206) (lf 156136825651220)) (node (lf 614467) (lf 9371954882630858309662) (lf 614467) (lf 614467)) (node (lf 15101305049) (lf 900825484228100160) (lf 15101305049) (lf 15101305049)) (node (lf 2089185) (lf 1130538757407031332) (lf 2089185) (lf 2089185))) (node (node (lf 11745468587) (lf 963870386754863158) (lf 127557845188646) (lf 11745468587)) (node (lf 128106595131529) (lf 7379481350381815316524) (lf 128106595131529) (lf 128106595131529)) (node (lf 1108016365787996358) (lf 9298167931624653324364) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3227943) (lf 1071964473856475204) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 1062963871671484496) (lf 1335429)) (node (lf 130303739076749) (lf 1008911876090257472) (lf 130856380121136) (lf 130303739076749)) (node (lf 59928551710789) (lf 819749695416352812) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742795) (lf 1008923970718318676) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3178857) (lf 972886380290555912) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 139646433132611) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7718232147) (lf 9371810776238875213870) (lf 7718232147) (lf 7718232147)) (node (lf 66528305913909) (lf 1130493675819008012) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5704425491) (lf 107212987596830) (lf 7674728318260832927758) (lf 5704425491)) (node (lf 8389107765) (lf 7379517371482252951582) (lf 8389107765) (lf 8389107765)) (node (lf 1826971) (lf 9371909858729212428340) (lf 1826971) (lf 1826971)) (node (lf 136905775456441) (lf 1130533258775068692) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 319523) (lf 864786796906020910) (lf 936838887815643172) (lf 319523)) (node (lf 1026932878448541828) (lf 1116988376374771758) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892515) (lf 1116998268757901376) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 135250333057062) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 1071984265065775208) (lf 4630585349)) (node (lf 61026049777679) (lf 109956800512035) (lf 134154915610740) (lf 61026049777679)) (node (lf 121510062301381) (lf 918828887218683948) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 9298276029010826690656) (lf 15906676941) (lf 15906676941))) (node (node (lf 13758734477) (lf 3178869) (lf 828744804203675660) (lf 13758734477)) (node (lf 9076653869361651925142) (lf 1144037459110920259) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003847) (lf 1144009971320078382) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043461982748852) (lf 1130531059214909452) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5838921751) (lf 109962437656611) (lf 101165002260500) (lf 5838921751)) (node (lf 4228309023) (lf 900806792530427934) (lf 4228309023) (lf 4228309023)) (node (lf 761933) (lf 8265042165009354391606) (lf 761933) (lf 761933)) (node (lf 1007731) (lf 1044920335768289302) (lf 1007731) (lf 1007731))) (node (node (lf 125905424130181) (lf 1144009973803499566) (lf 972886382169604132) (lf 125905424130181)) (node (lf 8486466154191170060422) (lf 1135012670488936512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 9371864833728054919240) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 130852286480432) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 7674476113383164837896) (lf 7231862348606289805445)) (node (lf 167130062790702) (lf 1117004870861127756) (lf 9076734940747651481668) (lf 167130062790702)) (node (lf 44535523106831) (lf 9371909854331165917228) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718443) (lf 1130485978969063432) (lf 17114718443) (lf 17114718443))) (node (node (lf 11745222795) (lf 3473789) (lf 8560181039900245147660) (lf 11745222795)) (node (lf 1116998273120780456) (lf 1144006674933071902) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 135804116164759) (lf 8264961099116549947444) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775538359) (lf 138001058480142) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1543675913) (lf 783720896249823267) (lf 1044953870738718740) (lf 1543675913)) (node (lf 1441187619047702576) (lf 1144001175227056158) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101321431) (lf 1144014369366638646) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902398014) (lf 891802894427799588) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 128105521160357) (lf 1135006073083625524) (lf 9076861023945032040484) (lf 128105521160357)) (node (lf 110514274869385) (lf 123156577386574) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986864231) (lf 1135019264605536332) (lf 7986864231) (lf 7986864231)) (node (lf 3359007) (lf 138005085356148) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3440987) (lf 936823494652772360) (lf 13355835527)) (node (lf 11363464594523139899412) (lf 138551552344142) (lf 1062968273274765392) (lf 11363464594523139899412)) (node (lf 1513254010252525640) (lf 7084369475098456277038) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1908945) (lf 138003205914632) (lf 1908945) (lf 1908945))) (node (node (lf 1712265) (lf 774708756708950046) (lf 7231862345302922264590) (lf 1712265)) (node (lf 1564827) (lf 783713202218582046) (lf 1564827) (lf 1564827)) (node (lf 1117015867454570696) (lf 8265060178308352278580) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9372063017957162926262) (lf 85222083575828) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1288081172555022350) (lf 94568939421740) (lf 1071939182068629526) (lf 1288081172555022350)) (node (lf 1663171) (lf 783720904437121068) (lf 1663171) (lf 1663171)) (node (lf 1843417) (lf 9298059838636526469184) (lf 1843417) (lf 1843417)) (node (lf 16980582593) (lf 107762541953062) (lf 16980582593) (lf 16980582593))) (node (node (lf 15772016811) (lf 1135007169977540662) (lf 14497022000) (lf 15772016811)) (node (lf 8560262142083443769540) (lf 7895990184446622285868) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621353597059760200) (lf 9372081008709192351820) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3244331) (lf 936857584546742342) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 1130537660848177232) (lf 1335431)) (node (lf 1062952877763674252) (lf 1116999922857476160) (lf 118760410644548) (lf 1062952877763674252)) (node (lf 44535388872717) (lf 9371765739143089799212) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 1117015860944044116) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 972891877848776712) (lf 7453250302387237781643)) (node (lf 65424633258023) (lf 1117010368419266646) (lf 65424633258023) (lf 65424633258023)) (node (lf 16309182611) (lf 918829986730311726) (lf 16309182611) (lf 16309182611)) (node (lf 112434528969722038816768052) (lf 137998104920076) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5704687637) (lf 1116979577060089886) (lf 8560181040999756775438) (lf 5704687637)) (node (lf 12953559221) (lf 7896026205547059920926) (lf 12953559221) (lf 12953559221)) (node (lf 2056395) (lf 9372062981116543303732) (lf 2056395) (lf 2056395)) (node (lf 16712114361) (lf 1130538756333289492) (lf 16712114361) (lf 16712114361))) (node (node (lf 1400995) (lf 918829992434565166) (lf 1071946878650023972) (lf 1400995)) (node (lf 47834057990151) (lf 918833291304992820) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990851) (lf 9150548936441364922432) (lf 1990851) (lf 1990851)) (node (lf 3514795) (lf 107762541953072) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 1130538761970434152) (lf 4630683653)) (node (lf 91277957943849737030778894) (lf 1117002671837872200) (lf 1099008063799459948) (lf 91277957943849737030778894)) (node (lf 130306960629957) (lf 9298077842039919706156) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906480301) (lf 85221278965768) (lf 15906480301) (lf 15906480301))) (node (node (lf 25840603750411) (lf 3252619) (lf 7305649320498383061004) (lf 25840603750411)) (node (lf 106115288719541) (lf 1135043458626453624) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 1144009971320127534) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511255) (lf 1130534357749841932) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118208171532435) (lf 112163273637964) (lf 936849887495585812) (lf 118208171532435)) (node (lf 8523341855) (lf 918821190637289502) (lf 8523341855) (lf 8523341855)) (node (lf 138553499295948) (lf 8265060179407863906358) (lf 138553499295948) (lf 138553499295948)) (node (lf 2056435) (lf 1130534358420930582) (lf 2056435) (lf 2056435))) (node (node (lf 8412526040113757855906) (lf 918833290969448500) (lf 9076689887159191650340) (lf 8412526040113757855906)) (node (lf 57729259987013) (lf 109962437754952) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 1144024264971288648) (lf 16443613413) (lf 16443613413)) (node (lf 3277079) (lf 135250333057072) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617319431) (lf 3277139) (lf 828743704423596040) (lf 2617319431)) (node (lf 3691405331) (lf 1144026468625399884) (lf 9076861041537218084932) (lf 3691405331)) (node (lf 61028197556239) (lf 9298276000423524368428) (lf 61028197556239) (lf 61028197556239)) (node (lf 17114718383) (lf 137997836402696) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938911371) (lf 3383707) (lf 9076861010750892507148) (lf 96217938911371)) (node (lf 1007677) (lf 7084324430306089467934) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061571270) (lf 864790089736650804) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775308983) (lf 1130512367651176462) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 18790645768) (lf 810742501865848876) (lf 738672804811276310) (lf 18790645768)) (node (lf 175926223011888) (lf 1134993975838146590) (lf 175926223011888) (lf 175926223011888)) (node (lf 1843297) (lf 9371909859828724056118) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 1044925283906158628) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127555698237604) (lf 878307492667850806) (lf 14497021990) (lf 127555698237604)) (node (lf 128107668906183) (lf 1008923975550238806) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798631) (lf 1117004865827668044) (lf 7986798631) (lf 7986798631)) (node (lf 3490079) (lf 936856485035114564) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4899020807) (lf 3375457) (lf 936823494652854280) (lf 4899020807)) (node (lf 134702322573477) (lf 117660831105108) (lf 1071984269159415912) (lf 134702322573477)) (node (lf 14027432137) (lf 7896026214343152943150) (lf 14027432137) (lf 14027432137)) (node (lf 7852679219) (lf 1130533257969762312) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 819744752982736926) (lf 8560027918612425900046) (lf 3422724115)) (node (lf 2056371) (lf 9297942726354516951070) (lf 2056371) (lf 2056371)) (node (lf 761931) (lf 98961684283444) (lf 761931) (lf 761931)) (node (lf 206716307161204) (lf 138001058529300) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10671546511) (lf 1008900880973791267) (lf 90163175014436) (lf 10671546511)) (node (lf 97926681115943860034904130) (lf 963864889532268588) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942183) (lf 8265060184905422045248) (lf 942183) (lf 942183)) (node (lf 2040001) (lf 114359611818022) (lf 2040001) (lf 2040001))) (node (node (lf 26941055131685) (lf 900827140743299136) (lf 135252279214128) (lf 26941055131685)) (node (lf 8560262142083443769480) (lf 9371729710346070769708) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712016103) (lf 138546787287118) (lf 16712016103) (lf 16712016103)) (node (lf 3359023) (lf 1044943975603830854) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597579) (lf 3408193) (lf 129756868862060) (lf 1597579)) (node (lf 26941189349415) (lf 1144019869408149568) (lf 118760544862278) (lf 26941189349415)) (node (lf 100344237589254090412032012) (lf 7896071249239915102252) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478797) (lf 1144050653250650196) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3020005381) (lf 3309933) (lf 1044953869933412360) (lf 3020005381)) (node (lf 11437512784544503578646) (lf 1144031964036055126) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 64327135158293) (lf 9150503890549486485550) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028021) (lf 1130511268005314572) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12080816274) (lf 1144003926154002462) (lf 9076861011850404134926) (lf 12080816274)) (node (lf 16980091053) (lf 9371765731446508404766) (lf 16980091053) (lf 16980091053)) (node (lf 6510321749) (lf 864791189248278582) (lf 6510321749) (lf 6510321749)) (node (lf 16712016089) (lf 85222217875478) (lf 16712016089) (lf 16712016089))) (node (node (lf 10773348923200854310916) (lf 95663149309998) (lf 936849888569327652) (lf 10773348923200854310916)) (node (lf 98531217821732469624815622) (lf 1135006073419169844) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 9298167925027583557696) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 114359611818032) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 1130537662727225452) (lf 11074084997)) (node (lf 130854635823274) (lf 112155421147171) (lf 8560181070686570725444) (lf 130854635823274)) (node (lf 8117504253868195217548) (lf 1008900880974069804) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438324303) (lf 129752774959212) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 43432789794823) (lf 3449251) (lf 101164465389580) (lf 43432789794823)) (node (lf 136901614297257) (lf 1144052854756982908) (lf 136901614297257) (lf 136901614297257)) (node (lf 12618104422856248573974) (lf 9150593962542034059310) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 69826975260759) (lf 1130538755796418572) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118209782210711) (lf 123156577386531) (lf 7674728321559367811092) (lf 118209782210711)) (node (lf 12819292319) (lf 9150503881753393463326) (lf 12819292319) (lf 12819292319)) (node (lf 8523620447) (lf 100061195911222) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675216444) (lf 90170355744804) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 30239724199943) (lf 98966985932852) (lf 8781587017975575740452) (lf 30239724199943)) (node (lf 57729259986953) (lf 1135017068535447624) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 9298167929425630068808) (lf 16443547813) (lf 16443547813)) (node (lf 3490073) (lf 138001998348358) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764852231) (lf 3391829) (lf 972858892499451912) (lf 4764852231)) (node (lf 12148170899) (lf 117658683621454) (lf 1044953874094161990) (lf 12148170899)) (node (lf 100948774286038799349235726) (lf 7527082325669036064814) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1958125) (lf 138001058430984) (lf 1958125) (lf 1958125))) (node (node (lf 1171597) (lf 3506559) (lf 9002677718788222386190) (lf 1171597)) (node (lf 11585104751533025017898) (lf 7895981169550786134046) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 9076798002144061472918) (lf 9150449850652492824628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310323415) (lf 138003205963790) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 4093812749) (lf 878307491996762156) (lf 7674584207470803320854) (lf 4093812749)) (node (lf 1581241) (lf 9298122870339612098590) (lf 1581241) (lf 1581241)) (node (lf 1585320401457348688) (lf 9298276005921082507318) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17114833089) (lf 1071946881670430756) (lf 17114833089) (lf 17114833089))) (node (node (lf 1044936279962452104) (lf 100060793061411) (lf 118760409694246) (lf 1044936279962452104)) (node (lf 128107132035269) (lf 1135043456814514296) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 9150548943038434689100) (lf 15638257863) (lf 15638257863)) (node (lf 3309861) (lf 1044942876092203076) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13490004103) (lf 3514795) (lf 891813890416492552) (lf 13490004103)) (node (lf 134702591025317) (lf 136347495596067) (lf 9076870070726705397868) (lf 134702591025317)) (node (lf 1712333) (lf 9371765740242601426990) (lf 1712333) (lf 1712333)) (node (lf 16443662547) (lf 1130537656016338952) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 900827138461597726) (lf 9076536752677232869390) (lf 10134659219)) (node (lf 9224227824150015983770) (lf 7527082316872943042590) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827037) (lf 1144013269854961716) (lf 1827037) (lf 1827037)) (node (lf 16712130805) (lf 1130512368053829652) (lf 16712130805) (lf 16712130805))) (node (node (lf 105014031999119) (lf 1135014320024813612) (lf 936838887815561252) (lf 105014031999119)) (node (lf 97926681115943859833552900) (lf 810743601713020974) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 105558754050112) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 127553751547942) (lf 3187075) (lf 3187075))) (node (node (lf 59926672416805) (lf 107215269249088) (lf 1044942872669356080) (lf 59926672416805)) (node (lf 7181295691) (lf 810742496161595436) (lf 7181295691) (lf 7181295691)) (node (lf 15638241481) (lf 1135024762163740750) (lf 15638241481) (lf 15638241481)) (node (lf 3211569) (lf 1071965573368102982) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p37457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdb41eb939ea80f16342c78024a80b0d9414d93ad27be4ef69de8838a80710ec1c55401887210ac28d44cb8996146a9ffc3650fda206c41d839f095a13b29fec81b117120be46288850af91e2e3c5882ea7f7177c1e693f98b66182a9fbc2810d554f5e2d993d6a7eb0d8c017837ca7e74f648dc53f183060b3a9f7c4ad052605229f6d19f27d71c948dc53d786d64f5a9f4c7430d494f568dd93d527c246e29f3c7c50fa14f960f782fea6b74d6c41553e3831e175c14d81c8a7c3177c1b683d707594f568dd91ad27aa46e29ebc04b27ad4f7e0c785d903914f763aa91bea7ab4f548bf464b8c1a192a9eac05927aa4f6e03d93d9804e00bc8d3836b0b664f5e1f1838ca7ab17640c787a510ea463c3f581c70446198c8df53d38442071a9e8c21d01b54f3e0798148a79b010c99553b1a7621fb29e5c009002a04729e4c56f09d54f1e37984c9278b15bc27753c3825e0e7a9e0d2db10694efe1408120a77b21d43f553bb8a1610f22c8c5910cb54ee699c888e8a13088c0e344df82ee051a26ec4dd0a12137a9dbc67d0b7a166a9dac5bd26894a6e1b5929aa7670a6c9cc53b19036225c2f653af87660f2c2f885a3234d4eb62ea84b7073d4eae43a87a4a75301a404342b38bca01ac1d742b185620bac15953a78b621c6430553a580b602240035399831e4e629d1c18f0442071c06293a18fce1ed645b87b4a73f131c1d7539d801a00240a1539b801205129ccc5cd00c207229cbc67d0e0a1bb21d4c36d07510a4603783ac851b0a44171828ca72b1cb429f83370e9e4e4e9478170a72313141d4414b829633841898bfa82970c241818305180d051e0a58015028d1abe0ca804503691aa635785830d511fd645687f4a71f1a343478d90a71b172c2f8538b83c608d29c4c5c103794e1e33e85bd0d4d4e1619e82aaa7071664012538181fe05129bfc4970a354df640d8896833f06340198207033d4dee33e936ea6f303fc090537781fe023401253758e6a1ccc3bd46ef8cfa1aaa375c6eb0b161bba9b9c29f11b6203e45f880ea6e31adc6ae536f8bc21d54374536d918a22c29b5c19703d200929a6c05926994da62ec936786ca0e729b2c36500ca0e7a459c8a911654d8e17382f904214d86025811ca6bf20943ce534b877a4d2a9aec07b0fb71f6c9adc8c50f3d4d664498801916e20029abc5ef26ab071c9a9c825111d4d4646187fca6974d0c9a5807aa69f4ce4425534d86ca0e7403d88332697230c3ce48d591aa235c42e5349878e0eec733534783ce08f2252c4a5119a218645f8860a68b0dac1f2804107191a062cd87370d02146a9a1c365031e1f8c41981c90d7a0e7a464c327069d1cf6298873d0f2323243c8934190f2157239ec5310e794cfe1938350a67b0c1c1a848bd919a1bdc3c9c79311794cee1b1837aa673230c41953378a0e146421f5335831a067a999c4e109d94cb639b932ca6630d8c2d183c106f54cbe3d687dca65b19fc28d532b81fe047227bc4f70ab94ca6197812b02e14c9e19980c302e54c9639686b70e954c8e18986270e814c862af84f786a6109643e887f1045108621084f70849048e25d92d70fa5047e08f800d02454c7e0ca803f0b7e09fc0e681baa63b012c1c4531b800e1e0e3c18780876301c41d853198abe1d4498bd28d10ed1ef645f87bc87630db426a85e507614c561a28756a62716cc1c353118b8e17ca987c5a5033d1f861b687e0a61b1d1c17f530b84ca0bfa984c25d05594c1e461888ea60b03fc0a447578e6a1d5a97ac36d25e94c0e1b58195009a009245ac3cd25e1228e46188a28f171e2c45a53019dd23b9c28d52ffa5f2224297ec5c1009a0e2a97dc875105d4be646287daa5ef09a416552f5898e0f441d552f387a64bc62ef92ec8fc3131c1e883ae8f1f1e3c3f0409782ba025a977c36d07554bb61b683aca5d714c42928c52a5d315042a58c3e8f9f4ba43e747d58c7a090a3cac7950fa91cf6395873ca5d3235c43b484583ce090a3cdc53d0a4a117c3cd8844a5cf0db41d844778c6e11da972c1e70c6a085a971c82d0f5b22dc3d652e191ae211244ec8b711394b7e33e86a4a5bb14cc21f52db918a20aa432c8d710c911de23b844090931f1443c47958f2a21223cdc79b10ee157a96cd29710f121a643f8868a5af1e4c433481190d221fc40852d5905e21d43ef52d386324ae2968c80b117e1f1a967c82b118a2242966c68d061e1cfa965c80b117e2332964c1e7047d4b1e2bf86e8a58b0d5c46852c38132187495c52c18bc21ba295fd28d118d4ad618692b4a57b0ad41798246a577065c0cc82fea573079c10b52b78e660c7c31c8748a53b1cac94e52b58e5614c4346873ea5674a841a852b1903e1f1646587c4a55f4a841a752ad834a0c6c108480991962022955c36f06e2146a954c48b09754a9e12e92a583ce0c6c17f52a38a62059a950d297103d4a7e3cd886509754a76298873ea53716f41c648838fb2209646187e28f331e64412477f8efe220c2be47f9915a1fe23fbc8d70fed4a6607f8024a52f232c4645295903a4a4e46b87cea52305cc947c8df0faf21fc3eb528d91ae2352945c099042d4a2618d8212a50f15f444788c311054a161a987cb91aa235c40e47978a7a15045a543578f2e1f2a1aac35705a60d52941c525060e059a2b1c405087915862b184f30ac1) (ReplayFast.packedGroup 6 0xf64035836d095a0eaa983c06b25d922c62f192ec90670f641b684c50565043608191bb235a043441988b107660edc8dc91a7276a470437a93c6916346e48c7810d26aa46ec8d685cb1162470c8bf93431186223c2f748b1a6aa467c419810d0de646ec8d685cb09920aa48bf86eb10564f72433d3c126cd20ce08686f310660ecc9ec91b89067457c8bf883326aa46e2419d1ad2376172c1b2886710361fb49ef812f073e20e443a889528911f8e2e593ef260e4e32086d1b9233e1c8c8c787e3021a44a23c1c5b9280504364198103237646b41db91a70f0645fc9da91c1233e4d540c785cb06ca03a407190b921e600c404482212746071c0b687e5281a23148e187810ce6001c08688b08f0745fc8dd818f235a172c1b2810322be03d407180e921e642e41108031038e4e943c187e4a37f00c49d247e3a2fe46ec8c78103235a4d542e593ff22be17b444788c30fc64ecc8df91c29067463c081935522fe063c8dd91ad0b964e3444788c30fc6071c11094128393063c2e58365271a223c46187e310664f0c0e452a7867a4a9a458c8b1022a1a5aa25c87f103146fe8dd9399052646faa24d1bb2873172c2f7542990361fb2a05c7550dd54fbe0c783650fc620cc0e493ef073d4ffe01e932aa7e7101c2215355820646ec2ce85a327e54c460c7931104464d528dfc18f038e087411191bf0bc21d542c8936ea6af038c081438d8bc20e32433d1bb0b96225c2f7482b831e088c9ab44a1a6a617ba1cec04107ca4ea21bec55126290dee01b83650fca1fb4462881b105620ec1bd837d073e0e74250849d0a860ff427e886709754ee69dc85eea7931c8c9e253918bca4e4242fc8cb10bd4ebe382944aa72f4ac41a64499a65a146c08284988207040c8c75069831e08bc0e347a586c60df2276c71d09d914260c781c8871b1d543734103a372040c391919e86b7063c2844103a7920db48dc90692376040c1d983c5234e0d6c263915f029e44a4025838d0afe4f2c976435ba372040c1d993c482074f248dc90690f4a44a408184c727fd040e83491b928924f243d29129233e514c015814f22be4f1408191c300f64ebc3d3410380e21794a0582a906b60b340a4939702060a3a9d7c81b112e50e2433c867117e21ba3d2d3c92372512483491bb233e1e9426284c72386457c2e4805528aa2ef4a1493aea8ab46ec37a91c10502513e1af82d08f4b46e48cf93c920d246ec3d2915f00e203fc0a48293055245fc8e1818f0b9a015c0e487ed1036225ca1c84eca7ef1bd48e047a5a37601548bf87a50b1615fc2f285e327ee470c8df91c10dea4ecc9a993108f4b51543d2807aa85351041e591a68f4b46ec2e687a510ea1faca279428a8ab00bc8d393cb07964bb2a29c05722fd51462e693d2a89f01bc973544d8b4651162e385eea79346e483491bb235a0efc9e4919f0e221c748e191c1289a225443a87a5288a01641b28711238646ec1df871d2382513444788c310664eb48af85cb073e12b43f180ff2882469c0258121057605248bf806d28534f4c87953c9a0d246b402c91bb077e172c1b2944922fe467c9e484ad073e20e443a87eb28524f7aa26c5a10dea4e32a25c67d0b7a4fdaa22d445225151268dd85e903b1511e025932aa88b01648dd83bf288700ac03d53c7a78e470aa20c02f287f2254a1ec8750f4a01eaa1dd2cf271950e68dd83cb234e168ca1bc3b3286b17242f7537d8f4e4df42f744d1a6fa1e9a265c4d109954fb63f6857d103622329cfc071273d4f562ef83ad86da0eb2452c36d00e213541d748858c9a15f445288c511090eb61d983aca63314fc98c489b918a226a8ddd1bb27da4f52a19c5ad09461a5a9ead3d523711ec646187b0914f22dc4535431840616a420d9408a7ab4f541d993d8a85f4d44125542d81b60874125542b831e4f7c0e38293043a050ca0fc01b01b54ffe0a7915e849f063c12753eb807a021a455c64d0fda206c45553db81d24ffc85c80b9006a080c20d80a4a7b315bc278481391ae204c16f53d5a3764f549ec806f21e601ac834917f00a200648dc918f07ae177c9ed87a510ea1fac9e985d72722470a9ecd3d5237646b48cf93d927d646e48bf806721e6463c11080510bb2063c0e983ed283e072ca14c293284f0d7c16753f3a68a469a9ecd1bb27aa46b48bf85d920d24f648c7806d21e601449e987e311861e749f9807aa7a7063c9e953d9a0d2457c8dc93d9235a45fc028807b0bb20d943d387a5103621d441d87eb073e04bc9ef54258cfa1b9a9f8c5d108b64d9a9ead3d520d246ec9f8942386da177c1ed83aca7ff063c07480e3217243cc044822100ba072c9d080c8a7fb1b2c9fe87eca7e346ec9f691ad27aa41a48dd919f284a508c8af91b922fe074c04381d30bb201940c793f101c60a4c8c790f304424ffc0e55423a84650961f691b8a847074c0438027007a00ec89490b901ea038c8c790f3284645fa9f8d3f12739508e2ec8065031e0d940448221274a1e343c48781103621d4462883b0fd61ecc1cf81cb02620312a10c36b0719507e2ec806527fd50769b3941b819250663da8836a82f144428584d6a82b0bcc11e541381c643ca127c1c7049e4d469a887e2a8230b9411e540f8b061b9a9fcc3e727f1500e1b580472805503626482a9028d502e15482cea8131834314539f8bbe)) (q (ReplayFast.packedGroup 6 0x43bc86c8417075643a42ec8509022a1f9496d83789e9f43a48949311106d1b2e22793530d951ec620b933a8d97017c22790b122f64a7404480c70f661ed496d88370af34cec2b99366818b08040068069028a0314456818509d246ba228c069018a22b41008041021a4b3445f444ba1e20ed487740c58402003403491bf028a0524149857902da00f401d8041004e043406290f721e2429c87790e9245220a40afc82522fd0316227844b08a246c47a790b7234a449c8be808906c648a40c7805d10521df43d880f901ee03140b0815f044e08b43655311909e11ba2bcd31104020434020857917694d4e02f91a7106e1ed406380cb01120884859457980d215e2988c08104014a76858841722f546fe03492eea3574b3c3c050b5a6a61e022bcd2ef09db46ac8d883c123490806034810d25de080404381d3231245e4876919d0bb20174110844f21690806034808700d24bbc08684ed01d204940eb85790402113c8dbd3c921e908068d890f122fa463485b85cd08a2017411093550112093c3f3888d065220040b8824b252608048d1c81d06a144863c085a3006e224496d87a489db01a4977810d118a4c9c8d1932301d24a7422791b122fa42dc9aa85cd0112209444684ed111e05b48da940d0b424c948db50b5838e1f9c3da80c9011203a485a45798af2448498891bf0aae1bcc27791c2a24345dc9b492fd22420a4c98251bfa71246fc87b5389875647048df9182a6d30eac1b290eb22ee42cc0c7912925fa0224018883b05264f3c3c6529da64e4c8c2bc83bb0756460c94e90bca6234da487890e9262244a29b4c4731096209499c9369236244a48c15369a6aa45f41d593578b964d9a9aac05d28a14d2e2e681c6a687213c23943af8bc60eba8d1d1a307764672993d0f7077643c2992c6f50bd94c8e8c683bb23254c7687b83c121dd4c4e2e5936726234d3c239530f80ba08840e393a101954bf689492f5a77a45fa966c56f0e3e13ba95bc44f253b088404485d9119515e687890b7011245f48c6822100ba15e406480ff0f6a05243f38293038548a620b9330a3570eec1da91aaa3870eac87a9191230247062ec82211187230c89451bf8b9617cc44788932672213c9b3846f00be10348538417083243bc87c91bd8b720e2a8ddc031263546e619e82ac8af34634878917d224e42dc0c7822100ba00c404480c90f661ed43f381c3038e0a4c2bc814901e64c6a8d9c8d721e2114c8d951218756448c86c9121235b469c2ec8221118543ee14986f091af113c22690fa919703249d081c6918b46bc1dd91c4918720eca1481c6917f46bc1da91a8916f0a4c0a348ab8c1a22aa456c5df075d22a62eb934a913314942ae4499a5561262446c05d274520ae2e6882a91171734988421b86d6086a444c05328a1221e02b93d290ff0dac9db487d80ca501243ac365275921c637a922890df0634987486d8e564c8a435c5452649068e0c681a2833b06340ce41a1831a06821bbc36306ed0de61b1837886ff0d8c1bf41cb831e072a0e1c18f03850e7e1b2839e838f063c0e341c5831e07123a6c72d0e991d4e39687528e9f1cb43a7474b8e5a1d2a413c72b25991cfe395873e87370d941cd43a186ca0e823a0c72b0e811d4639687508f9b209c3e647c1904e1f02421c87f10f9206e43f88428f7f21fc3df47f190361fc23c6c81b0f191ebe40d87ae8f4f206c3d3481590ea20523c4c8750f1120e643a88388c2322b43084841915a2102405c8bf101520f6465883c9007232c401483f919620fa429c8d710a5203646b880c900f22a440347ef91521fba3c3c8b70f0d213e45b884e8f5723143d548179186205a201c8c308051df6461877c8c232264308457d911a15f242dc88b0af92166444857c90af221c2be44fd90de13f242ac87109f9214e43584fc907b21b427e449190b6124240cc8550921205e4298490902b2164248480790ae1242201c83d08050b7e40c82de900b205c16f4803902a0b7a12dc80504b51fc6403825a8fdf200c12d41e58fe207923c3c7ef03c9001e3c380068f0b1e14003477d8efa001a3c4c789000d1e363c68006a34f1764032844f26cd467e2f183a8a31f017c9f8517f80ca4f7a159c36d05650a461b68290a2bf06549c4419f8b56067a894c06526d143ce2a59326a1730dac98e48b980e24bd2452c36b26251f8603887e0820f056c08346838e6e1a0a0f9c19703e5102e1b7840a837b06540de41bb832a06ea0dbc195036d06e60ca81b887130dac1c4438f86d60e3a30dc7390c350ebe1b683ae836b06540da418182b206023a4c7330e91225e18a929c87170dac1c5438786d60e1a439c5e511491fb61b592fc8fd314d495b43ab80be0194874421b88660e2a099c2f305da0ab2086c133235a043402f821a8267040c09983d9237104ce1b68103026601a41d584c72371086e9ab90f2842b0854172821a8f6f0f3c9764133a2be45fc8cf813323711e062d185ee8d9713f416f944b10e515ee2f292ec8267040ca0981032376018408688332386173414d918f27321fb440d889711724d0c85c86f523824ed48d386f30af61fa445487b70fca23143d587810d9644a401e8281277e1aa4079874302664f6c8de50b9a6aa17b48dd46cb8206063c07a80e9237e42e22bdc10323760d8c2bd91a70d964ed49fb53438206) (q (ReplayFast.packedGroup 6 0x4f4c88f8067038e088c93f92f9112246d4458926b233e0394939519f877617ba8bdd17b21ae49ec8cf91c3010e0ecc1ec83e507da49ac8e69256a387435c9088041007e495c8e7821503fa470a8cfd21100a201ac033926b23d64adc88f439da1ae49ec8cf839d24ae472c1d983d907d60fb49359273239b49f42e5884ca397435c93d919f073a495c90893a9007e473c10a81fd22f6470e232841708822dca8cfd23924f648440e681d3239e49f48f585a503fa17348db87d90fba4be4412880111224d5488f80e524e617bc12583b30776088c935927f098e467a8e0d3b926cd46ee99d92cf0bdd46de01981fd266946d693d85a30b42495c9da928089fb218427e51ad8b7e06ea8d5c24b26b217ca8d3c57f25d9469601f8086a3430c6c95c519d815e11028c3c5b50371460e97c88910bdd45f62279312a2f703bc939517980ca17641ad424f80ba08842e6824ea2bb10cc93950f7a4e6495c2d9821aa1eb17040dd50f185da085a877c5c10371235e03594228a0701ac97844478b9a235a220c4410a06111a461c5d900ca088c22688c2a1d318dc33850ad8b4650ec15950a78b960eec9b388372672213c447915c909b46ac159483584d2047a3dac16d031115e601a84170af11c3e2ae883d10f115e6237884d10964b6c99c85788acf017c8c78225283513b612e828687b707bc2cd439b912217aa079c2250c99023e30c808f03e5032e96785ea818b032c874810d018a0e6c87885d9076643d41f683e521ee03cc877439b87660f6c1e790f721de1734079c78111224b6c15980e9214d032e06283b3021a159c227805f019646041f683e52306172c9b38837109e03a494e846e8197159c02f80c5076604348d3883b2852176407982210396113c41b87b5019604ac2b3805f018a0ecc08691a7107650a42ec80f30442113c41b87b50192022438790ac81e7159c08680c5076603cc8ac839b07ce462c07491a7106a063c02f844f06ca4d4c8598089006a049c98d439b818a0ecc2b3810d234e20eca1488370f6a176402f844f07220e6c11080cb03961c3c09584ec873703141d98567021a017c227919107ca03a41cd50b5881a0e3a858c35f230903ce8d38835031e017c227836500d203a49a990b302da02249c08145224603cc8dd470fa2f2032a2b3c0c507660434387917d07b601ac1e78567230603a48bd929d216211bc45f82b28e1f0314086870f216a0fb48d750ed8b52022401a8203014a4b8c99d50b5a31a0ecc8d891cb26aa2094447878121691c3e02e83d907b603a485d91c5232243b438751858aae06228bcc16d116e072a876d1af00d643b28b0c415266142d68b083d9216945868d783cf2351455e2cf85eaa1ff16e41c750fd80d24e0287cc5e325cd43b622992e70bc64722870c05d235942d61f291a49e9f1c2ca0548d7a16a4d522fac8250be922b633e86ff0719219e299843c8acf114c97385e323090e6e8c9918b10ce42ca159c03524510316159810d018a4af41cd90f121d63d3c46b85db21fa03a485388ad21da43d439284ef27f219742b390f9042a111c1018c289e9f0e6c06292bd21e20acc08680e9214e3d3c456c40d082e4364877439b818a0acc086839b115a113c5da50b78b5a1e92856c0e9215922b606292bd259a46ba1cdc1d30736113c8bc805f238246221cdc1d3257a4672062c2b3018a0e6c87090e921ee01842e688ad1772112c09781850a1243d427788250de617d2456c39b236e075a446c12f073d0e6e15980c5021a4c441cd84ed01d22ed422791b122fa463485b85cd01122ee4096888c87374c4415980c5021a0e6c22791b122fa46342e69355104a223c3c085ef234a16848da93b5235d0e6e276805b03ae020407488ad21fe0e6c41b9339109e223c8ab91832162172c9c4917b22bb11bc2f7840d2759455e97e812b26a543fe02d84b7238643fc8c191870b961c449b384ef106e155c9a150ffa5fa04c49a948ada36245f48c690b70e1f173404488c489db4574227915688972ee40968ac88743168c41542b389da43a406284ed21c222b4086806105664af4878844b0bb216cc86c840d22c24684392870f09de4fe487f85570bb612dc46b83a1269e11c28d0c4ed21d9458606284ed21c2043445682b321fb074c87642b3a64e43dc98e82b30b9a4ed487f90fd05361bd42d093b127311e163c280c8a1b3010485ec5b3071513b627692cd115913b6988810d2342472c08688ad09da4ed48b080c521b2016c07490bd2646022411088c5038e113c41291b1111e16842f686f32789472e2e685d9236146868be83bb230545868e683bb236942f685e83bb216d231611088ca915b43d408688ad018a468498888c522c216cc0e9805b01d2464485d80890e1e46bc22791812396176411084b7019250641d0470f8bba1c3c30553ad8b3a0e2a8abd15700ba45748e09158a74b17743809424a747128c6d5538d8ae64cea3c2c7b50f094e2601a85cb24524f041cf4867806a48a42e58866917f213c41648ad917e01ac45691a9078247122fac88f0be717d42b985f2a6d3223c2f5531180d64bba95ec06b115946fe2aa8180a2c7101c04b51279e9a3d4428d50d9a2c60eec8ae46cb867a4af2228c2f3056908063c487ea818b04340348201001a009c020803b007a11440a2814902da0a4c06286cb214e) (ReplayFast.packedGroup 6 0xe74852837b22f508ee91c839d214a0dec8aa81c924fa16d407985db017608b40ca9045208200340dd827504fe09e48e1802300360414341859b0c320bfc11d817f01b542de0bb814ca087128c85b437b839249f402493532471072691c80bb23d61764116839d214a015c0e491b504fa45d48aa92cd28560e74852802b23d6015c141d43d0fd5072605d91eb0bb20e748528057208607248ba828322aa4b3493d915d250216fc38e81bb059a013414992570a12168c1bd515da2ea47ac2ec839d214a015c82185a122ba06ec026939d24ae0a4c1bd8508a2bb17642e09257223f128c8904283845a065405d804901fe0a0c0dd81b50b0a00949b5808d042d07261ce90a523d6015c0a7915500920722116c39d214a02ec8f58057001201bc036926b22ea08b493e83bf247246d40e4c1bb0b3a0724379944e8fe717041ee821a845b02ec0369175001216d48da81ba81771fcc1ce90a5223e014c1169257005e01ec3ce882523d6457491c87f3073a429488f8053045a495c017807b0f3e4be405d91eb0ae6173493e9379106a473a8aed3d324211fce1169257073a429407983c524fa0f0ca1d422d817647ac1ce90a5223e014c82193b721ae49ec9eb927d27de473c016822700f60ecc1e3915d2171089e2d2802d0b9a014c3cf879d25f2209443781a111124d2c28482550616089c11688130fe608229f7d1eb0176012c93d93b721ae447c2e09405281a5084219926b076649cc8709210a76f4edc93e80bb0096512c94d92810b4247ac2e6839d214a447ca1085c1239e51443f293eea8a30e74852802925f220d2a25c3b323d60e74852911f276e49f42e687250f3a20949f7c88724214ede9db80baa397012ca1040bba2aa02ec93d4811a5ee068205dc39d214a053c05d44598b824fba05dd11f239649f41ce90a50056014c8f5944b00f61e74412934b031e1734284822d017649ac07985e322ea01c426392e6817700ac029807b0f3a4ce43cf8365269a0e7c22c80bb263603d407c80f7053e204425d544b873a429407983c7077e49cc93585e30fc2470a8e5c39d214a00ac8f5911f00a603cc8e5926b0bb248449e987eb275601eca24c3bd28771994939542586960b2aa11c7eb076650f29bcc04926a520d641a81a0850701241419378a83301242df82850375504e0238388a81b0f2ca10540b8b4a46daa02c5c1009a0e3aa01c81f06a14ffe400824aa7f3172c1df802d27ef16949e053c58c3207ca93fc5a50b8e460c8db47258052014c03d40f381e61e74412927f073a42948f5805706b64842079c39d214a4eb4392839d214a03cc9e253f1805201ea9f7c04d28414f069be807a8e4b1c949e091748e4b1c9493e839d214a0f1c93983bf24d622e493d53c187661c9493e839d214a0f1c93983bf24d649ec1e29257208a41040a791550ada42e42748427085e130626184c10a3503ce392927d073a429407983b3078e0f149399257008e10cc1c450b5881a4cea2bac39d00f64292079d3c1073a429406f911f00a601ec06f911f216a49ac93f872524fa171c3ce93ab1146225490887810bde495c2ba859d01e64f742299272a59b0e74852814f25994f7e117934aa78349fc85a926b073a42940179257005a473c2e093dd24e64f0422980df223d4f761e4821aa7831c9493e8027073a429401691cf005e495c015915527824a042d090b524d649fc2e385ef1126213c237840d0fda4f6e1e5927aa79f03fc9e3c27d02354f062e08285071e02bc0de50b5a4fe1c9493e85c7073a429402c93c726ce4d3441b8027005a00bc42791cf24ae4f042e09273216a11ba9e3c45b089a447c0709272a7830e74852802d005e473c92b85c108660e3a8e0c5c7089a47029dfc56d09d14af62d983df04351c96392839d214a4af493593c1077a4efa9e0d27f257a49ac2e8839d214a016490893c124ae16cc8f582231186071c93987eb07be4eac10d93c580f600a486b53c380964a6a10dc04704354f0693f92bd24d617441ce90a50e4a00bc9a6844d277f039c93953b98f4a4cec293848b0846210442a52bd873a429495e93ad80ae47aa95ed2bd0e4a0f4c939806f073a42949dc93ad005e22d492b53b9873a42941e193b8a75b484493f839d214a01ec3ce882523d60d6e2e9835aa1ef0ad41654725a42249fc1ce90a5223e1c94412932723d51c9691c9359073a4294908805324fe1e743d4807b21ee435c044872522aa472c93585d108b623148f54725a1ee435c1d9839d214a4eb492b83c324e649ec39293bd8ada13c29d6d3590b66012c9a9838b239e10340fe80a4a1ef43dc93591cb22aa4eb49dcd257276f4f5c93d53ad873a42941e180ed24e54d661ce90a5004e00b401591cf22aa4d4e0e785b5268709f40dd53278ba6221a1e9c5df07a54ade2e98029256d1ec62d787b0a39b174401491cca647101430d531d84ba0aba989c5ad09464bf63d288310f4e01ea87bc39d214a43dc1dc804724ad4b8e2d99420a59b05dc8ba52bda396455295bc22f253b01ec9af81c6a45317448e6c44d26990f4e1e98290a3970e74852814f22ea4e7c93d51c3829e45d28dac39d214a053c91c827d22a943de1ce90a507660ef41dc90f6a2f7053c8aa439d81d245ec042917b247247ac908839d22ea01840e9927d0b9a07348e790d7006607f443787d9104a)))) (q (q (ReplayFast.packedGroup 6 0x532e2ec87eb112a4d548cf8ee501ca403aa64c36b1fc60db47fd83b70bd23e0c03280351cea077413e827f00f63c3481e879f25b6410aa63c05900f5460e8c1886e92c712144b154c59d6a3ac42cf82e705f2085c74a815b05de0574748823f0446530c0ff8e8d032a4c0c0128e9d06da3a8403283b71055530e0ad815d12a6254401254c183fe3a320b7c12d02dd06de13f81b6a97f028c0b441af8c0e07640ca8025035e166aa5ec62b0c5e166aa5dc37106da13628b3c4690a42028c0b49167290152e629192b30e81203e4078820a96f1ce430b851aa96b14949ac54b3826e04f401254b18a7e1cb4292883c89bb13c426e54af83da090aa56c36b06de10f2a40c521290152ae34e86a30b3552a629f9239262e1572a53c53b0a7e366aa52c58b0afe1aaa91cc3312471528e424855ca94321242af549f8a22142c26d549d82e6526e3e7855ca133491c84c83b924b551261da83c320fd091624584a884130c14124820884830914176824090db1484a24886c8413078c10454998c6610f2a4bc48b10a55256099823ea9271a343478db4a92318f419d823ea91f148c413548d892a041a439c873055951f6a3e88cca9170cdc2a68750a89f16ec0dc426f8212513a0fbc1f704dd22f645e8896a4fb1bdc93e874ea91302d43ea47fb8ff608d2a43c5bb036d1fee3eb87faa90b1d5415652398a7e48e2a41c52d10d94b2e34892caa9030ff4211547f8d620ad2a3ec861095151ee3c4885aa8f318c4316859aa8ab1514a2a547786561d3aa3ac8d3253151ce18786910e7d21a643484ba91ab122c35b84a911aa1d3aa38c0ab014e0092a37c25d051551b62858442a8d716e4a1046f98d6217a437c52afa55e1cfaa34c6b1024a0ac2a33c54d24ad47ae29486f723d61cfa1a7c34f25421d02a32c5110885518e40d841ca8c30ff420e52cb861e4b2c39f545f8cae0d1411f545da51a1d42a2dc0d3047951663e68862a8af1e6446054558d6e1d3aa29c3150a6218743a05451834a0a22a27c6850515512e1fe8460a8932344a1ec8430ab150ee0e691a4a85718dca0fc0af042d4fbe14086a8a7b71e542305291866e4a443a753ad8c921d429acc11302cd4b2e9658270a6a70a3c989c2f3042505ae04c816aa5ef14a4345873ea59b152492b52998d16225a93ec79311b549ee364874ea4d704bc14f5257866248e635c874ea423035412151eb8f2623328b3c8410f9121a643488dea14b1794983506d8d621d3a40dc81b11a1418e205851aa0c31f143dd5041809646f25cbc049036915d609286b1055d0e762da81b686f701c4977422d845a0dec032806320c10dee116906d00c2418a116c05500ae01648b341c98b5e46da0bfc5b501e700fc0dc40bba4222e5c05d839d214a08b41bd925700f61e84400825103fa410205dc0f3017615d430c926b02fe072491c91eb0bb248441168b9724ae0dec1ce90a50696181403d879f0f3a4be4412917f038e0a4c12492f703392e5e0e48b9702fd49ce0369298a4af07249ac9238a39f03fc9814575839215d41f1927aa1af17640e34575a4220e74852837b0766495c0178575239e16bc8da9041a082435a8dad35d236d15d60e4857502fd45d610e829322ab12b40a64b97a39e15d60e7923886f70e749d690a483930e7485293ad06f649ac2ba915501e6178c05d806f039115d61ce90a506f649ac2ba8b9721ae00a493e80f30bc602ec03783ad00f64eac44a85f2972f03cc05d861926262e5c8e78049032a0db405d806f011a009407f917501e649f42f183ad073a429401785a3236a4eac44a92728aeb1bcc91c8b97239e012493e837b24d603cc2f180bb00de0eb41ce90a504fa47ac90885cd26a6223c4498895104a20049d5850905260b2c1a58575005e4b329a9d27d23d617341bd935324d54ede017807aa6a749f407985e3017601bc1d686190f024c4e9ed9256a59b495c8af81f504a149ce93e80f30bc602ec03783ad0be217348f5437b873a4294939802b22aa2e5c1bd91cea4e70e74852927d077e172c2ba879d104a4ce4939839ea5031bcc2f9414d82ee01b4a0f814ca4e712b494092cd22ea02ec8f5917f0526051c9829272a59b04bc8bf91eaa50302ec03691eb22ea04bc8bf5273a59a45528e1c02d26ba502a8dac39d214a45ee02a807a972f0e740cd81d902fd20162e6805726962014284417f82fe4842402c255065a08d43fc880482ff08b41ce90a501e602ec8f5805702fe473c016807b0f3e4be45cb86192082435c8db940b0b5e49f41e69256a2bb1734822c5a50bdd2e5e5cb926aa083037c05d4b9781e62e5c331927c972f05fc8e791eb073a429402b93f8845b02ec079839d214a0ecc30c926b077e08b493e461980de22c2116c0f3073a5124852417f81e60e74852822d02fe0ecc458926b077e0ef4a1d927c82ff05fc8aa837ba47208ee13e811e82ff08b40bf926b01e6178c0e4d2e7073a429493d84c7238505fe11680bb23d60e7485290452082072493e85b506f645540159239047618648ba8b9704ea09fc13c928122ba06e48bd904324ae0dac9b582ff02fe0a9c0a1517b873a42942ec8057017620a4412933922fe0e7c14984ad259a05328aec39d214a00ac02b804d2626495a5cbc37b22aa072493e85b50376013402290d724ae03cc33292730882105c0898b968c33) (ReplayFast.packedGroup 6 0x3ddc9e8c0570b9a5332974c0b50406056456c807502ba537c61493d107f215bc61992e901b61494a4e8657066e30e2a6fc3b3078e18647fb53d1809601346148c3129be4f445b954df822a3bf2a6ec5190a0e110c876820300ea02dc0d782e705f2085c0ac839129ba2b6407880b529be0ef461483f70ade30c4619852b0a825274199833717d2195c61c54df80b20e4403a815b02ba402c9fc83bf021a30a498183f2a9bb016420c8e3f201601349fc810ca9af042c3be54c780b24ffe02b8f72a1db198c05b489f894630c224ec41b21d902de17c82ef047e02da126c89f25f64cea045c52b016a0874052824d185e022c19483070a9605cc3e887c5107a12740b34fff894609b46004925924a01340208e50924b398401f8f4887bf4ffc3ee40b7835e0b9c17c821707be23c405b89251ffe39449a88f3aa98b1504a4e54c181ce39127ffcfff05ce0be410b81af07be02dc30688f10b56067c3ee889d0c5210644008f110496088c76380e71eed3ffe49282e705f2085c0d783df016e23c40138e8d1c8216ac99a87d9104a3a4402b835a9e6b3a1c0a78e8a924b0b9c17c8217035e0f7c05b88f1124a3a342d580410c1a009c99a87dd113a20043148e3f01ca3c4474249258a0e14640d78041088a0b9c17c821707be02dc30688f1124a16ac0cf87dd113a2004a1886291c7e3c440728ed09e230894125492580823d2420d88a781022dca05bc8f11ebe229c0c68eb5004e14642838159033e24945b78ac50fba1f7c3d680b71e22012c2228fe708362dca05bceb5016e039c7738089017a042c3c440b79d6a146428380b6914f16ac75a80270a32141c0cf87dd0fbe1eb497d88a70082012c73c8f111e6a02de2219013083202da79ac15b02b2053c7e590231e6a15b40a182bd031102de28c850f0a0e14540ae815917d22b6405280b701b64c02453ceb5004e14642838159088a3f9c20d8be915b24cec1bf88a71cf200f408a8f10914f146428785070a2a0ee41e183c5014a3ffc809902f016e0f4c98043df835e0b9c17c82170a32056c283815d2606012422283df1fce3ad4788841b04062dcc0d5884782262ff21efc5070a3205740ad9303088a06bc024803f05ce0be410b860d108e0f7c0ae81590406229c20d94c117d1229e1018f6f04462dba423c049007e05740ad9303004e06ac4238203114e39847b793518446174c02b824b26a2071a453c203083616a4a188be917fa227c11192fb06fe046477748478c1a012401f83df9c823a1c748815d02b2088c2e98057038e1f9c453864d1d52036c742845b08a63a840a78ea511723a2a0d7c2e705f2085c0ad82ef02ba06bc1ef81952606211ca63802506da535ca6e82031d6a3a747508e91298a08fc1118ead03a2181c72083b9132953762838519088a0be41778eb1207208fc7c1822301462662a6dc05929b301ec2688780a9af0b9c17c821707be531c0d782ef047e530c0ae81592983036ca6a48f1a9ae530475843df87be06bc17382f9042e0bbc11f94c929aa530ca6b88f11d61535e0fe82031eb55356a6a822504423e1aa6ac5190a1e141c28a8ec729a7088c98054c982ba056406d43df835e0b9c17c821705de05740ac8fab1d2a3ebc79f8207047e3da4a61822f01b63b2a0d7c2e705f2085c28c815b0a0e05740ac81af1f563a54a638f3f040e0f7c222836b004a163c4778f69124653240cf8f9b0fb217640328825038e087406d896b01863b2a1efcf3f040e056c0ae92f30832106c7cf8f9706d600942c3838b07c20f7c0ec8922a98f3a547d582e705f2085c28c815b0a0e05740ca9303108e00942228f9706da106c2d480351f36534c514933b010a20c472c87a7298d534e1db83b91f4e074472c54d19ede088476848f19d223a14746822103fe530a423c15b02ba23c20d7c84705ce0be410b851902b6141c0ae81af03fe080c7468195260600942228e9d06da161475081b90cce38fc75283b51452533e042860707e553360ae815901b6087494e48f1837206542c28024835f0b9c17c8217108e06bc2838519088a23c497980e71c7d532e1948350a5e7056c0ae896712d2009271fce3f0832105474e4e3f9d4a106c7eb48f185f2056c177815d02b208f4a6188f1004a25ac4778e3f12cd23c60ac896d12d223c471fc0c31da2106c74241af85ce0be410b815b02ba0dac0128e3f1246021449185950b1e16640ad815d035d38fe0ae815b06d600942c385190a0e0e2c3338442908f0b9c17c82170a32056c283815d1d623e0c4238025032a161c2c78f5b03fa248c9798fe329923feca65838b088638fc3f292f92816199481554cb8b2a163c2cc815b02ba02140d754c9a5da4f461e783cd03b14bce17382f9042e3e0c0ca8f5b1d6207f4491858f0a32141c1b981c9088a1f644b38825082e403c71f8ffb25da4bcc04281d89c7f05740ac85d900ca38fa423c2e705f2085c7c18eb10c7a05740ac836b06da3f8c7fd80350bb201944238f5b03fa16bc99a93d10fb1211e7c1836d1ff601942ec836b1fc600d42c2815d02b206e40de88472056074473a83b900f61e749e8c8251c7f4f4c4a9c1c727a23b92423cf8306da3fec03285d906d63f8c01a8e3f05f20bbc1db85a32992532c97d88390f4a4cec1599367073e149c208848b0a8620f44238461016a088411e80a312a5)) (q (ReplayFast.packedGroup 6 0x223c44a92f9104a4eac99a81a1040a07e4a359345079639647cd91cd0e4a201244fc58707665082423c56f06be062238ccf9f1d2a3e5c307c3c1109916267cf808b1f4e3a5428c850706d60db47cb843f1f360f0420b8a2907e60acc416884f082e0f04071846f089e3b2a246c66b000911561f3942087a7056c0ae9406835f08fc06d41a3822a36aa05bc5890c75022e334800585ce0be410b81af01163eac74a80b71f2e3e8c0268f3f040e012c77980411cb2009c0cf87dd0fbe1eb49d583d31f4e068c7cf8419078e0294002807a83473e9c79f819f0fbe4eac72c83dd08aa068c7cd8059077e01ea0d1c7e1034511567d38f3f033e4be444887d9104a081c2d58e590a1e0bbc2e28455077e3e6c24685e51ed207647db875700ae14245be86b90bd9115679f8207088b07645b843d3809a3cfc7d58e95033e1f64412804b1de6010472c815907a63e6c7b4917f029e0a4c9ce8f1e87a74e7c0d1c14f1e3d02de0458e951f5606bc2d4841b016e081c79f8fa3007e396401381a3267620a441280491de600fc72c815b02b2053c78f939d028a0a4c2638f6922fe3e6a0d1c3b3078a0ee40d18fa6816f141c28c8373088a022c74a8fab083606bc17382f9042e02dc0248f9307a63bcc13f884687a73bcc44f8fb2816f141c28c8373088a022c74a8fab083616a40d782e705f2085c05b804f1f26047c1408c310e923ecc61b868b186a1c8c7d141a3a5e23e6a05bcf3f004e00f4779811303461f7c97d811506fd022e0d782e705f2085c28c850701163ac405b84451fc60f4c73a803f11e211540418ffb0c1e3b94072900f082e0ed4614460f81de3fec80783b5089e30aa22ac08b035e0f4c73a8455010622c222ac08b035e0f4c73a803f1eb623c405b8fe31d62009c81c81c908aa1f74400860f20560f048078f1101ca3b92307c08b035e0f4c73a803f1eb602dc7f18eb1004e4f5422ac1c90fbe4bec3d880ef201d0f4e04581af016e3f8c758802707a63d6c024845520560f1430793d11f05183e04581af016e3f8c0138eb107a63d6c024845520560f1477287250f3a20949aa8f82891b0f4445844559fc611541d983b925e23fea22acfe307a63d6c786848d0f3e1e7496d8825208640f422a860f1ff63e0c0ae81590bb2221c4a9460f8b6a177c80f871907ae182c0e78fc6891b053c03d901f1e6601649cf8ffa87a707243ef93ab091a40ac1e98ffb00b20ee403d448d83921f7c9d583c500f6115602b8f8287a707243ef92fb27564f5439287b11dca0f4c80740b79d62009c0268041009623c47ad8e751e1a02dc22a901f029e3ccc246902b10de1f64412815b02b24e740a28293098e3fec8bf8f82891b009c0a78f3302b24e7c7fd805900f60ef4807939d052615b47c1818922fe0d2c3f3880104a11156758879f25f24cd4a05859d2056146428383870cde110a05bc0411cea01347ad8027016e1e7c97c940b20560f8c80f40b7876601ec02c901f07963fea045c1af05ce0be410b80b721da022c22a8507008200f428c84451ffe080c246841b18620454782448d80823f6a22ac08b21da39b2201c0890149022e17382f9042e06bc05b90ed1ffe080c01385190a0e229c20184431cd21064078808b124a398422a8c290c3239941dd86631ce111562d583e3079639c473285cb233e4bfc0cf408b840610640ac8ad91c6e05742d4845507664cec41687ad1002036c0458c3088ab30a430c83b51cc9100e87682e705f2085c0d780b7114e38dc7ff8203004e1464283815908ca38fc1b983630b52106c222896515b215b40738c331c8a1504292855b0112127443b80a507661ea43d688b1105a39941bf92e90efa1234429860f08aa100a71fc2e705f2085c0d780b721da229c7ff8027124a39840c6804b033e0f744588e6506ca4ba40738e45011238fa974c05f298138fea6b8e48914f3ffc28c8507008211140778041040638fc4534fff804e3904020803f007a3a744788e8d25d23ab42ed8fff1d520fb49d381d31d313ffe7438e8d1d3a0b9c17a8eb9051e3ffa974c5a910de1f7c97c92fb112245847528ea907d622c475083b7287143b605b81af21da4ba475085e3293a3ab4a7094e726f953862f1802702b6057498194e10bc6539e97683d11d51538674e83c50b3e3a948b092db112217bc2e492e71d52131475e549d816e43b49748ea10bc64bb41eb8ea8a6fb43b403a81af004e23c474685ab293a4df2974d0ed016e06bc01392e91d0a538c75694e1077a199475254e1804e016403d879d104a3a442ec93d2a5d3009c0738ea5077a4ba29bec8f1266a3a32974c0591d221764a6650ed816e06bc01390ed25d2538402c937d29c63b84a64821d1efe17640e394cd0fca0ee497c8fdf033e01347ab54e380b2167c1df85cb27814df602c8365004e02249be94e31fbe01340258f571e1206340cf94d7a9ae1f62a71c3b909394df62cf83bf0b964df439254e1804e53841018ff729c61f943ff824b043a532476a94e5a6aa3dcaa71c59f0a32056c28785070a2a057496d92f9033e449c9818fd308360f1499d54e18bc6121497654dd9fbe4f447b752e9a1da080c03a81af25d2106471f900b009a0434a05949d8fba2004125821d299203c2974d4dd0a32141c22190ed00ea02dc0d7802705ce0be410b80f125d2402c7f786190766) (q (ReplayFast.packedGroup 6 0x33923d0c71900b20ef4014807b236a1e7c2b987ab08063b84a668f7e8e3301641de802902b605740ac84171fbe4c0c7ab81fd00f646d43d0857310024d34227942d1dc1123624693d5000a123432e87191caa0eb4720848d009e0be40ad82e705de057411f8e7904461ec498183cd042239440fe8be68f6339a472085190a0e10fc7308417170e181c6484719809e123438c8e9100ae38fc45a8ee500f61e74412835b0f623ad245ace3f0e323a4402b804f091a056c0ae9303079a22d471d8eb51e0b01ec9af835a9c7f1c641d68ea5091a0f0c74e8ea927ae4e7c79a4719891a4f5438c48b5875a0eba3d8c65d00091c6602783ad091a001438c865d00521ec402b807b0f3a20941ad93e120451ec63d8815d02b60db40ca802500923bbc0a78f1b273e3dea3d8c029116a3ddc7b78f3b03924b543d848b58052015c03d879f0f3a4be4412835b1ebe07247f34719916a12361c883ad0346013c0ad815d1d5a39c48058f7f0052015c246902f0e323f7c9818f5701e2537c8da857329991c6602b8029082e0f0c03d879f0f3a4b6c412933b0ae6221c0e387191dc1123602b802902b60574111835b0fce1fac40093ab049601ec0fe83c31eae4c0c7ef43ad8346013c71f848d1d5a40bc7388f051e223dfc02b835b0fca1fac97c93ab100a3b841d683d3009601247ef81c91ead0eb61d687249e23068c246804f1d5a38fc81782f902b60b9c177815d100a090c77082251e224c0c1088f5703fa07645b74f11809e068c2468e711e0a38fc4028ead1dc240bc7848fdf1efe0d8c04480530052063c1ad87e520364c6c45c80f51e5d3c160d1848d1e0a3fda786c15b00924f1a782c1a3091a39c471f902f1d5a013c7828fdf0772159c0738ee09e0b00142dc843120360f741c34ef39d223e1c7b985671d8d3b96014802f1d393ac67af8f4d0ba24d32746d32f014938fe33080049c7700b40148e8c96fb20944438ee0834700145be8661034538de73283b71cc1068e5be81a3076638dc73483bb075e399271bc1a316fa0ecc1e383bf075e3fba5bec1a302b605744a98b7d260630ae61583c5078e3f5a615ce69078239825bec9530346013c0ac8b7d1c8239440fe940b0fba39b44008251069615bc0c44b7d878e3a94809810d03fa502c3ee88010496088c7bb4ad99fa61f862dc87e0900b0be4177815d02b206ba38cc21d29910ebe30c80f08347013c402800512a60ebc01481a30e322b642e5805911e24d34086844f1d86533479d4ad98a32143c2838515224e4ffc8e148359fa623c47a44719805217a428c815b0a0e0574981843f07e61c647e98fd70b964d3422794dd1da11c6601487191fde172ca6d4719832a056c0ae8417109a28a45d985cb004a06ac0248ce502263bf20d1c805000a013c4a983af0bd214640ad850702ba0db438c9007106a3d4c0ca9303004a3f6c21f83f90092105c0d18f04906b470c02b8f7a8e3300140278805075e056438c88350ade06241af8f44906b254c002804f100a0ebc32f836d02b605740ca9303004a012441a89659df21bbc0a78f24906b0db441a889125b62594159814f0dde3caa41ad44d0f0217142e48835209125960ad815d032a4c0c01280491e020acc77c471983fa502c8e187dd00a60154400824b043a1bbca648ec0875f3aa44b28b7d1d1a16940168ad92756225461585ef1d3a171c2e483cb1d6a1c6426283ae9857513432f8eb495b301ec02a8ad896fb25941b6815b02ba065401280491d0e053c56cc6ef1d1525960ad815d1d4224942e5805926063a7401794d892a719b400249259d1a3a84478c05927f12016002866d100a398472081591cd20acc20b882d109e39748588474914f039c734489f80ca20aa2b3c08908b6159a41ac4c525cd2016720804f000a056c0ae93031ca249fc32f8e788e333af47b291c300ae3e3a0fcc059073d058607783ee811716e4102404f81163e9c0b081f9000a013c1d987191cb20f141e38f971f3e1f8621883868e3301047cb83c101de3e7a377c15b02b2131c0a2404f81163e9c0b086ef004e3a540278041007e00f40778f971e7e3bcc7cf82b310621e3c08981a0809f022c7d381610dde07e40138fa31cb21c6403d804f1f251bbe2d185a51f2e013479f404f8f3e4be496d80270fc23edc38886ef1f2e013c0248ef320863ecc33e827f0d55013e0138f3f106a013a377c027009a012c79f8ef3034209a413686ef1f651f869d5889528691c6602b8f6883f305840138fa301163a54002859d0afe16e42dd85b71f2e07e40278fa71cb20f1479f87190fbe20d238cd3ab25f61ec47cf807b00b201547cd87e11e3d07e67d98f3f1f2e0b9c17a803d1de60a3c251826d01022e620b0cfa302b6057444f80250b0a3e8c0fc808b1f4e00142c48f9702ba056c44f80250e323a544028fb306da3e6c1db85cb06da3e6c7d180ef1cb2016401a846502b215b44538ef30946410c4878a7d105220c40b085410ab64ce43d38877073e1c94949816e914f056c08e489f800a07e42c48f9701163e9c74a82f905ce0654108889f078a03bc72c489f832a03bc0ec89311246028c23c8934900b4fa438e8f928e33056c0ae8597270516262dc83dd040b10c41c541f981163e9c71d8e95000a056c0ae8f9f0b1200940ca85871e7e3da401985a50b9a1c6444f85ef1122) (ReplayFast.packedGroup 6 0x249475891269e1b2dbc5c2848308f20c445c69167170d249671d899b26c612340288159124a470c0fe89271dc13ac6761918f1ebd390671d8b751d6207f4492499b9c823e6c7658fa71f5e171c22d934c874301d47fd41af8cc23d92087c48d00ea01bc0788075091a0e840ec82ef00de0be411e805100123d94330808b021e3dfc79d8f691d2206bc7b7408b8792022a087c48d00a2043c7d7902f1ebe3ad47f381af878a470a087ce3b26c61234028899b0fd64eac03d900f045e2dbc773810f078a06ba773cfa7078a3e5a4cdc5d306b6071c1e9c22f1d950e86246806f00e2014400480751eca266c0ee8fff0cc23c941d08faf1f2e3da47658fa71d2a0f1495b43a19e1a0f4c7738ee11d8e0e8476843d387a61e749d58825112a3cbc4449327205d3cbe7bf8f87289a3dba792c3c908613c367b283b308623cbc1e28f251e1a053c77c500f9dc20f147684fff80ea123403780f09e5f3cbc786814f1e110f4e03d872507a5266e24680091eca16ec0dc806f00ea266c078443188621fb27fdcf650cc203c27e3c0451f8d3f8e37182b48f171e2ca194fc78b76083c0dc4fb780fe00127d9c0dd0919001607780e900093eae01e811c9f270a0c4434f8387724d9a7b2cfc7203e211e0ac88469eb716bc01c8f53a6ba4cd27a7c09900ea03c2465c22f0ba6114c4654f45878e17349fb4f358a9a05ca799c06f299122fe45f933a9e57167c2f74f11985653647eb4e9d8a620c543a04e7d9f3e11347cd4e75a1e6397694a83509c833e9c1df8f9a9c7f0f147ed4ac9976a2e140618ac899cb3b841dd8ed496e714c43a04ac5889e2e22520c115194928961dd917c933b1534a33928f2651266e17382f90cda085a492c9251d59229e1108b6e90ff00a4a71484d877a473225bc48d1cb212dc42680511cea390410186631caa39643d58e78909b19a425b47ab844650bc1ad44b7891a1eac722806f1cca39542ec806d1c9a390472c8051002e39c425b82231cf2229c73483bb10fa21347408e610bc2266c309887f1cfa16848cf888f104a4ce48bf839f1cba0a4c2568f4e933712343d58e4500de399473888a71cd20eec72c8e410a320be4173850702b2085c73a8443040610645b98c2903ba211c1fb48a78f56530225bce451caa3964738806f1cca17640368051002e00240e387e50fce209496d8801111e266473a80d3096e266c45385d9233e230c15985a11cf2398473e86130bc221fa4cdce65077638dc73485891cd912de7268e551cca143c17782f50a2a3a0415a84e1096e0a6c63b49998406092a4cbc7ed12a710c410b4927958a030c5ba47b78822214a3d8c0b501e11eae73680b501e205642b6818906be39723d0c6d109ad0f4e0ad802b1c764f1c74341c9807216bc1e981c887c3136c98842058b7201041f08204891b254c00243d3a5aa4cea1d6c3bb07823f4a1d5c3df281506be75681fd1ead068e08c81a0821f1eac74e4005891a0012027c5190a1e141c28a8ea103fa449a002c3ab05ce0be43d082110346043c02780050f6206bca6a865d0e3200cc0fe88c528161f743ef87ad25f60eb415994d0875b16e402083ad010a0e2c20684031daa01041e987b6918b3b841108f7e8e333cec1108ec2835f013c3d882ef05f208f41d582e70f42084408781af0b1e25440fe80a31e9a265c3db9336835f068c17782f9047a0eac087851902b6141c0ae88b5087e06bc38c8024916b056c0ae836b008200923d8c2ef05f208f41d581a3021e013c7508e911d0a08841b6815b02ba1c641e98025118a4bb238cc5190a0e010421f808301022e245c28467170d0eae0d1810f009e0be40ad82ef02ba1c64246823d07563a44742844f04422e244cd808100490eae17782f9091a08f428c871905ce1e8410881a3021e013c00285070f62266421f88b5082e249c1d581fd010630a21d5cf3b07563b0c2ec844f01120884a0e492782b6057401292f3124e29024ccc2ef05f208f43d8815b02ba01040128999010a25844938a2a9333248c49c892783fa113c76148c5810a24a23d8c3b5116a01043d848b59e923b447b781fd089e08845f547b1876651aa38cc48d0e311eae0fe8f488e330be400285190a0e0dac21f81a3009e0bbc38c47a18346043c02780050a320be40ad82ef0a0e05740ca9303007e10fc01281af091a1c6611e87190f42535432e87ab1efe3b1c7b783bb089e017c2bc47ab8bb2088476883b5109a3b823d0c999133a105c2278ed08e333a44742844f04422672246c0e3021d06be1b6810f009e3a847e9841701c60db47b982f905de08f476a82211331068e087815b02ba068c7f7836d035e065401f8024835f3ddc752810f009e0be417382ef042204340fe80e3047a3b641108b6f0102530a0d1cf77021e068c752804f035e00121d6c15b02ba248c4938024835f1764032815d02b2036c76c8089118a116c32f901283470be417780e30479043e17c83ad05de05740ac810f035e03c2087c04f000a068c1d6848d0cba043a1bcc44d08dd043e28c815b0a0e05747568e7120163fdc01483bd06ca016438c87a103fa3d5c0ca9303087e0fcc7ef8a251452026c01280491e12043c3cf807a821f4b6c98d810f06f11e867568e7120163fdc38c83bd0a32056c283815d0f423d5c0ca9303087e0fcc6148a29004a01240d88f090226))))) (q (q (q (ReplayFast.packedGroup 6 0x2b22081c103009e39c407781031fee013c7388fa705f20bbc805800500ce0e84672823d118a113c03e8b8881173edc04543a180ce3dfc8708ee08117040c02784b70116013c141c0ed096d089e06f8e4481173d9404583f2835f00e42d79334821f0a6c639404f809e040e3348f6480ab037c11e404f80ea3d94027805507661e0c7738103077e0f1c1e28c2b1c7e211c7e9810f0012010c4b2410f9eca05740598f6f01c207d410785cd1da23d24443802d110621ba081c055009e3d941d987831fbe0f0c076900a80ab013c02a8fa702063f7c0178f7f044e3fdc0d785d900ae01ec0878b7d0f3906be02a8f7f00ae013c0818fdf005e01d47b281af00f63d5c3cf85bb1f8e083c0de92db03ba09f413f8f09208640ca113c0551efe015c0278fa702063f7c0178f6502ba089c004806f035e3b8403d8f570f3e1e7410792db104a02cc9e9840d2719089e1b68055009e056c0ae82271eae06540228024844f013c02a8f7f00ae040c7ef802f00f61e7c97c92db0b5e06bc3d281a10086045c78441af82063f7c2d7802f02ba01ec7ad879f03ea4b6c85a80b282073d94045c5b9008e2b6202ac04f00ea3d940ae872f00aa022c013802f005a00ac42387db01660a0c107810281170154397804f1eca0e8404581af009e1cbc02a83a101163d940ad815d044e4c0c141810d20263e7c7bb85a5113d089e7b786ef00ae089c03d42838b724f72113cf9729aa22da045cf65108e02640ae800900a201bc0598283041e022c7a4807b1c7a3dbc1138ed087430154397804f1eca05741b983a1001201440378283086a198405981f5041e01ec7ad8f3f0e3222da141cf9f05063dda1d0c0551eca0e840d7c6611eee015c1e985cd035e5334141ced9050622221e9cf650cc23e7a1d0c5a306e60154397836d009e01d417c82ef047e0e847b48f9f1f5e015c492804503b23e8c1e8880507a62e12492cf65086a056c0ae8025016606540fa8f5b1e7d0e8637794d50742014c03d88b78f3a4eac412889526963cba1d0cec70742227e02b882a8ddf01d405a83a101c2171c7bb80571e210e8628c850f0a0e145498080e1202501561d08009113e1cbc45b807b00ae015478d86ef1ef522de02783a1008a010c023800f113e1cbc9d58895116e249402b8f44924b4eac44a879f25b60db47b28f6f1e5e3bbc30985e320861e047c585c90b6e3e3c33e859a916f3d2479d88358b461f7e2e685ee8743227c397836d009e3d940ad815d0fbe103421d8835124a01ec3cf879d25b6209445b93311e923dbc0ca8889004a01bc1d0492582b605740288057004a065479d4835809e227c3ef89251eca10ec206879f27564b6c44a933122ba3dba3efc72f113e013c0ae80b303ea20d443787df2756249603d805700a6037c76348359eca0574059820f1e7e3cec02b85cd00f61e749d58825112a22249a587811069227e02780751eca009c017802d005638e43ed48358742087479947db9e923be42dd8fc7041e06f413e81dc8e5f013c7b2872f004e00bc016802b0fb610ec41a8ef90b76083c0de827d1f751f6e0ae80b3041e38ea397c925113e3d943ed805900f61e7c96d872f081a249c423472f80b201ec3cf92f925b63d9404c815d016607d4107886f0e5e38ee87f8f488fb73d940ae8fef086a03840598ed503ea083c0298f4d00f61f6c4374925913e24943cf807b00b2014c06f8ed4924b02647b285190a1e141c28a815d25b64be471d89252662103405981f5041e21bc39791269c773d9471cc5b915b310ec1c749259eca20d47e9819b0b964d3406f844f0741227e0228043008e026444f879f298e01ea44fc83525f24b6c2d187a50e5e3bf40d18f4c8e5f168c1b180590b9601ec9a6879d27564ce444a839f113e1cbc3988e39031a1dfa45bc40d086a10ec7cf93311f2d227e2a185cb0b46467c99d83fd2771211e21a843b1fad0e860ae8ed11d8610ec10780b2821f015c00480272999013e7b2848d0012014408788b70742013c7488f731f0e00a48e6807b1eee4eac44a8f2f0b123dea027c48d009e22dc7b2810f07422b6403688471dca00a40158e951d42249475a8e87113e168474c93af1d71211e2e6848d00a200247b2807b0f3a4eac41288952696211c1118f9b269a39f47d185890f023e5a423d023108e3f2a56cc48d00a23e9c7568f7f205e00a478249259d5a3a2c7488ebd077e21f245bc65f1ec922364129339111a45fa027c10f1eca013c45b8ff71f363b5475089250e4a1e7441294e4924b0f1c7f783b3078a10c47e948b7821e24941df848d00123d9445b8ee500523a547428e9121c23a942c48ea8916f01d424680730b960efc028815900f61e744129339073e12b456c88b71d8d2b661df85cb091a014403d879d26720e7c256882500ea01cc0ac8ad91ed222de45b917e95b3172c1df934d089e3d949aa8ef30cc23dda4cdc40d124f168c99d4925891a01440048f651f4e3ab47708029124a01ec3ce88251efe1764443404f85f20bbc11e804f00ea07621d0c48d00120e841df89259c820ef480543a187663fdc1e383c515b23fba027ce3b26c6043c246800900ea3d940ac80f10742266c4928e41009e3b544938b6e9c830efc1dc901b0b123f7a492c10f1c760e844cd85190a1e01d40789363091a0144283851500f61e7499c8e411e1a) (ReplayFast.packedGroup 6 0x122c09150b5866e15349c9948aa163356435b8d50a15b0edc8464fff866e3ffa7c1c3151f05412612e82aa9f0f0c542988f86a0871a94144503d8bf6166a81cc5dd0ead40ce3e28434a05f1774374502b862a4a8c3e69474a0475164122501f866a5152809c8d106ae2312807c06902913ffe0f3823d259202d431e8fff1e69402e1d985f09fff4a3ca454ffb82760aaa7fbc34325493a163188e84855f1b5c09f82ae9fe7049415a4fef8a9a4ca27f3c52d08321d027efc6c10d8e1dfc9b44fb384ba3dcc7d94fd3864a0d427e5c2f3051d3eee184873e9f6f1b8c3ab44a18c6a1282114c2290e993ece12e92a7067a1ce4748462b8c564c8a10cc31b04320a1a7d7c1a50429196632c93149f4f1a840d6828c9f4718dc10a4f9f88b629927cdc54927593e5e75688e08aeb24942ba81709e5f06647974f8fa916522479a4f8b883648527c3c741258a10d27c1d2970f8a14c421a87411eff026430e91a09ef713fca364f778e7207ac17f4f73863606cc350828885bb18f4338429d8bd20772114c2dd04520a727b7c15b04be4a923fac531062a1fd40b34f3b81b23cea7b4c68b23d51fd69628896841308243fa87c89ecb1a1c4174f5f8a6e146a7adc6a505153d5e1948e5d0e193d3694a81729e9304bc0a94ed187023b421edc2f305ca0be41ed4f4585e60b941444f3b81ae0092799cd51025a2c62130c2610d051e2e3c58e3c92f70a24145804903711efe4bc897b0b351b463df882286fb1b441be4f2f84be00923fdd0f306661fea795c7bd02a93ad63708eb49e3f036412044059da2002402092e707ed07ce202840703e53c6e02383f887b74aec1ed82fe9e2301148c34ef3864e3bca786d2b106a93c2671b828e9e0b1f044604efd859e3be60d281d89de70c9463c4eef84c20bfa773c261051d3b9644e87dc9dc30bfc95d81eb0b353b0e18d8ec29dbb06cc10a4ed99cba4ca276ac01b02913b461fc83ef00d64b9a765c09303e53b1e0d882149d87084c760c27505fd22be45786969d7b15541a387569d731a5c45988589d6b1b6c2cd4eb1864a4aca756c79906a13aae19481729d530cfc17f4ea58fea0822098c1311d43151c0b84e9986360694250828e9d2b06b40ef4e919d160ab210cc2f304313a2e36786d50b35066e0cd81de9d0f06940ef4e85863606cc0f382129d03194432a859a8af30ed42bc4e7d8e5a4c620aec3bb02b9232e02e88ca9cf317347954e71861252e2734c3bb238139961dd90ac9cc3172c8cf4e5987764e220d1c5a10345395602c8f829ca311a4a40416f8a8e05ba726c54d2521392618693589c8b015c9ef481980ba4f4a40ac3691029205e1b48818900f0da440b473186d2201a248c3690921096e0c9825a8c231cc430847f183261fc23f7c1930fdd07960c881e48f0f06443c34ad986222b62492c54d124922de19888b6886b0c5421a4e4180ca435a0dbc5bf036d38fe29494729c7b00dc8214e3b8096503243ac36d2721018e03188749c7348c437a922e85eb16ec17a4e37809a43ba0bfc1d102fd33961f390d8985701348af4b7d866e4a4c946854d124a05c4358812509b52b6629794be959314bc1a892b1297d2b162928965861a157442494b4924b0cdc3a7426f862a14c43e2929702ce09bc44b48c58a52045418a8166916f151493d48898d9e1b54a5e48478a7e1572402c65525911f6e29d88988e5f3aac754851a8247048c0b8471985da0b84109470d8a8e04b40b846ef8aba143e98b874e896f0cf411e44a185e60b8c0d2821288970c6c9898288888f0c6c16281a52626514221bc30925ed10d6298816887a7012ca3543ad895e20f21d0c347237d0bd6022820f03790a8e21484370a350a8615182d905410bbe02b934a85071774386860a844f131437541a38b921bd42f8415d80ca4702081c00925d9022e25081c680fb01b406d404f80fa013c0458e6c80fb01f40338fb280fb022c081800500d601f41b980ef021d01f617782f91eca022c002823d00fa01ac7f98fa31dba3f6c7bd820504422b14803410f9fe63f6c1da90068207022c00282f90a1e0bbc28a815900d601fc034807d047a13645c2844b1e3e3c6c1108ec08117040c045806b0009040e027810301160f2c73083d71ce239641d98e550b9a111c3c08e45111e01bc412810f0bc63ccc973821d098e071c0308e4c821f01bc4024103809e12dc06f804f1eca022c0818e71050639a49cf8e4d1cb20db417c82ef05ea391432e8e790486114c11293911d020ad40878e548207013c25b8f650f06040c0768c2a8207013c25b8f65020639c406f8e45096e03b47348e5905f20bbc72a823d0442197473c84531925040e0278f65096e1e0c7308e591caa037c2238e448117013c1d084b701da0e84027808b02063d9425b87831c6e39842d18e650b9639a48cf8891111e4ce40ae92f925b6168c0138043008a1e9472481a31ca1057602784b702ba0144113936682bb0574113c44f044d0e861d0800482bb056c0ae8a2b145a00921d0c0ef0206022c7b282f905de0564033823d07a63fbc76a83a1086a0eb21e9c08b020603bc1e980670a1e14647b285070a2a1bbc76c8ec70776230c32f93008ddf022c08180ef05de0be4033823d02b20e847b283b707763f5c21ac5b926890f4e17782f900ce08f40ac8f9b1f3e3b2c1dd83a180fa)) (q (ReplayFast.packedGroup 6 0x23562a288d4915301944545535866231baa92c3072a4954ce8e08b58a8bb14fca2e855caa630cac193832518fd54bea8194df29a342241e0909ea3d30a249e18286a2034754880911d044644128ead1e929a24752a96c3130e7d54ae00d811caa530c440b4552786460bfaa87c3112a1d302e56c8c0aaa4b457c0b455238a7e150429d8b60aa4347ec83b83b92401547e3e288c4aa3b4b14a41551b86521c32a8cc7c5086a026418d821705e609ba945c26f086a0bcc94547cf86524cf230dc7cf0abd07c60f8861aa3ff47fc1dc9204aa0b540c83dd0892a0a427a839d07b20e60edc83a5517863a1d22a1ed43d11bd143e287855eaa2b14fc423832b28bb517443b55138ac210941aa410182020472a83c1952a0d54461958e7caa1f0c54612527f878e49faa86c3c52489151e0ac854695930c44564550b84de21e2a84c30702d1540ea8192510772497aa83c197042554161db908eaa070efc1e2923caa03148c28f8a88a9ff16ec31d54fd88b21102a7dc5b10b6a0a22a7cc2c10ef553de96c873ea9eb45c4918829b23ad09de18d8276a9e7148428f8a468ddf14fc37754f18e2e0a3aa77c3331e9953b60ca81d4a9d7010c05954e995b22b5aa73c0ad004903ce2dd80f2816f15fc05b481b85e60b9440d54e586360a2a770c31b1dc13e2e7c59226a9c335e456c8c22a9bf496493683bf212d4d4e18d9352a9bb16e41c354db807a0a3a36dc3410db65072a4dc30906a11f3e3e781709e9b1504a4d81709d830ca47a6427984f23b02a6cc5bd0d49535e17982e5051d535629185211af547a6112822123d15346117920e8b17162c2bf86a4a08706540cc9042a55f0c2495750438b32161c82154cd886e0c2495954c9a182081c8c854c78abe1f3c0b94ffb8a46148428f8dd89eb70a2c33e8ffb1eb545b68b69079029e44c2a61c8430ac153062f486709dab09248f7401380263b527c7d28d2526079c19e8f8ea97f2b64a5cd2b125d1521e195832916cd4eb608c93ad271150be199870c9e6738dca4386af08812dce18a87c5252e10d45b98099285d09c6347827096b72d6c79954898b7e1a9aa19d4892866344aa44c68d29113e9e1628fa6a93b06640108017028a0ad29d3c33d274d52263458d0282a305440b8546d84c651b2a42c18f27da0712a40c3090e811a062f28680a8eb0cbc19b8d5ca8e701d40aa45918b161642a36c2bf270948be19b922f28a93c367868e48901f3f4c40782a0a8cf0c7c17f545183520852a1cc385088140f6300903c84e30c3413893888def1af437b4095812a102aa1ad429114150ce3478e18a85f187410a539d86760c649ce542d86564fa294ac3372529507613282aca81b0cf4964531986564c6224bc4970d05501e949928d1f1d4ffe2a285491bf54fe618193d48453095411453f7a7124b1471f53e9a2be39229f2c19503ad09c608c8270a7c3069c0588214a6e704bc9b953df8f8a3922114c72d0d7208a29eac32b06a14f4e192832b1ab94f460968152a78f19f43744fb786823eda9e2c5df0b3546fe19f91bea77312dc12082f32909080603282011c81182630481dca75f0cf415e93af0fae237c492948b0d6218f4a4a53af857a0cdc2a68f3502e202d409292b7896e0bcc9c24239a56e1f1a049c23901254eb63e187c71026202c0fb5391a7224e329b9c3310d924dcc45b41bb8b6a06ea9d3d293251a15d41798f8ea73b079c96188d90fa23e3a9c9c61d08814e463e688d325694e362988e48a7130c34295811902cd4b2e298811925954b0e18a85310f8a4a5c9614f8f866e3e3a098c32f02614b0e21a92c30e814e0e3e28166a5a3013487a4271a5a209c29bec8d106ae39229b4c0452359010e0228043050d42c69b190b11ab94d8e9b18e310d7a389a9b1c6b90d92388a8f5d1eb10394d7e3e1917da51a45f43a7535da6564c029acc31d002252ac9a6c28b00920a229a5c54d066e05c279ac3371e694cde020844090374c0401f82868da31b440aa44218842206ca41529586a24a547f7532f87460fda5adc12f02562d6a993c63d264702d412053199f2e1d4298bc197047d4c569c2806d04814c4e2a88756a3e347c48c48207217d4c061438ffb03713a4612e86a11d2143b639c93e485334a34876872d065e4a4c9468f35053202d440981e104854bfe09d813500490a66198854d124a0a640b84eef8e6e3bba049c093278949ae35e926aa5f7125428d52f3840e4622974c30506a54b563e992b78f7a054a157c33f055d29265248a4b004907ce0f984428aeb153419b9293251a15d27fdc2870b7e0a2a754c33f1ff5151e12e8ea88247151c09152a3912217b24bdc2890b7625ea0a8c1510fa54a4646f8752a20f441c10390eaa4f714d43198748a45f237c3eb870ca3d74a3449241bf838206fca3d51b5866a46d2114c32d251a20341148812a39b154c0c051c3a542225a255c52b022a12aa0a8c7bd02a1470608a902aa37f154c09f8180a36b3e6c61f519f865a0cd46ae518f86ae237a315c64f0c5545f62a48d82a2cf155495550398bb640e28afd2b106a141868308156a24f14ac893515d8a560c1c893c11502cd43fe033823c84ef0bcc13b82129d871ae437b45078e660c6c76182130a0e09fc3a450ef822a0912876c63d29153cae79587d2a1b30c5495150d789261b3434d82608247) (q (ReplayFast.packedGroup 6 0x1ccc81f8eeba5025222449c5c10e721ccc13f81a5207e3aec21d863a829b071c14e85cd00ae14249aa957b0bc221f4177821d1b8a3afc9d982930e6a223c449933910024d9425686bd0d92053416281a5058231641248da4829b071c14e8c2b03ea3c5c0a68eeb1dbd3c5e7968eeb84a21c8ca124ebf80ae4fc41498eeb1d7e01ec0158f1704fa0bd405d8e79111e4ce49b284ad025e42dc79c4dc58b9a1cdc399879d27564ce444a93650be617bc37986bd0b42221c826487daaf617842f193550e6e1ccc76b900527663ca443e93ab112a068c2f990030de6221e13f948890fb01b402b93f100f63a8c015808d239e3bfa0e3c29d039e08140ca8fa91ce63e04ad394851b8a56c47c9836b009a55ec2e285e30bc23fe481b887d1e624b9c3f588871dc64ddc0e352e780ae4b9a7c9d5b1290a0a740e782051ce63e0402b8fa90e720bec17887351fc200bcad7823d1dc6196c2e28f92ab5f039c6e241c780ae1ce439a95b5206e175c0e38509043a196c2f18ff92b5e20ec3d39558ab5f56bc9b255b58e721cdc39a85e12582196c149821d038556c66e29485053a073c1028e731f02015c7d4903106b61fac9d595b11fc256ce0179558ab633e0402b8fa920620d6c3f592e7a7564fc475787f320393716a42829d039e08147398f8100ae3ea46e2903106b61fac3d593ab03ea01ec017802b1fc23c2c13e8c2a9b8b0a740e78205201a5214ad38f8121c2371403785e30c324b9cabd83f909c645d61af93749b8b073c1028ff922ea55ec97a8dc5206d45d60e78ff90bb208147398057032a16342f0903710fa3cc46e2804d26ee55648ba879cab5f12b4ad6c29309bd4dde036802900563abc9bb8f0a9b8b3fe42ec8e73201a015c39a8fe107e600bcaac88a90f3a371441293390a121b249b250e19f023ea439c82fb05e21cd411e8ee30cb64384ad4c5e31ff15216ad3829d039e08147398f811f520bec17883b32b523f84ab983c3201a4074ad5823f2062088c7c085d306c60bc439a82f7117221d479882b5206e0a6c63d8c7f18e61acc31f94850b5219b481655ab8e720bec17887350bc6186411e865aab530ecc22c45898fe6162410b55a7853a073cad155a5a6724d9425684deab471c8c80e55a1aaf6178c81881f500ae1eac7d450b780da03fc85b52f58e6e1cd437386e9095a0a4c97a555b80ae116caad4a378ae240224edca370d72276a97ad2f526c94f1639c873706da4f12acfc0e71cd5567639c851705fa14342828fed1faa0db4340559b805200ac7445175904a4ce48bf81c722ea0e7a4cac7330de61bd42c58fce853b26547de957b053a17ec7e24995840a07741028e5f2b363efc1dc81950b6a17ec7ca8f6d0e720bec39b82f10b36198c11f8fcd0446181c4ca559b8e721cdc0ca836d053a3f142da93c4853b081414e559988364ceaacbcff51fba40942f1957aab2b13143785593877e0f147ea558b8b3e17b2ac2d01d077e39ba1f0ce6f1fea0ee47ee4205839a0814ac2958b07c1563e7ee83c12011562e7e183b31066562a1f0d585040a0ecc0e683e12b1711647df83b71f790f86ac582050766143428983e12b16561410281cd01de01ac1b6803f0e720bec28b82f10e6a0bdc289819501d2038c11e8097004a041c71d95932afe563aac9c3c11f81563e7b88e9f1fb23b4c7f48089119538ee2e08e3aab1708141d9958b2b1e5646263837aab1f07347e1558d81de3f0223dc47b26e9562eac28205076611640779589ab120eec1e08fd4ab133fc41db8fd8ab0f092c3fe8801104a224c72085ed0b423e32ac2c1cd03a23f12ac1c7390e6a55faac0c45318e508160e681d11f8a038c0e682051f2a20947b693551d9d55fe2f1865a840b07347ca888f039a07441028fc4aafb178432d557b8e721cdc0ca836b0b82166aabac21d0cb5081639c851705fa14342828195040a0db441a85c10d0255d241acf6d106a3ef2abbd03b289a3f92102c2052aee55e43c08fbcaaf3172c2e68f74aaef1ce439b819506d617042cd85e12aeb3f0c7e893b503463f3a102cfbf1f9a172ca2685ef0b3e3ef47b688c31f9208147e04edf9efa3e949aa8edeaae73fe47f083b91ce555c62d185a11fd522fe20a85a9117e11d2441c5d91032220c0d7556f83fe4cd2ab6c05d0442022a85dc1ff217555ae2ed81d8aad317342f8408b8b9a022a948c54d066a43cc32487d72521559e42384251fa5559608a8239224d551619585232a89558e08a90d92ac321243ed555f805e16a43d2536984fe4da2aaec06927d51eb640c84030f5a1f9a22ac04108a9057e149815eaab7022411780c8aab3015c03d53658bb24d92126c41b006a0934a185557a72e4a0a7cbcf9728ed555629f943d28ed554e07484408a1f14fc2875551a9420592aa7c12b065e3d32aa6c5310ab24b6444b539390f21f1494b84351d3a02649c953e7a1b24f9c0b8537384aa4dcaaa5c53f061255261959547aa82157aaa2c3092a87211caa0cead1101545e34f9516aa7f0d44a9ed4c3104554ee2ef83a8aa730c0c1a8550f81864f6aa5ac53b0ab951f671f869128f905d619b8174a3ff0cd437751f9a3fe0f141df91f8944b017c51253ff860e543a9bdc53f27fd3e6e37f937a892f0cd47cd42f9861a52d2133c267092d0b9e17c804f0c3a0b9c10b5537805a04323f1c0650fc5) (ReplayFast.packedGroup 6 0x21a14ec06d08f60a7473983b309bf01ac8d2447b832a16d49e2429d87860ecc03682fb05e2403480e8fc5024240dc45c8f31053a3e0414d95ab20623ea411f843184462e0214ec12105e20bdc15a420f8e6e1cd42f29594840b12144fb41c7805e458207fc5232a95000e30f8003105d01b6102829d038e01b472b820f1ee20f1417a95790f02224496d806d038e081472b820f1ee20f1414e8f7d1df63e3407f8894879301249e742f5878a3df477d8f8d02423e440d18891112a4b6c07fd3ab01fd048639b87350e221f9207fc02f1c7a3bc4024827d024203fc8bd8f1c841f08140368e57053a071c17d82e90b82083c7ba82271ef23c941e493dd0fda085c61582c5058211ea113c50d06d606542e085050e72145c17e86811f220f1c7be8efb079638ec7c68ef1034600ac44a93ab029e01ec78e80511125083e102806d1cae0a740e38f7d029b17040a68f7907ba086c2188e9310fe3e120a6cefb1f1a16841df80592af601347348e611f12223c44a85e126724eac7c8806300f63c7401593cf1de101b60e3829d040a053411382c509be01b4731820f269239ac7908e6e841f053410281c7041e223c4128e5b09be399c032835b1cf6390410e8e450bc23a0c9d98e4f0b9a4d5472387f305264ce48aa936480db0534102829d1cb6071c107888f104a4d5472384df1cce01941ad8e7b05ea390410e8e450bc23a0c9d98e4f00da224496d85a3076e1f8c73780ff1df6392c4438e7e9c8b1ce439a865a89bf05341028e6f029a081414e8e5b038e083c447882526aa391c11385cd0fe60a4c3888e832766393c26384de9127131c9774227840a05341138e6e907311647314227838e08140a6829d0b9a396c107888f104a4d5472387f305ea4ce41138e832766393c41c8e6700ca56b4256839f2692567a443c3b71c7920e603684c721f2396c17d82f10e6a08fc73d8223198e1b2465c47f3838a45fc10e82231cce560c73d42f5841e223c4128205053a053472d81c70de61fac73f86f51d0639bc113c22705260aa49cc8e4e844f1cdc39a82272582399c8bc8e7a841f081414e814d038e173439c851705fa143428287330e6a065417a8e6306d6170410786f30fd639fc2d086f50bde3a0c7378681269239ac2b594f91e411fae39b8733110d083e0a68205053a071c2e685ed0b42083c73f42f5840a05340e385cd0b460bd473f85ed1cde1cdc39a86f30dea3a0c3c083b71cce1f962f284c50dcd0bd60a6829d040a083e77d8e6e829b0a7439281c7029a2094447820f077e391414e81c7029a1fac9d58825111e083c1df87f310724d94256805727e239e40e385170a1a141428987e511263c4c81082f50e5d224e379957b0722071c14e81cf0e6a0ae444986eb0b421bd42f38e610176198480c4f139e423c4c73085a11d760bd481f4f13a0220bd475347e58be6071a107c14d104a223c0e385cd053a1cdc399820f0fca3c4c2e086ad0fbf17041b581950fbe168481347e58fca3c4e2e68fdd078a1e0275fc5a3078a4fd23f2c7e51e4a3fd23f2c45907660f2473c8ffc841f0534412888f0fd64eac0e385cd053a065477d820f06d617043f287df1e420f7416282c11f711f9602b859f0b423c4c801903f078e4fc41e587831d751f7e3ef83c70bdd1f7e39c851705fa14342828ff1202e1a049929018841f0a7477d814d104a223c0e39571041e1f7c1e383c51fb1083e14e8efb029a209444787eb27561f9496d8057038e173439c87331d7e0ecc1e88fd527e239e401789271d463ff420685bb041e18ea75fd5711d7e0f142f886f327793afeab887330e6a3f547f585ed0de61bd47f6856b044e0af43bd414d80ae071c14e814d07660f1c1e283bf1d7e3e4c16282c1216e3e647ea835b1e7142de02b8fb9209b3e849aa835b1e2d3ee623d87ec9f273e4c7cc8f211f413e4e9aa835b1e2e3c847ea8f39ab563fa2790c58918553c5e80a8ff10c323b6a2c4c04d05f60ba42c44f138b3e168481f90171e4a400a77dc7370e6609fc38e94889d7f3e941ad9596829b0a7439281c7029a391444a93ab2b66015c14e81c7029a21f444a93ab111e4ce41ad93550b9a142414982ef043a3fa47698ebf27663c9c03695831faa4d94256930500f600ac77d4ebf9fd21ce439a957d1fd93916ab887de90fb173402b8f990e4a3ed4a20887c8e4b1cdc3998e44829b071c14e814d0e49391613f871729111c9639285cd10fa1fcc7da487d8b4217ba3f9c5c10e6e1ccc356c27f0d591c96abd85cd00ae1424149888f112a4ce49d5887d1f62178c2f08f9d1f724d5c9d98f211f4a5694766844f0e4a3e843f98e9690fb391476688952756015c03d802901be3a5a0a6c057038e173414e81cf06b6053443e827f04fa411c78985a1005613462f784d12ab121f602b835b26aa3ba42e0836b0b9a142414987390a2e0bf428685050e6a065475f904b0d02400477593f11d6e0bd481d8e79111e4ce49b2812f1e6e01b443e4eeb8f3a4eac99c889526ca17cc25686f30dd53afe02b835b26aa3ba4abd87370e661ac49d985e71e6e01bc43e8eb727e24eac44a81a30be6411c379948890fb015c17a808d20764c0c73c80ff112a3c4c9d59442829b071c9aa957b0b9a015c284829d0e6e1ccc2f0887d1b8a4fc475f814d1cf2068c4498f1705ea3bac75d4f178e6e)))) (q (q (ReplayFast.packedGroup 6 0x1a4a3f5c7370e6616fc382c7150d491c0e2e587808d2701b481f8fc71d7513f6028806d09fa3f1c73b8059005e4bf21bbc733176e2efc34590090e3e2ef2141c377050608ec0018fc0890300d4acc4377850612041bb456b8b6a014403687390e6e06547d6856b0b36176c7c285fd918640ea2b5c93307da408227ec0511c863acc017865d24523ada240c417082a08ec74d806d1f8e3f221bbc28300061f940368bc304760a0c1bb80030fca01b43998bcb00a22ecc240868b179213942738bc52ac62f1a240c28300da50647e743eb891613f4122437780da000c3f28733179614a439a8bcd126e01445d983910e721cdc28682f105ee144c0ca83ef0b6a4de42cd85fd0bba0ab45e484d717461a2c5e2833111a90a0e00187e500da3c0c1418ef717863c1c036873317963bec78a868b0e462f22141c06d082a105c7878fc71d11032e2df82828007032c7e1800307d60ddc24080cb00a216842e585ef112a4eac7de89971cbd000e39a873300da01441b2846500060ddc24085cb0ad616844978bbf17822eec291853f0ab221dc43c928d252e51dc3a7874b174e0b4c3a0860d0bde1ddc4488f651779120633780cb1f890f2699c88250e721cdc39a89331782166c2f08f711fd244a43248e4086ef000c1bb9029204e16fc37f828286ef032c7e785bf0196000c39b87331fa21c0c35240cb819615ac0fcc72322e9032e001866f203a40a42e581f9204e3f7480e8051090a447c0658f0683f31c143f540cb80a201b4399941904fa409c031cbbf176e1a445ca40038cde0e4471d800300c640744ca83f480c7000c71d85d50cde014477d83eb06ee032c7398e7f0b461bd42f58891111e4b6c99c888700c6392c1e48e4e819738ec11d8e3b00060ddc77d84810baa19bc0288693206a3c2c71e8829267207e425680ca8d2700bc02c85d500a2168ca1f869286ef014477d866f1fc255c42ea87f30bd6223c99c83eb1cc607e4256848101971c8c27540039c761754337805100da2ee477d80031fc21fccab885eb111e4ce40318f2711263c4c73140039df61754028806d1c8a224c73485a300060f240658e7f0d26223c99c83768d2701442f743778baa3c4a065c5a30baa1bd425185eb111e4ce47898e4a800739a42d18e4500da224c77d85d506ca0144001883906ee39fc72586f5019638f21bbcf1d27e9000e2d180510b76000c73f903f1f1a4fd49678e788007168c33986f50bd6224496d936d1d7e1e941bb8693000639da734c66f1c8a01b44498efb0baa014481a8e731cd23c7641493391e2707e425693be9cd3014471e83c91e15391628686b10a260e4427093be97733f74337901d00a201b428683910d62144c26b85d50e6a1e045e08bb9111e1b24412917f1ef938ee7e18e3b0cde3f1271dcfbd0b461754232836500a201b439487350f02224444792db2672018c79188931cbe00bc0fc8e551d7e249c25a84af0a4e0ff442988770ab638ec35f866d0cce15ac7e48fcd127e18344174e3b978212045ee499780b24eda4cac03f1fba168c2ea8051263e409c37a85eb1122223c96d9339110e018c78393cf1e59224e01f83eb275120e6024934285071cdc39986a4848f088c5c240518766091c14188390fda01443378893077a0ee47ec48939cd60ed47314051848e0ecc41c87ed00a20a0c7338fd5078619bc7f8483985060ecc22c866f0fcb01b428b8505087e3f1c21e45899cde0ef480442838506091c02895731ce63fe41de95850b1240321f0d5931cce0edc731428380a2091c26f83b300da0bec174828307c238dc3f680af132d137e9a48e6b077e3fc2141c051048e4d2414183bf076e398c2c48e6a8507014412393491cce3fc41e285891fa9091e123806700a203bc0348019076601b439c82fb0e6e0bc417b8195047a1f940e5958909be3fc476b8f751e523e747fc82210b6a0a0c2cd82b5200a176c14d95812001137e123805101de1f94ac481cb00d200641d9806d0e721cdc2868513032a137c2da859b0afe0a0c2fb93328fcb0ecc0368e370fda0bec174942a8b1301b42c48e3689bf3f841da900c848f0ecc44941cb9fba3fd41da900880a30ecc02881cb00da137a028c05108f6091c7f0829d88f63e0403695a11c6d091e02883b3078e091c14e806d0de61f9471b957b10721bd44ca87eb202e162481348398a1a0db40ca85050e72145c17e85c10d0201b471b90290b1240623f2c6f30e6e1cd47ee87f30fca3fb23f9c6f30dea3ef43f58fea886311647f4429d88b23f647ee8f710b9a015c2f6888f104a142414988b9041e3c9c14d8fec848f01441d9859f08b23f643368fe4839701441d9883880a30db439c82fb0a2e1cdc17e850d05e2141439a82f7032a0d8c14e85a3078a1fcc340859b0b8a178c218805100e201bc03583a71c9e0ad41238e471cae3a0c73d829b045e063c63b8c7318fe072c31f86bf27d910c614e83c5032a1fcc1d983c11126395c39b873906da166c2f1850d0a0a145c17e86811d0639ac737806d05e20bdc45c8e4f056a0a6c73d8e5705f60bc411f84311cb5224e03691a490ff01743d547f3853a0f141d9857d8b7e16ec2bf85a306c60bc417b8291234e0144038806b1c9e395c7378e771cfe391c2e695ab1cf61834117857d1d060484155820e8afb063c339829b0afa50a40e547e380da) (q (ReplayFast.packedGroup 6 0x119433840eb87b24072022c0eb008a000c0db866f1ff108ee2e285db0bba40048028f750c1a19cc0c7877e836f0114075847b1f5206dc818805100da0bec1788f81047e088c5c283d1203906de333804481d701140db80eb0cce3fa2075c1b7008a03ac11d83d50cce39ea11dc00301de399a075c1b7008a000c0758667200103ae0db804501d6167c028806d04761c942bc9047005e0d8c2cf87330e6a3e240c785cd00ae39e4448888f204a4b6c41283d10242557c4938509177e2f04825868b0c3e3f7a2bcc7390e6a178c32d821d00a20bd42b5c057011508ee0db804504760f44ad58fcc847706dc0228667204906de02281b71f2a08ec0288e5b10fa3daa11dc00307aa3e720dbc045047606dc1eac03f00d60f543f141b7808a171c075859f00a206dc73185ef111e20947b8848184460bba0dbc045047603ac2cf805100da09342b581b71c864da473f848125b62244a26448180a201b471e8e4b107239bc1e8857c836f01442cf824d0c3a00bca268891112a4b6c9d5848100a201b417d82e9042e06dc75d8e3d1d1209f45cb456b808a03ac028859f049a3a6c028944d111e228c022823b0b8e03ac306806d05f60bc42bc86ad0c9619342b583d11cdd1ab61118e568af30144a2688952756011401784808aef2ed42b5c63d0c9208fc5c2448181c2556403d80531d9108ee075859f000601447ea824d1d46513444892db1f7e01440369369200638f411d8efe81d7000c075866d1ff90f269ad955881d7014403687390e6e06541b6847b01d63f848168fc70b763abc2cd8fa9006a3e042e285e32062088c1cd80ef1ce50e6e02b929c81d7199c1e4839b01d640ec23f856681d70144a26889125b612042b5802f006a39dc0758eb28ad712042d1805100da1e942b581b9036a16fc81f8e3d1e1e09f47e4456b80920454787448180a201b4a278567004e266a1e4c00300a201b417d82f1032a3f947f48f990b7656747b8823f0fe6088c4458b8500ae0f54731439b86da014439c851705fa14342828195073655dca2685bb0d0220d482587250346411a1cdc39b0cda3eb21cdc88f104a0db439c851705fa14342828195073640ec2dd86811f12412c9d98f37117240921cdc88f104a0bec174866d042e3e14075822305de39da022c00300a201b439c82fb0a2e1cdc17e850d05e2141439a81951fe23f641b6847b201a01141cd90110b7651e43408fa10b8a178c7bc823f20324054111944d17262e1444783a3104a2e2c36481c487373de40018ff108f640341cd901709fa3f6423d900d0b460144ab4889125b612047538fa12ada037c76d439b8e6e1ccc2df86ad1f8101160018ff108f640343f28051008a3a9c2b3901107360f2480b439b87363f022b3c7390e6653fa1cdc4fd1fb2168c24092db1122106c1cd870b203217242f5439b986a080c7d0404580063fc423d900d1fb2014403680450d5e06e413485bf202e13f47e0827d1e06168c71e878b25b615dc1cd44fd8dea40647e0812120110f2603681b71f810a0e02f844f0af1057641c8e9a80c736a452188d48007000c141839100a201b40ca80631fca3f1c2dd8e9f1f32057427e83f30cbe3fa42b380e31da5057632f856b1fb1018e00182830fca014403687330e6a06543818fe10b96167c2f7888f02ba2efc5d9862716e2018c1e4870480c7014403687330b7e06cc0318fea82bb0a0c3818fe10b3e172c02880030bde223c41283910e6e1cd41f7815d0afe1b0c7f68f7125ea45fc27290fa8d870a0c3818fe10b3e172c02880030bde223c3f2806d0e661cd4361415d8e06000c1418fe10b3e172c02885ef111e1f9403687330e6a0574382cfed0d873dc499c882506ca063c8bf93650d861b243bf8be10c3e2f320aec2830e063f842cf80031fb21ce439b81950e0a166c2f08f7102ba3fa2382c39100061c0c1f782831fc2167c2e580510bde223c3f2836500da1cdc399894911c624dc30f877f0e12251434386a51fd51c0e141800300a201b40ca85b509fa3f6439c87371266166c2ed856b9fd211345da44fd9fb21ce439b85f90b36198c7f4844d12750dde30185f9128a166a141c0030fca014403687390e6e065427e856b0b6a0a0c20a8bb3126e2352141c56b0b6a0a0c001805100da06541bb87370e661a9438d8fc086ef1ce439b901706ee128c49e88d48ad713f4141803700061f94028806d0ad616fc38285cb0e06447c80b4703a2c24b3c3814705a01a40d420a84a3178515ae27e85a9050600dc00180510e6e1ccc38285cb0bde448444884a325b645842b5470589fa16a430e8283006e000c3f2839100a201b417d82e9201a10545d9933b07e620b401f889d037207d4a049031042e037487044fd8506000c02887370e6613f480885bb0cd240342e59121094615ae8048705202d13f6028806d032a13f42b585bf01961bcc3f587390e6e40742fb86031266166a3f5c06d0a2e143428285131cca1a4e8108fc70e5d15ae14184fd00060e44028806d0ad617a41f78bb70946409a2b5c28309fa000c3f2839100a201b4449869309462edc49e83f107de24bc2b544fd8506000c3f2805100da1fac44388930d2616b42518bb7127a24bc816856b09f924be03687390e6e06547e385bb1d5e23562fc859a912701b420b81151785221e2e5860f05061fac2e58051223e) (ReplayFast.packedGroup 6 0x3e1a1ead2c51d390f263e2929721b2128c44b439d94620c540c3818513ee23fc194915f11890dfe34281090fe90de618a856110f21f148938a3086ef0dbc1b594ad087e187404c8f8685fb128c1bf42f580763c6a14ec0ef01d208ee868810d03fa481a113c3c70b4600bc99d935b03f1087e3358214841f04545cc41f980a60f1c03d41c980b200b47a941a3a3f241ca0aec417039101b610187aa800700e43d2400182ba000c804806d000238dca02843305f60ba44a9415d800205741ee845882bb057c0018fc0829b0c549598e9c80a319248124003800250142e08051268a000c0368e370c6e4082028c0010b8201b40a6815d1072068c0fc829d000255ec2e280511ff23bfc2ed802b1f3a40041078f7483f3068c03680010b82057441c92d104fe053402881f920063bfc2d0802b01d63dd20fcc0010346057411380012af6178c03692d10346057413f814d000611942e28e3703ea0dcc0288057047601ec9d588950fbe17bc1e585a108621eac7da41a380da0004968815d04fe053471b81f52af601447338e7f08f6178c72d8e731cf60f5435691aa82bb397c0a6800300da3f247e38fbf000255ec2e280510bc605747ca8fcd041e3db20afc56f03f10536000957b00a205340af8fa91ed6176c7d8844d225220dc427846f1f4a103410f415f80a20004abd814d02be000c0368e370346176c81686372809068e02c80012af6171402881a31f023e242269367106e213c1bc840d1efa087e1f187ec8347000c000957b0b8201b471b80510e721cdc0ca88c3207640c47e385dd043e412c01488a906ee18dc3f6415f85f60bc472d8e571ce6176c11f8e7b089a088c2fc8c92829b01440a6815f1cb6395c4618e7a82bf17a41c880012af6179c001806d00a21cd402c81a302be01ec014821f1f8e17f47d6415f8f3a057c775421f9d2e230c75b41a3800601b47c28f891f8e2134749414d8002068c10f8f7d029a3db210fc0030476014410f9558847700042e0806d005605747e38f0f10723f2210fc0012af61784028879d2756209499c889522fe4d942f986bd1b8a3f420aec0010b8201b4014815d2b35068e000957b0bc218f41b280030b8a01b496882691c6e07d42e080510e52396c72b8e83031e397c13f88391cfe392c33986f503461684ac38891111e087c9b6882f26721a5434b9365225214a424f84b50892184442a406380c638da0e3c44f089a3ba2031c0af0fd901168c784968007000430e806d1c6e0bec174821700da000471b80af28090006001806308f6000402280510476167c0e38f991ee2015c2b5882b043a560c7f441c7808a000c028800100c611ec11d81c725b6224473c82f5106908ee7f08f81005e16a420a83c92675000e031847b000201440018fe5205a00bc2d181b79f0a03ae2e684d0800703ac031847b06da000402284650fca01440368737032a3f1c2b394790bc6000c20b8eaf1d6e3a5c74985a3113d000e0ca80630b7611ec000800300a23f840db959d1f323dc43f98057111503ae031804508ca1f9403682fb05e203ac0db863d1f3208fc7b88223170d03ae031847b06da000402284650fca014439b8195005e03ac816856728f23ea42e285e31f0240c4107c223073503ae000802f00ea018c23d804508ca03ac1fc87e500a201b439a85a3266220a496d882511222f34107944505f9083e2d18063000201447c285cd00ae55a428482930d72083c05d40eb808a11943f2805100da2eca031c00100ea011423287e5000601440368fd500c60fcc0758ffd1f8e3a8c20b8bb281d7000c7ea8063008a1194000807507e61f94028806d082a2eca031c00100063f54017804500a219a47fe85a9082a4cec416889d00c607d4a04808b8cc64002031c0031faa01143348ffd082a000401780510b524cec41485b506c601b439c8737032a0e748c380110b3608ec801827f1f7d000602284650fca000c028873905f61cdc1748195000216d423d8fd51cce05fc3348ffd042e1054331900100c603740654001800600040458e668197114c76b408b800601147ea8ff9011603a4751408baaf2183a000c04500da000404580cb1cee398c7e382fd1c86171c30740cb819606dc075902105fb0db4022806d0e721cdc0ca8fc70b76166c2e285e30c1e3ada0dbc36d0e721cdc0ca8fe51fd216ec2f1859a8197011423287e5000601440ca80cb1fca16ec2b3959d1f3207d47b887f3044646aa065c5c7008a01442d180eb019617ac44892db056601b428b850d0a0a144c34940cb8de6032c1b687390a2e0bf42868505032a408481385bb0dea1a0481440eb80d600fc0368578811700041b6804508ca1f94028806d0e720bec39b82f1032a40b47f08e731f8e16ec757859b1f52105c7c085e3206208fc11180eb1921000602881b700023f840718ee301d23ea424e8eae800301ac01f806d000215e47ee4001808a105430e836d08ca1f94028806d0e721cdc0ca86710bc6166c2df80011efa3e3403583d927d64e8c77840018b9a178c2cf87390e6a17bc44892db22c20004aba808a8af30f6404341b7836e0db402280510e721cdc0ca8e731cf6398c2cf85e30b3616fc73f83d50af2455c44892db22c2000472b808b043a560a2bcce730b9a395a1eac6f51d0639bc0908e5e87a30374769956d1ee106de30e863d008a))) (q (ReplayFast.packedGroup 6 0x15f42f9923f078e421407480e3218e176c1b6836b0bfa197c92145db86da0dac86381a301f2490422084190bb6290a2fec36b06da443404488cb23b517ce2be836d06d603e42f9923c8afb03e41dd83bd004600441b5857d2116038c889844f14ba047408a91428afb03e41bb857d0be71c7c1d984f08bcf19a41b580e90882176c521846d14c9176e01180190022007c233846b149115f61dd83bd06d6422492881d3242d0dde07c83b30032004404381a301f2176c1d9858d0b0a0db41b58377212e421c84683b70af90dde1d9858d0b0a0db42f383b50782423c1bb90908bcf0ecc2c6858506da0dac844908507760ddc84545db834603e41d9858d0b0a0db41b589430bb621e42b083c3077a0f1c91e8377247d176e1b587c5252e176c21a8e9d0132187422089368bb703e41d9858d0b0a0db41b5846f083a48ec1df92450afb42641bbc71f0c15068e1bb81a314f9159e18d81a51f964ab21eac3d521b113963b08777156250b450843c9aa3a2b620d1c0ed01de119407c847f0792158443c87c5252e068c21a8e9d040614c42b088790f8a4a5c20e8e491d3a26e44b4861d1f5e24da1e4c47f01de03b41bb846501f20c54298836d06d6158443c87c5252e436421a8e49112e3a74085861d0346080c2b38a4709ca0e4c1e4923c8acf25b44dd8faf1275139629e856111021e6443b872b07fa21b44298675100e1ff427241a386da0dac33781a289cb094499f824a881f201c45743c987660db41b584ad072613bc3919212873b06440c9880286ef11941bb837986c215821bbc37727ee119439d85930b1a161401180190022165c00f89cb01da123423f8a490a6e29941fe83790c3a189c3df8215234200044d392ab073a1f0c462439da5264a3487984971226155455843798a62518c74e437788ca03e41ba83c910f2158423f8a4a81f30de41ce8377094603e42428a7d0046004408e8115229103e61bc848506ee128c53e811506ee128c53e80f906f214c4395836d06d640ac86c8aa50f861f3427288d315263a7424585db0c3a214c38f840f07e6554c52544a38ade0e742b48a37094615c480344e7a0263a72251c5652555127618b839984ba0adc1374377873a15841cc837706f20dac43c87c5252e10d474e80990c3a11ee23c8440873303e41cc8879083b1f1494b843508363a721ccc39d0ac10dde1ce856101f221e41e48a4686c3547c43c40f98afa10741bc83150a620db41b580f909ce180c1f740f9873a0dac20e83790a6203e41bb84ff06c24e4c2af436186da0dc429d853d0a7e298423d8a7081f30db41ce836b24763f5c7ec841d0ace14c439d872b06c214dc95585390abe21dc43c87c5252e436421a88971d3a00c42d384a3013a187c209885301f219d424e849f102a124452e88e910b60e643c6449d895e493c384924488f713943d0441d873a159c18a8531093a107421a87c50f9a21e4469855f0a7a29a497b8a5c883b02642be839d0ace127439d85850b2e0dac20e85f30bce1a9423d8a5c8bcf0e742b3849d0afa026420e85f306d60c54298853d0abe21e494b8e9d25ee179a2f9c53106d6293c53484410a7a18742af92d91d3910761ce8567093a14c439580a1013a17f4534853d07fa157c43b887910a620fc94b841d112e187c33a85f28bfb0e742b3849d0ac20274050887710f24a5c44b8e9d0d0e104c30f85f3a52e3a7444b85a70f8a43641ce857d0ace12741bc85310e5617ac49d836d06d648ec1b0853d10a603e48ee818f00ca1764a3d45eb86da0daca6745bb86be54622bec48506f115e63e288790ac115aea6188d08acf15c41b58fd91fae134224ec39d06f21214552873b0b0a165c1b58a7d0d4a11ee345924c873b0de418a8531093a16ec1ce84e708f615e42b3856a8af314c418a849d073a139c2be8a7c89cf13942738a930af229f223dc46f073a127423d857d14fa29dc2f58187140917ae3e8951b030a243a2edc54314c915f624e839d08f60c5429891c1152e15e62459127022a12d63e38861094d11ee2718578873b127429884b5081a11a4237887908f613941ce91c114b912d624e8531096a21e42ed847b09ca15f225ac46506d61f1421a8099252e12d474e45bb87ba11942dd856b14fa14c42ed8879252e3a741b587c5086a02642f3c61d0882291a2edc55d0a7a29722b5c4650ad6291a2ddc3dd06f2127423283150a620db41b583c910f2159c2be84e508f6292c89387cd11a63a7430e84410c0603a41f9457d8ace14c48e08aa50aba14f4534447b88f615722b3c49d08ca139c2b591c1149d1276232836d06d60fbc301857d093a159c40f83150ece1de42dd91c115224f5450245bb957a4f5450b457d88ca0dac1b683ef0c0612742bccaa5238229f22b5c53306ed159e232836b0f8a4a5c23784351d3a026430e8441148e292c1e48fdd1fb613462b2856925551276232836b093a10c443c87c5252e11bc21a8e9d013212d630e844109472314523449d88ca0dac1b683ef0bd20fc41b8853908f652ec26b81250d62180c03a831502aa55943e088c10df62a1223dc53d0a762982237c31508931f1494b8fe7086910c6298855c873b293c2348a6886f30e745198379073a28cc298843110f228b4219c53d0ab910c6232831506d61f1494b84351d3a02647f3861d088228a21eec417082a) (q (ReplayFast.packedGroup 6 0x3c21f7c0190b26161433887730c7505fe3b985930b0a18ec1b5836d07e20fbc0bf818706ee006444f85e708d225a4457844d240607fc8d748afa41e07fc8e4489f80320db4008801f24f2483493091c7089a25b40fe80b321a9221e0008f548f231e443a04839800204340ff8fa08bcf29bc521862712d90eb617d8838838f0eec1e390848197032c0e3901508b63b6a065c01906da40040658ff0839b0004108401980320ddc0b0c56f02c1006631e8019039a179c44387a12a220eb473e83371117060c3574887839a006431e85250ee654441d6c5e70a4a073400c853f0c7a39f42af8337066a221c1d688fb13221fae06a91be839b179c0e680190c7a060c1b885252a2917ae2f58a4308da28b22f5c46908d628a20e6c0190bce18f40e6833729e651720e6c90708d2240a00cc4470bce295c333836d06d6198c32f85eb147a006423687eb0ac203a443c87c5111608540e69225242a0edc90e45eb888e17ac4a640198032004451e846d010e1faa449c53d14e1222e52b8ad91305221e195833113ad0eb6396863d10ee21e494692e10ea21d2c19589f9141627fc1fe83ad08b9220e29f8ac490fb14fc3a548558af20be241bc7a114a62b0c4bf85f38a7e20da2f3c7790bce111c31e88310a7e149473e855f05a621e43e285f302cd213e2d180392375179e1b7836b08ca179c32f843d0882467404c851d088e155c31e8831006a213c292945d0656060c50e484f8d5e20c4a4580f911b225fc3e29528907f257c56c89f8907300041094837a9422b6241ac311040605a2418c0f9158520be1838fd2905b0c2427b482b86063f4a414c5250f15201e3e282f88ff703e44d647eb86da0dac3f59099076e1fce1df90868fd70db41b5923b09ca496a3f2d127022a41823f1c12d1e991c961d987248fbf15743e0c3092a811b0e1a286c28c1f11a42af4447888e0d2c2ab818902b2183c28e875b0f4a14f43dfc55d10f21f143d6c5f325051eae07c8ab68f53212489347a581f229ba223c7690eb6111a3d0c5230a42294a3c7c53d0a82241a3c5c55b0eff212417c46af81f224721b8c37113f1183e39a916686ef183c3578a11060e0044011801f00320ddc3bc8a490a5e059c3e2881f06a20ddc195875b15611de623f85e78a6a179a394d38928b212a2392c4f103851c160ab87bd10420d42381c1e301861fea361c65704851abe07c877315551ab695094ca8d2b0d14964466b862e19aa2f5c4850bd51a4e34592ae8d034ac40b3466b84ba0adc145464b86123f4a308c3390555183e08a8a7c8bfb045452345f381f2045454445db866a51722d6c0f91511128e08a955086e311a44ff416182c2061c0e18771094628720b0c7670bb616b419581610c060db41b880f9060e1dc45378ab70a920d4440e928d28ee5154358857d1539179e1b7836b2931176e07c87711585175e52b9483130505861b6836b0b5a05841fa45ad8386128c3b88a388afb153c26b44d181f228e223bc54f09b1111e07c8a1c883b0cec9a344038e42182a1bbc0f91555072e2d5956e83870dac20e840306ee070c0e581d3242e0ed4911441d86da0dac91e83770386100c92c83c10839100e07781c287bb0d049dc437783860ecc00c8011010d0bf60fe90d48397072c92283b724d9072e1dd83b524a1070e1b5836d0396540c33781c28397070c33781ca83a3154428d41cb86da0dac83d41c386da0dac0e19089211e0ed484b41c386da0dac0e183bd078648f20e1c36d06d649141dc9258834704541b7836b224e0594188809908ee25fa087ca470d16293a07cc0f9006a15bc1b6836b034613442b8810e83470db41b58571039500d61bb81a301f20db422382fd07860f741da83c10afa00d484886630cd2425483a90930b52070c833803903fe4cd4772940883870db41e183c1076a42440e79448806b0f041da836d01d2038c2f385ad03a2445c86791e30112232c01a92670386080c32f92648387088402e858d06da165c3d684030bae1ea493488250eaa1c240e182930dd116b61da83c10bb616b42f3c36d0bce48122edc36d0bce46c22d6c0e301d20f041da836d007216bc2d681d3222e433c04481fd1d1a46da2d6c36d0bce48822bec44701f20bf41e083b507860ddc1b6908f083b497c0e9921e85fb111c1bb81a301f20db417e841d24b20ee41db909724da074408691e5240e038c14e8883223110760d180f906da0dac20e80e909ca426404c84350f9a234c18a871f154a4bdc53e44e5878a42b220ec1a301f2008c00c801106d6007c53e83751492110430e84e685fb03e41b6836b0ac221e43e29297083a436421a88971d3a00c404c85ad0c3a110417e88310f1e067c086938d137206944b48203240254841db81d12411111e0d1836b0afa0db491d80f9088e026407480df086a421c88787c5077e21e492385610cc63e7c925444786d6068c2be836d247603e48648447210e01641df92470cc619a492591fb249201b48ee444783460dac2be836d2476038c88784470c3a197c74e924b11a2116c421856114c9111e1b5857d034647ec92290c906ee492410184e50ac221e43e29297112e1a141b581a3219247ec924820306ee03e41d9831505f2449c2788971088e2702272c3150a62176c27293911549176e2c9858d0b0a165c3df8faf139515f607c836d06d6) (ReplayFast.packedGroup 6 0x3dc2123c2fb05d2000412382110cbe3fa47b880dd10fe3b4a123c24705f60bc432f8fe91ee208fc1118be6806f014400082fb0a2e0ba42828213087a00dc7ec8f4b1fc23f942d581ff055230a45b884191d3e0f440ec42a99fc2091e0af958e806f141428b843d00a2000412385a9006e170c2c485970bba043480b883900720aa4437958925f213f495145dd8022165c00087390e6e10541e082a9144e19c47b1859b0bc23d547b387230dea36b22cbc01100020bec17482130e721cdc7ac900d03fe10546148967076a19c4ad4859a8b1300442828517087a000417d82e904261ce439b85c50b3616247ac900d03fe10544b345898b9217342cb8f79082a289a01bc051048e141428b843d00020bec17482130e2e162401b85c90b9a165c7bc8415185207fc79e459787825624ac7812120311626028850382be407201bc5a9000200dc1db83c1078a043441c8e6b007221bc3ec87dd104a22742c4841b1d4e03742818eda8b1320e4a048f170a0720647bc40378b520004154810d082a000439991bb006e4fbc77642a98b5200e40ff9182848f000439990111eba40b401c85af0782091c38b82a90f02224497c81a104d21aa2123d02d207e091c154c5cd1f09091e0008f5d0b5e00e439987811122408496d92f90bce1c8c00181a10d1e370a0e9c15f1ea9022e1018e8e80a30144331866f0e42057c04586691f4a4fec28182fb05e208fc00082e904260aa481281d320120f0c73741d396e2221c0ff82471f09022e0af81d30cd23e9481280011eaa3df4737808b20410aa60008f711fca398c7a58fe9011707fc9a8405182be198c154808b0b2e074c17d82f1047e004439c87370e6a19bc2fd86010b12166c51d8a2b00a2264a2cbc5130a1a135c00082fb05d20bc43318669047e084c7d28f7d0b2e17741118b8517120e4c5c545dd80023d840ff903a8b2f2dd45b8839316ed022e00082fb05d20bc47a88f750116198c334823f2002084c7fe8f9d044607fc5b7408b80023d440e98e671f3a00b402b86691ffa16ac0ff93350fb220941ad808a85531c8428685130b2e1774154815f09b1177639b87350bba1b9a2f3c03925b64be400186910341175e2db86a48b5b088c1d545978e6e1cd48174593822a0592268c2f305ca0a1a026c04d1c6e468487a43ab83fa0eaa223c0110152539a107c113041d105e006939a86ef0ddc20b90d1082a432a20bc41907df106c9224377a4de435420b925286e3125c94790f286db1adca3b436b84ba15d2102c81d299505f6195853f02c3148c416410f8a4a032e4238035884a0dba011c0d50686211200fc5230fbd0066aa0855c8023006400887a4803305841bb877929e60044223801f021e27fc52e849b0ab900460b083770a7a0044232848508fe53cc2ad8019006a008c24d8a30804705840118018806b007c10280238ed61c9200cc16106ee14f4008847f29e6119400c855a802305841bb853d002254042ae801990f21f143d6801f006900460b08377088e007c3bc94f30022288c1b8856110ee21e494687c5092e2644268883e80231de4065816106ee007c008818902fa154c00c84690bf9006600c836d00461dac275925908b649c2011d1190ed613aa008c16106ee1de429e94f30aba004424d8a46802305841bb80cb003e00641b68023002211a408e8189229645140be845b21b9032e1b580cb0b261de40b0801f031214741bb84470032165c43b8879251a1f14941849b0bfa0fbc56c834301aa090c0f389708b2f0584219837689370c1c3d4436b8196164c3bc80230022047428e816106ee14f4223801f06d6281451189f906e21cb408a83fd227e1c3c3a2849b2299164e0b0801f0b2600d601a8a1c8b2705841bb853d0a3a1efa065c16106ee111c00f81890a4a05649558733019603543fd88310b1b0cd42c2c64928b9032e00c80ca89a3007c00c81e709a223ec2acc3432421134629f855d10ee007caa78f8f13ad0fbe548849713410dbe18393d483470ce40d141c3856e4c2200fc777003d03e6a1e9238803f061c1bb8773088e1eac418853f0a4a157443b87a5030e0ddc00f928d2472125c07c89f1135a3e3c445401f803e11940c38377088e11fc0e180f9106d070e0c38377003e111c087847f0a4a11942ad88790f8a0dbc0e1896286df0c4456c85fd02cd070e3b7872483470adc98e40bb866e1c3200fc01f0ee603e44bf401f8176007c0c3837706de0dac0e1843f0882147429a861d088e043c2d6855d10f21f1494b8e9d0345093629294c48387061c1bb809903061e3c2928311294605a205dc0bb0386061c3bb84f082ff0c44893410f8a7e224a05dc77309a1007e0c38377003e17ac00f858d0b0a0fbc05d87770c1502ee1b5810f02fe49241b6925d07de007c2c68597049a074c16382bd21361da437483b9147a276c05d424d821e489c0bfc66907dd043e0c38773021e00d44bf410f830e0ddc3bb87730f42111c0bf8a5714a614fc2ac8879252e043ca96417f8ee6061c1bb87a1088e189c2f98ac2803f05fc0c383770022007c22380b30a4a0fbc3b98669049a0fb407880b50bad0936008801f01660ecc00c836b248a49bc903927121a216a4126417f830e0ddc0bf83ef07da164c05a8525088e1dcc2ebc1830d5e1e3ca62855d066e21e456192970bad164e008801f0166)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e24333838d098a048202bc5e90e6e0234766822f1f62199c1c684c500ad023639b8221011a199c1c684c502b90726358800300a2000417487330e6a0bdc5c98b91171e0aa40e4828916fe1a341f042a9800600dc154806687c30f842b78b8c87c3148c29f86ef0aba0b4ca7b42a99f7a0f141e0958d1cbd091e17d82f1047a00042f481d70e661cd417b82ad0552091c7b68f950ade0f845c68b9317222e3c5c0852329510f86110808d1da6199c1e08eda85530bc417d823d000217a40eb83e1171e3e547b682211d9d076e001803700a217a400082fb05d20bc4399873505ee1c2438a82ad0512075c11e87771eda3b3c7ca856f04422e4c5c88b8d16fe2e045c18523061e559a033c0370bd2000c00081d700a2120439a800317821ccc5df805100020ba417882f70a4614fc2ae8879252e019c35882ad174252a45de871505120aa2033c735178214fc3998bbf0a46157443b928d00ce0bec17891ff0e961f545c240678e6a000c01b85e90002019c0ed8bc10e662efc02882fb05d2037c1088b7101160c4c30e8445090315bc5dd44458a4614fc3c84067800600dc02885e900020bec39b82e90e660bdc03381d727d60a1c5ca80e50e2a1a9c2db821316e2037404543e19f9e1bd47e843d1849205f21d7c52928f90e6e020838886cb4a3424b42a9972a38fc5db426d86123ac47dd41d386123ac444b41c9a7860a1c9c341a191c21e647e9415f802253b481e40e580023d1c7e7826d1ded022e000808b1e863a5c1038fac806f00dc028871f27b101460018fc2806f3f14001c051000600dcad182a8806f000c154815f00020144072807503b2000c37987170e161c8c0e481a1006e40a47be95ab0b9240949d884808343000402880e500ea076400187330e6a2efc1cd8bc081cb057c001805101ca56ac07782fb05e208fc00082e91cae076473d82230cda084c0e98b6e81cb057c00180e503421bcc38b870b0e4607241d783651d050ebeabc80010a2e143428285131eaa17b4448888f25f22094a058edf01ba1cba0d0c2a90005039600182a90e2e1c2c39181c91cde1bcc0d0888f104a039476f43659cce0d942e480011ca616940c683e11cde1c8c12386670cda39fc73d8e770dea19ccac5860d250d0e6e232835f0ae22eec07f8ba6806f00041df83e11ea23fd480280370e46091c33690031ffa1bd40ff8b7a85530d7c2b89374849f00047a142478e6e1ccca6c41c9800216942d08f62834355a42f885c91f21000e001815f82be3e9202bcfa91f420eec7ce40038006015c020946b034106de29895248343000c02b80410a2e141407484430711057676d83bb1dad04867c08f7507763de2046c5170a1a1414289822129a5015e001803700a2000402b808d02ba04840868f590342394a090c001024240348168e731ff216ac1de81c882bb023401b87830cbe05748068e731d5e3fe4426903082bb0004090c4df08890236000808d0f06197c090810d1ca63d44747884d1ec104860fe8eaf1c8623c4751408d800205740e9808d1eba40b44788ffc811b00440e9808b008e00040ff8f591ea20f1c2cf8e610b960164a71888f214e00ac2278eed1d8a02340ec8f3d126222349398f1880af000c02880010242015c0e981b71eb207fc81641d38002394c0ff8e76836f0144001812100ae057400083c703a63d742d2802d036d074e0ae83c70002167c0ff8f3d2ada19c430c8ec482bb20e48084057872200040ae81d3021a39ac016805710dd074e09081d30c3219c20e9c15d006e074c723800105f60bc40ec823d114e395a0e9c00103430f1c222415d82ba048400087390e6a3d648168e730b5600b499a87dd113a2004125821d28261034a04957f20610576090815c811700040d0808b1eb906860ff81fd1d6505761d7867080af1f644128f7900ae4132090c03700021e0c32f81d9024205740868ea7202a16b47bc415d85f60bc411f815d0002395c79e8f8924fe3a4a0aec0010b9a05740d08e531ec23a3c1e3822300520e6a0d0c5a503fa0f44721415d96e22dbc1e382231cf504860008f591ce63abc8188f8101d707f49a8403780020bec17482110f060eb2001c0510a0600dc00087390e66000c0868fd9007216bc32f90150b8e03ac090944d109e224420692f90c7606842db90172926179c154900882430004086865f202a171c7ec85af00720bc417b95892b1e0f1409087231cd60574a0581a11d4e09a406e8edb1ef24c4412784c7069643da0aec001021a16bc39b873325f222442f684fd0bae405a075c001021a3f6401c81f510de1f744008f790446092a001c037048e03ac32f83c1000603a42bb4003800600040e940038b8e0f0439c873302ba213c822840d11224be40d781f50c7616dc07485a300724be40d092db0006145c28685050e66144c75d85e70d1e0aa4397457780023d840ae8eb681d7014401b80eb048d0aa63918dc281d70f0400082fb05e21cd40ec80eb1782197c2bb8f8881d70f042d1800105f60bc432f823f170a088c7b08e7b007203aa123c0011e96169412381fd1d3e3dc41548e6307a30f1c01680ea85533dc40008f4b0b4a0aa4ab680dd1da50aa67b885cd00023d2c2d287332b12563c035872302423fb406e8ed31032209444785ed0dea3fac2c592ec848f00047a585a5048e398c1e3802d01d6) (ReplayFast.packedGroup 6 0xab4124899304821d8c11e865713b20d0c51d899d11f90ab60ca91d123da42fc8f891030112197446591f2853b18440bc81c129da4f940ca808501d2038c14e8993049247448f89103045e19748f9429d832e166412084b70cae4b020e0d4ed010a25820bcc61129da01d49f285e9000a065c071817912ba25f40e086b1060e1eb41918327047a25420e0c1c111de0ca414e81550f724a4c0b8854b12d50a76092812b056225620e0c18512f2043c282898082f353b407180e900ea4f940cb819909ba04940e08305053a06140bc823d09de0ab40aa87bd10420d541248fd3131513be09283b30bd206543588517049213bc8c890c1220a081c8ea865d241913be26484ee8a2f26a437d8f0502a90a76182812529da005c07180e900ea4f940cb8021033205140a184b7053a0ab426486e30e521b4476a85168da33b54479429d832a0d0414e88f3049219a48f8429d86460c1414e82490a2f26bc2a68614853b0c8c18286d10699070626e812529da005c071807527ca065c0108199038205140a188f9096e263c14e82ad0682287c795934a853b1ac437187df143d070650983b301c6065c0ca816d030a05e4506823d0a4a263c28b81c1027e13bc14e846b13f50706071858f0b32065437689d5099247bc14e91d7221211ac0e0930e8a2f066415689d52952287c282c6631d791376a7680e301d201d49f281950a0a0ac426e8a1313aa1f2c09588f9030a0e845068a1f0a4a52a226ec2b1076617a40ca83050faa1f2c41686fd09ba145c095824911e61efe32b824089bb06543e582b10b1e005c47b812d13ce1d9c97684dc8dfb065439487bf06a21c1441081090f261bf4342828d022626c23dfc12b123e1ae43df482d8562065c0c283a11032145c12487fb068608f240cc9f3021e27a23fdc9a5021e26ba3eac2b1032e06544f5851704921f2c4d4812b047a0d0c48a4505a9da038c07493e50bd2065c0cc86b10faa12dc15585050dc60c8c19f87fb10322ae448a89a92522299a40cc3050f5b1eb41a847fb8d62287c47c898f0fbf4a444fd47d58d62163c2cc81950dd20e843ea89d50fbe23e23eac1950faa24544f587df82561f2a3eac3050f7d1f2e8b5915b03fa42ba3dfc6fb11821e647e994cb11ed1eb6a2b86fa8f0347ac1b746118c0a4f9228bd1f722d60a6c8e842c3801e008408e40e58cba465a002c359030e1ddc16180050e661cd428b80e5157e220c4e740e5800a0b0c3bb818701c9145e010800f0236161c2cc87330d4e27243c081131e290396010800f0236060c2c385990e661a9c39a835f01ca27344e489d311ea148c19b899d1e9a26c409286108587001417482c30a2d0dfe144837f050d145e174873306be410a161c00f004206640ca82c30a2d00163b980048f57161c2cc86aa800b1eac1ae8197002e066400282fe8f57065c0cc835d05fe0d7c00b848d01320564a76818711da251c21a89410a8214c4a5147a58f222acc4e7868f150d1e463c889bf0d1627323d0c0d504791e46346869115011e3e298937d1d391e0655089c90d1a2a9a3bcc639063e541a3b7c4970f9623223b1c19923711cbe1928327131518460cc86108e530ca4195891e8e4b0c942de471f84aa4b2a36bc199067e04fc36b82b48b6f0cac2db8e3e8d031a0408a86810d5f044c4df4681830e0614340876d137e28040c286af1232175c3b1891e8d5f2a1c19485c28d031db43b1852b0d0226d42ee89d28d030c349c493f70f8a286448c881f299519f633e8681228a0f0c89e468187720ef489f467da0b641641da905c8c773d5c53a461ba71228022dec30d27d116de46987992a71145e08e82868a0b163c2cc819905560ac41a086e6884b10941aa44df8a8215342a58e0680ab195c3ab40438676079c021805505cd10f6095832f0a4a3d32021c04301be1072021c04306764a940f38317042206c421e850d019e08f221ec33b01a64d1a045c243262e137a021c33b062e061c0c1804305ee000414487370e661a9438a8fc280870bdc000828702120a2400182fb0a2e141439987350b7a53ec35085b7075a121421e8671008618f4045863b25d6186ca0383370f8643646218c53186e11a473e463b98b631248e08c588c372b8c572902b15b9010ea7580432a55185672e81708c270c9c12494be8c171f148ae45fd849223222d8c5b125bd17ce24a813709b517c636f86d900ad1096212855c8bdb0cac2f5d4550f960dba2f3c525108d0d3e184834e8b3f09142cf870c8bbb0c1c340836e8baf0cac2e1c3030a624fa22d7d2d502e116b694990f28b57543c87945a9860e457c89345a58a5604643944123825a048a2cfc8610fa5029610180a481e738dc07984408b3701bc97745978c26178c02b45898a3e15722bbc5410c35144e33e86ff0dd9024630a8091081500460088ee08a1b0044797450380224bfa27ec0111d21137e0088f3a87b700441ed448180223eca1f0c0111d690bc6008888885530044a3c424780223a020edc0111d15072600894b282bb0044a5e4121802252aa046c01128e1019e008936a80af00442cd402580220092028c051223a113c9314051889a114c88a403785764c22001c05100ce000c01b805701c6397c1e38fc080af039c028c1db00ce014401b85e90006000417d873705e2075c11e82470392015c7b58ec9044a)) (q (ReplayFast.packedGroup 6 0x4fa20e0c303137e070494195630f8a271440f88790c9616244d885410dae23d2181d3f70a4a070494185bd0f8a0ca419288791216278c3ed86d714e90b0e0988aa713920a769fb8a7882631dd4098829d06060d3214ec767030a0c1c3948351103e1f14161829d030a1ac41838351103a4a4c2d48587001e00842cc8199032a0474352890b051e4d2c1708ff309dd0a763ba84310a2a0cac3b3829c8a2b0c1c1a8881f0f8a23141838351103e1f1440e928d0ece2964161854928ed10c6098834d869a0d56194832b064a246455f829713d90d362d48a8686932acc4e693f7150104c63b3813086071e440e087f485630a3c38e828683170ae49844145830a0512098c775060e062c09882b106560c0c4758ab3152a15142d485d706de05340b1881d0b4e4a343a894770c1a1b1435f8eb886070ac419583030bd62a62181c2b1065616642c786e7060e06640ca85310bda058c2ee86850d1a04244e2828f05c20614a4e42b1957e0a7655c8307053a207ca6582b0853b4a5c94c8a8c82630a7454f89f3105e207494981310563061448f429d86560dbc40e928d053a51544f392cd14bd0a7654a88b713d509ee40e9293251a0962100c309299505e629183090d5a209a08dc5231f7503de07b8179000a046c1588a130f560ae44f58a8103a70c942d44163a3860d4208dc0f70d0a05e400285870b321bcc08d86a7057209ec0b181d31432225c4ea88c725264ca42a589fa83a70c1c1948351103a207c94992970d0a225c4f693290a9629aa0b1c16311f228644ea8185028614c450694a9143d058e18381d3030a050c0b141d39232074c47b416390323f4c40f9297112e2a9c0878abe8287056414e411b8de603dc0bc85870b32046c15c86aa8237050c0b1811b0ada0c1c2d4863b1215050e002811b02f203dc37981890a9e058c399858f002e00842cc87470eba15bc39482010572050c37484db0a2a4aec1a4830706a2207440f9293251a1f14161825908610b0e8ae8a8c84b33cd4993948a840303dc37987aa82c7046c07b8179000a257418888f90de6161c2cc86ab0572184208dc6f301ee1a140bc8005033206540c2851702362574506898f04b20ae419f89b505f2044c3e387bd0f26054c0ab812500ea0ad437c81d88237056407b811b0e8e0a7208dc00502f203dc0c2811b02b21ccc0cb819910320cfc986411b82b21bcc14982cb04f60a74417881f10461f14421915d14f2179c54640f782c603dc08d81850a2e25e44d2824906aa207c3e2915d14f103de07b8201063a06640ca82c3051d08061588179000a0b2c08d8303069a058c0cc8195067e145c2ca859f0a4a080409f91bf056a038c35881d90bd2155c3fd83270f59167e1818595052e1494100d4b50401165643c88810f8a1e641a8832705f2261a14bc33f033204fc7f14201938a25d44d182491e1903de2ab816302b20ac400280f706420a743bd40f782c6145c08d82b102f20ae43978517060e0d4441188430a4a03dc2ae853d12d503de1a8882310861494a92881f0f8a4a0c40e80f7029a157429e8a6a81ef026c0188525296a062c0ca861d106a07ec1038f4122ee204c07b859f052a0a5c2ca9159233623944d1820107621324901459f886627822cac19522ee166414a829722b2466c0bb936f220e08bc8cb434d82c6046c1588179031606640ca897d11d60c140c28517154226a4292824903c60c9c1a6881d103e1f1494b928302d20be408481110216026c4e682b9051e27ac18e8ab30e5639c47dd88130c4a188410386770b2915b6194832511ed058e0028163023623bc0c483050ada207c1a887670e5115b63e28431a2ba242a180c5410861058e08d817902c60ae400780210332065408e828f060213bea65881d103e4a4c3e2915d13c64ca42a58a5882c700140c4811b03820ca40b1895709de25ba0b1c11b06060ca438280752996207c3e2881d25260ca456481630132059c279852b148a11f43d8817289df14ac2de411b856205e4002800f0042284c4ae84ef11f2461450683110d020ae44da811b0226280430d82710a561f9434787c705b245442cf88610ada2824255914d09c60f0c4fa4681862223e4308c9d50256559450044ef942606640ca81850a2e28344c7825905720cfc4da82f902261f1c3de879302ae054c03a812503b20ad42f486b10df509662928a1302b2275416594a9143e0a7418e8a1904b2210c27742598e56149419681e30622239c0c5819511a20b7c74e825904ae189431084ef10f21f140b39529106a00c404d82070b2b06fc8bb44ef8aba14f44fd42b182f2001416282bf0d020ac44ae89b513aa2834185825509de23e417c83570a2e263c0f1832d05be1cb43958a1f0eb2286228bc19706861e82277c9d5141a1504994929310ee15042c48a0085630ac40bc82c50d0200140c4430386060c144ab42b182f20b1434082bf056225644ab8979064a14942de42b18ed605640028179058a0c8414e868109de065c0cc81950c0a076404280ef00060bfc1918343056113be4e48aa70bae2ab2158c30506a2207c3e282b105f2273a158c5950b1e39c430e865b0561137617c89b68563181433842ad8256054a14ec735068e4aea0e0c1150d5d05e6a76800502f2070404289f483830a743088179038253b49f28197010a03a407780e3146a) (q (ReplayFast.packedGroup 6 0xd8c5078307094a2abc396836906ce14ac38e46fd856e010a1b1c17114f60454295836306d21bf442e84a68dfb05c42528aaf0dfa1db2252c171094a1d6c5544261892609823bcc25504e112960b884a50ef11e1637180548ef305c43b08aa2894b129453d476d8306244237ec36906ce1cb437e47638aa6050c0c0475d81da1d0c338472f8a92298a376c4630f2a05ca368c36906ce150438746cb81a2033401246ad8cae50322b6c1090cd505c60b881870eea1dc450a86ad14350816a31948282e3061437681710da2296a0b8c6d102e21d9c54741718a960ca410283710ada4a4c946817302e2522c49280b5024a18f435886b9133e1b2c4f242058eea08143b38aba840b1dd40c289170e5e153429882048e8f011c94d472f8ee22ad2394c52f0b790816184836706d21cb410245e58bca0a4238ec8530f86449a381c6d1151d1bf62a688528df30c1c9cb8e488c17182c3e746ed8da22432374c6d115051b5e34785a48da30d8c1b484b58a56045425a915c85ab0b54935460b8c16207a157c25d055d1296298836306d24a6434584a48d5f1e641b746ada382280a102c85304091aae1b183690d1614a425284368d4f06a430081de8417082c0e046a59c3638cc9fb8d148d030d9c1b4883c875f38fc1d788d109f2210c2c44661a866344470b86911c5d186e19e82bd292917c631b92d28b2f05249d4451784ba5392281c0d50481111e0c28b3486b70d6ca1a943081af1a0c280851108865012002c00501ad10c6002859687c300142f842f1800a111a16ec0050a0509e6002827884cb001413242a9800a0f82123c00505e1076e00282a8839300141234161800a076a0aec0051169050e00281c8826300140ae4121800a0482046c0050119015e0028056804b0014012406180c24f8a07bc61d05b9005e3248702800b001433080f6800b001449680170286251c09889410c36252c218851712520c9c0b0853d1271186e0a18017000a24b40988941128e0cac29f86610c3605820a1c005125a005c28b8307030a24a44a083270a4a16f4495831d0286550c4a54017802e0014496401791da0c1c340894b0d4a005c124827b12511a96476868112960c1c1948353103a4a4c946825912520dc449c46818eb61a02218c017049210c44944681800a24b409881888cc307d400b463b86a62dcc40f461b924624b41248517125118463d788a08413028c1048ad88067022401945f3a51a4a4c2a6817128d2249206cc5350e91035e06c80d7004a140ca3645eb8c0a167e0ee803f03ad0f7e02d80890f0907fe131948c8397072c0ff83de8843189c210459984fe46b20a4c00d001205222cac22f2ab64e8472045938a7e4c622c3d56105f115b640e836e89fb0854968844089ef0cf49a344e5860e13da26ed139029e4202240c6390fd2506410a4279857609e2216c52b0b250db629f836c87b705647fb43ad878213921acc2eb28290d162a985f280ab0d1402a41c38672070a0bac54d02e906661768198812310b4048429d85d20eb214bc311275906fe0c781be84f30cf427e400f801e4d62132c2bb09010706000827883330bec1ed419784ca1a0a0cad3a7103905e618f8639283d00860578fa2802f15b40cb8199002e0c64a83861d009e00841ac801c8043008418c95070c3a065c0ca821101323e1c0cb81950632084404c80af14a214bc0bc8165021207041608946804300844e7830d032e065418c8211013202bc528852f02d205e63e48841032e065418c8211015e294404c95070c3a05e40c38aa682f339445354021832e065418c82110132541c30e8f86802f15b40cb8195002e541c944831f02f20654a83831f1432065c944829727ee280200bc5870ada005c2ca401d8e66519a00bc61d032e065431a86370262005c00e89ab134a3e1c74e809911a208441ab831b0041007631a8197060e0c9c00e829d128e13bc1a88099103e4ab43e2802185f20a5a00ec3270c3a053200bc1970262003c00b8021003a29445248f871d3a0264468893506ae4ab426e45958c3a15b42ca80990c6a3e1c50c45958c3a15b40cb819504220c7c18d8a190f1e26d22c3c5950ada065c0ca85990632161c20e45998a2e23e42cf85991431167e47c819703321ccc18f95070c3a013c17f833d068a275450f8189133a1db45094599832a2dcc46c87d104b210c450f45958ada06541838595065209eca65881f10462dcc4218599053a14942a0855c8b33065c0cc81950e660c7c3bc95070422187404c804f09de0bfc1a28a548b2b145c0cb8199032a1654399831f0ef2541c10889010c3a0264297804f2a4e54922cac307032a145c48c8b73103e0d4421887288b1f2dcca01458781be08422b6c0f7124509ee13d94ca8a2b0c1c7ab403380663a3499a44ef8a5e5492218c19728bd0d569cb8168869b0c1caab4349a8fe1d3a181c33d05690b66330824085870c1c2978166853b04c4553429782f226d20e0c199032a0c6c143417982620c1c0e087a502f227244e789bf0a4a046c46888d32a8a210c3cc89d3296a16247e989c50a8226c414b88f482f307040988179053a2a9a0bcc7a5060e14941a4817904e20b649f441798a4a0c1c54392b502f2058c468890b06560c944218a8d13c652d414b8a7483830c1c161852503822a1c4e793890f8a21e43ed8a9906aa) (ReplayFast.packedGroup 6 0xc9c251c3070031001e3c580070946361a447d2971d3a18745b9808d063606c444744a386f235fa003c0070f16128c29e94d5095a32044c68c8d07fa1cac3b08c8f0c1e0de443b8879251a4b8442987c5252e175486c88971d3a042c33a85a70c3e1cc640a87f48947001c3c584a2881f1cac1fe853d0c1e21dc43c87c5252e3a7444b90d91c92214c31186750216103a251d4d50ec214f4251855a800f1e2c00386479b0a15ae6c3841ba38235fa003c78b000e03066bd8d79238235ca003c78b000e3234645856b1909001e3c584ad08360ff429e94d50ab621dc43c92e10f8a4a5ca7093ff15b2449c0b48167184a256c050809d02161cac3a0870f0e7e187c31186870e621f7c003864701822392442d3ff15b2449c60e441b8a7a1e2ca6a841b0c1e128e43b8879251a1f1424b88e288371e2ca6a887f1216226429e855b10ee4b8441f84a30596501444e86a9246e431420d921a90ff0d1c05580a701be1d8a41fc5531f6e46fc31e888489471e2c18d94d50ab621e43e288990946364421a8099107e3ebc16744a3a9aa156c43c87c51132231425180991f5e2eba3c5c78b190235c429e85250ab621dc946875b092e35f23c5c76b0f151e6e05184a28f171484399855302b2155c4878c830a7a0ff42ad878b10ee21e462e928d25c21f1456c8be50eb6323ca58887f09120cfc09f91bf016a039c3cd88e5072218f427084d90dba13c431a86710bfe222a487c75b0a420564487833f027e46fc05a80e701be24446c4853f066a143c3c589138d620ad466b49118a4214f42ad878b10ee21e497087c511ca2b643248ce3184e0c7431a8d93042a10b4a0281b31f160a9415a490f8a42241429e855b0f1621dc43c928d0f8a2b6424b8ce3184e18d46c9842d01323ebc5d8490d827e1b8c15a45fd860a17f2485c8990429241e31187f4910b02d4472487f8a7e21fc44240f98a7e03e2482cd851b1252a468f41f1881207c2481c30d029524063858723282d23fe94b9453107d23f642a8d16854b1b7437282a491cb14f4a25421183820842152c2a511c9074639a81d091f713fc9dd48f985e6041c03345518aa23eda47bcb432a9e34f247ac493054523ce2c192c691e32bdc574948f15e923be586948f16d5065e249819691db0e940394139827207fa0cbc6dd032d23ae6af954f16d123a68a49097029e45ca473c5230a423282472cf7700ad238e6c988c51b4d0d861b0858891ab07ac31548cb86560c9458f48c986de328a461c32b064e32ba460c325064e31ca45cc1151bb5117e29e83fd08d2117a2b5c56b25311e162a88784916b116410a40b181624f8427e48af808246f210cc15b25f5076e0ed805703660862453c7550ce122862a094c6812b185c04a4141828204e4012489f8a7a1b4a44ec89d19be368c3488d8e913b4e3c670868b19b12266316863107c2224e32f8ebc911f019c10b42af85760aba446c63d28b90ad612e82b48d3f1a7c3f443d3887e0f4c221488b84ba1b9400848898a7a3832443c68b09511c5638a872305151bfe37f870b051522163a888590c92322c91c8c6e8fe742641d687f3247521fe19a953490df04f40a18067012d0ebe6718da5291e369a08bc117075d216e00d849520c521666c292391a3d215e70492391a890df632b837c909f0be4685484da50a125a1aac30706a91fee2d387fa883f0dd420f4847870611023a5c3270e951fee3fd94089073150441c47898f121fd241fc7c5251520e629e8b46906f0cac1928d569063169c34bc69711661f7a416c73726152066195832916c11fee44e87fa87bf385424b8df082e305c41ef41bf82e206fa003c171000d1e360b8878c8efb05c43be47fb82e2215a3fac17110b51f7e0b888588f1305c43c447d582e24c6a3e5c329064e2bc214ec54b0f61022e1a181590c6e0c6c0f38e8523423bbc14e80b103923dbc04547b1865e04ac08a93e68f5f0d0c32b92c88e970c9463b45d58c861d2c2ea845c8f570c9c2de47a598960f246ef456d8ada43623cac171062621dc43c928d252e522c492952d0e8219cc2e785a70c4222123c8c25d04dd1e3e65c882718c9082631382088edb0ff487980c30c924f6a1bfc31b034a09741bf472f834a2dca381c64926311ba61958305092e092494240f78a46111407b945c8da74bdc96c85888da311a432495108d9b0974355c2b72a15068618481a124ad0dae19e8ffe86d314c43e188c7106a3a721b3c7d111b224949a583638d6204940d142db86720adc1b541718da205c416d86e914290b6e366817106c614941b483670d561c3c39582db05ae006450d46ab8d9a05c41b1853d14da27f43558a5a8d9b1d6c36646d18ec21b3636681710e062882340c7c310ee231c21a8fe70abd0986130805682e30d8c292836906ce1b44340872b0e1e14f40b8818312091b463af81710d9a060c490468182e2060c48d417186c614942a086d30d021b442ae872b05b621dc43c8f4d25261f140928171143604b47249329153627444f786e303451a0636983630a821b342928ac10e561a0443c889882e30d2c0b6817103111b4e1b185250da60b5c36846d386c614942a0855d10f21f140b686cd02e206243af9127151d1b361b1853f0a4a0da41b3872d0e1d129636986cd00ad0d8e0b884a5155e29ec39783628e3b07b416e436382e2)))) (q (q (ReplayFast.packedGroup 6 0x60c49b882716190b7e02d856110ee4a34290849703062c4c07c8b4a80b71da4290816d05be242c29082df0b5a158443b929326963cd402d8521066e517437785cf10f24a5c3e2954f024e262447345adaa9e31f216fc56110f24a5c3b4852104d60d741af82df0b5a553c6b045ad8a421f1447f954f12650b7eaa788fd1ac2209c669426b8a420ccc45080bd0ac221dc94990f329de21e494b87c5251a47fca2e85cf10ae553c2d6812713be1acc464422b8be6158443c87c510ee4a3400381830ed2249c115826b062e0adc4a182b7062e1cc2135c56110f24a5c0c18769126e23bc0c1856110ee4a3424b8855160108ae2f9856110f221dc94980070ed2249c29090f3127a25042b0887710f224f419988a1252643cc9468339291608ac1af82de81eb158443c87c510ee0c5486c954d102603d4339826b0fe10b7e396884310ee15d412982df062a215467e493da52643cc19c8769062e0adc49e4943926223fc5b647318f8a060c24b873111fe2d324a0c85519fd24f612e857504de38322f9c00703061da4003835f0ac221e494b8927000e25042f9893c9283158443c893b10aa0c5c63645f38ac217cc43b493d91e22bdc18b87908be70cdc2f9493ba52e33246639483291e2fdc47f8c6c80e703c4039808c92730204078493790aa2c2a49ac0e722011cc656c8ada8aef158443b92e1251a14fc2ea872d066e522c49285770e1e18fc33c81270e6124ce56c8c1692632b64573492f822a32da495c53d0c1d249e3b98006924749c490382252231242e63f954f15f1232e43f890a8c1f148430747498652232a380c31f25c916c638085b083170cf40c54163860e058a30ac3290c2911b618f86350e9111ae193832518e103de0878b4281830c9c195832915f1001e003846d125e1d846e8853f0182248c6e3400788da001c07b846b124e324429e87611b5e125c46f88430b1236aa494cca301865312381c63d263103de495846d0182001c49784650ec224a43818dcf1ba2180c07b47038ec214f418389310a7a0d8464c853d06c214f43818dda92630c1c65087031bdd24be495846d0182249c6e68c971b9e0c9ca668dc6924f24ac23680c10a7a249c1698327193e32843698c98925b0c1c98c492b88da03044958c97064e16a46e3492b81821d6c4938929864e0cac65149278a7a230a48cc5250031230e29284a288db11b400380c11186246207bc30901ed230e234876111860c1c493846f2805249e3b088c3124316a46fb491988da001c060846912320c9c6558cad2382329248cc30708d216a41a88df708de207a48bc30708de0c9ca01446d800e03043ad8469021e230c49040c1800e03042368d7108d6358a236c46d08d23592489c11327cd112618a844910f10306003891301821d8448b86030ec211942348d871906362418a833501ed030600389131232030248ec1bf046308cc2298230923311a4323441b88363612489d1850eb6244c48bcd7d19020cd46b886490a4a5172489c0070eb611a46418d890a7e14843b58905067e04fc562891323fd16b62a085770ab604ac43b85ad1a85241e56c8c2691cf225c33988c9886a3a74050809d0c3e188c3c4488f83d207ac205483f86362dcc41f88fe910b392457e4007800e461241fc1a5059d1e6e62c83c91bd91cbe61383c91af9126ea6a849b0e5e14fc2af88790f8a0de44428d72893735ec6d38d91184a14fc24d472f86f2364a368c1150699184e1928ac8893714843cd425b8a4a158443b8879251a1f14a7081e51afa07fea548d1c83cb2b646059239184d03fe56c8e4917f5001e464800703ca07fc12d8ca301fe328212dc32704b6126c6e7425b8a7a096c309855f0a4630dc3748dee8c2721dc440928d0f32125c2fe8c3884b714f419385250abe21dc43c8881251a1e6424b95391bde2f343978cf483ff0794464800703fe32844738c970a7a157c43c8881252e1e643258c71193210dc08b8c9f055e317a0ffc1e51192001c0ff825b185e0924a89425b864e096c24dc3092a7d096e29e8327186e0c141248ffb264107fe0f288c9000e07fc29e8dcf06f2371a0ffc525064e157c44087992a72526c43f8cf31796069448541e5800e2324256883f03ca07fc48c85210a7a183c43c92970f8a21dc970928d07fa2b64941915d17ee2fd44a7810b2a225554a5885d5290218fc33c8815120d07fe0ff861318860de461d41ff864e0c1c290853d0da24c84124849a83cb20fc2908917123a148429e860f11021e6443c92970f8a21dc1fe81f5095a0c1c941950922ba3924084810b013a249c39594811f76192c429861f0cea20540f2825b10260dbca988c6d027e46fc0ff80d1111d249e1b78cc8923f0c6c47f491997d60f24656490f98820f24704483f907e245c656837919492396a9e933e907f148429e860f10ee4b8441f88810f3221e43e288e5121d126e624849b0ab523263ad80071232247c64b853d0a4a157c44087991191247e1938525123e149429e855f10ee21e494687c5092e22e494149198a421d6c00389191186247a491c49b0b11247e48f853f124316a46fc491f860e551a48eccaf123714fc01a855e923314843ad80070a7a183c43c88810f8a1e64472836f22ba32da48bc3270ac2245644083071d592446292878a921f20bc8ae8c7491cb14f4471c5210f17) (ReplayFast.packedGroup 6 0xceca0389128caf1dcc292853f0cae1cc42ae46578a7e133c292853f0aba251443b425b8f864a4c9468f352916114c12d40f98eee03e22bbce4915fd0de67248cf081f3060c07c425b9b9e2cdc51f8c2f0a461e5418040f981ea001c3b485ad0a7e1dcc25685250abe21dc43c9293251a4a5c12d865701f24ca479a948b1a76277469c845706f2225c344857681f32cfc07c8b108caf14fc3b985250abe21e43e288770cae1cc643c8877056e4e9c24e8b408caf1494724894515fd133e5628afe84b703d40038dcf0e622cdc6e6948f274e0adc67440f584b603d4003855703a3154c02a86570eb60d0c0ac80d50ab20e84a5781ef099e102c29b81d092a3122442949338356077a2bcc53d0a7e362212dc0f5000e03548df891b04b615e4234893312a23112499c32b159216a461d457984b6001c07a80d5237e246c4a989550c2615e44994955982e074c62449538a42544424dc63d0a05096e00380f504b6246c24d84690ed603d40c18c1b0792361a24dc00701ea060c12d891b0ed6126a48dc0d506864d1a482c08501e11c06290893b1b12158643c892a84b703d4003834301aa473409e8137237e14844a9870104b615842348905123625463098d4692370cac5644905860e25422b0c521120a0c1448d856092930c94a92491b860a148429f9548920b246c60b83071291096e00380f5068603548e68137027a254c3808183237e1484482825a8e0302343804953929a03d24a8cc450a7e0cac00c494d8306252e2ab877a8ac354fc2b0832510f21f14499479b8f3638d24a4c3252a7d24162348904928f1954120494586be4e9a4a1c32b16d5034e06780d30049114622884b681eb03d48c247498ed621e444089430f321d2499e49438f8a2cac7c188849283150443b887911024a4c3cc93290f9e079c6958d29280e0b84961493d9f1e1f0a49dc7c51b4e3924961831b19c524de56c8c2722ba3122424cb1529522d5207ac77701e9205e43b887925261f1499489328ab7150429088171092156a494ce4915b23012487cac5161521b62a08ac481eb001c3b480f510da243c3b98b6c921f14fc283868110f21f1456c88eb8ee62b923f8ce4915b22b4a283c53f067614840f3868110ee21e494687c51c921fc448780430a0e2c7491c88ea8a0f18d4283490f95f648e458447f18fe21bf4585486d800e1da407a854110da243c34088790f8a249e56c877318b5243e00380f50ed221b42a089272526243c99485210aba21e43e28ad90ee63052493c5410a42244e43b855c921f001c3b4886d0a824e9c15b85210aba148443c87c51c922b643b98c0690db150419d852103ce1a0443b9407102f21e43e28e4910ee4a4c99488170ee6358240bc7f10dfa34623f8c4f701be1c02340c5210ab919d618a85210d010cbe7248ad9181103f6095832f122503d63bb8769000e12b407a80fd0ce91aae29083c927221e1c5738ad30a7e52a42ae86ab15a91e1e9c883c906021e1c43b887918122554949928d0f8a4a5c9a5948b124a04a409387978b9e239a33ac21d07920c548e093910cea0c5c3c38ae7124e2b6c29f825d056e542c3074787a722470418a83c90e5614842a083012a9e21dc43c87c5252e10d40b388971d3a0274209810902161a14343861f0e1e205c248866b0f0e1fc460b8337102503f618c892901f903d639d8007067612b43cb879b01ea243a33ac52118122ffc4aa8ad3088a0ff423486230aed03f649e856081eb11a41bc853f0e560ff4234860f10da21dc43c8ae325264a3494b94b1062a0a6419b94072696249444b867501fa12440f080f48f2f1e5c18c89290c1e382c9ce8b4a92534b0c43c49278a422b6c5718ad508d203e247bc53d188921262348e0c8ecb39245fe475f8b1221240bf45ad8a4a37b45a1854111ee157443c8585252e523c24e8cf48b0b1dcc3b48dee80b7392462f4007800e016c2c285ad0ee632822d6c0070a4a060c003805b0b0a16b43af876916860ccc494475f9ba21d7c6e745ad830616b41b88773168116b63b98dce8b0b016c0038585192e14f42d68769194516b63bb85230e76327c2ae94a910ee21e46389293251a4a5c2d6934b124a523c09286b10346317a2c2c00703061614003805b124e1614291800700b60ccc3b287691251249e3b48b428ecb1da46e84585800e060c2c247319b9a52a46984585800e016c3bb83350a461cc42c28b368e630cd429183711b9a267418091ff1e9a34c443c86b1024a4a5c0d1948f19d1016e398805b124e001c49b8469195e32b43b28183127a32aa49bc73100b6249c234893719591cc6003892700b61cc43bb80068e6311a4290893b0e621da47064731830614fc5a68ac50e6253bc8ff836319f924ee0c1893b127b11a449e91c1168924f62908541089124ee290846f10f21e5c2ae49378a7e1484224c4490ab923f6662948317e523be5b6948315cd228629e853f169d215e664948317ed1cc6aa78d448b5b4a5c0c188f1062e060c15b825d04de2bda16fc5210abe21e494b8cc9198e21b4485882717ee31b418c82b71275016e003877700b508ae3188edc80b708ac0038769124e016c16f85ad03062be22d6c52103062bac07c8af485bf001c493822b05be016c2d68183062e158443c87c50ed22db449885f386be23fa2d6c56110f24a5c3b4852111fa)) (q (ReplayFast.packedGroup 6 0x36646c0867507fa11a4307928d25c2175422e846110f221f402f87c5252e239c08590d886f30de420787db10ee21e494987c529d202ec483440fa94e0ebe60f8ad90f8a21e41d743798a421dac20787db10ee21e41bc84111f1e24ea207d4a71b362c946cc867525263e3c7f78d22865f02f42908007065e05641a180d5081e529c2ae88790f8a3924224890719c6079c28b884488931484a53855d10f21f1456c8e4910ee4a3406a834302b211242ad94e110d618f4120455b83ce211431e886b19be145e742831b0a0f3bbc0e444499b2e336c60f94a91d0a0c6c0f388451a4620b40e4440f83060cbe05e85570312001ca91840f0fb611243b988790f8a2b6494b85210a0e23bc1978c5b093a205a283c3192586156c5b644498fb621e43e28ad910ee4a3429081e5116e112456a87f104ba0c5c15b826f11d5112618c92c30a0d103e0039523043a14842078e2b158a157442b8d0f10f2097437e83170f8a1aac493440f800e1dcca91821d0a42103c3d2855d10f21f1456c8adf0f0e3132207c33b2a4614840f3840f109e1574a548877280e2c5a207c3192a461bf4340887710f23e3c961890e83cb0cdc3f140bd817a1dac0f243af8b12362a0f2c007017a0ebc29081e512521f6c43c87c51c92060c6d3890719c62dcc0d28bb083cb001c05e83af03ca103c3ed8877251a22dc0c18c6f092e347a207c53f000e02f420783ae83cb14840c181e51b36369c3ed83150e5e21e43e292971c92436439f8ce302121a1415d851683cb060c379852108921f6c43b8879251a1f1494b8e4915b2079461293ff12b62f94ab184450e7e47fc30f86230d7e1b1434b41e583061d2464681e518b91d260c1849719ae0aec18d88ff1b0d112629f840f83061bcc2908d9906c2103c6c044118f8a2b643bb8b2b15ae079444243af8aae1ddc0c441e58576247a05ec0bd0a42001c0f28183294e157443b8879251a1f1442f83af0892366c6c9848b022a449c21684a705ae104438744498306112480f945505a6449c64244498306321c24b8d80875f148400380bd03ca060ca53855d10ee4a34135cc8b1b4a125c6c241e58aae068e3b98188817b001c0d1852104d602f41d7890b11e252d443b8879251a1f140c181e4875f02f4224879a84d714841358749121624a4a5a8879252e060c6d3883f075d24a60c18d9a921714fca54855d10ee4a34485901f030631ba485c1831a451d263a484498a4214fc224855f10ee4a3448588b70306349a485c1831b2d09ae290952304d62b142ae890b10f2215c3988b0d16da2cb42f9c31b0be5215e6ab954f16c109ae29088572952157443b8879251a09ac917901f15d509ae63b8d55162e11bc1354857909e1f6c43b9293251a22dc05d8b1a909f354c5ae8e2926524a4c33a41a3800e068c29080bd109e215c47894b510f21f140c1890691e338b41e48c4e90af148429f8ac50aba21dc43c928d0f8a2b6442b901f17ea2f8c24e8be490af060c60f484f8a421e943ed88790f8a2b6449494e1093a315a05ec5212a4602f42ae887710f24a4c3e2929712622b6442b942f189d02f6290884f0aba21dc43c928d0f8a4a5c56c80bd245e407c56840bd95b2148456f8c4d17de25cc19b94c51e9a249405e81270d6a239a427c7a50fb621dc43c92930f8a02ec56c8ae28f4b1e9471441a3929a068a3cac53b0ecb14f4700474983063692287c1830ef5112629081830892368a16fc6b723fd068e00395230a42068c16f8b6d165a2b142ae8319161a143c43c42df800e548c0d1852105be157443c846f1c5a3324398c3330fc50b7e0039523034614842af887725260b7c6cd942f191d0b7e29095230abe21e43e28e4906320b7c19987e31a1e143c71641a38a42068c2ae887710f24a343e292971c921cc43b2901f15da2bdc3a488f08ecb2c945af874916091cc65948b690e922c22287c2b711fd068e29083370fc6143c3b2945d158a15743778f4d0b9e21e435886b3024a049c09487c5252e11bc39881a31b311d9629083370fc61d949a0450f8a420cdc3f1855f0a1e39f443b88790d62173c94987c5252e4d2c7248125024e04a43b286b30e62068c50388e71b311d963e2884f1b2e38a43a4c2b7123d1cc668689c311911b0640e836925d1195e1928329162116b61948ed886fb5354aa78d1c83a30c1c292854106520062095ce4919a9001e0e8876b000d03e66be8c191ae614fc3af4007800e07441be80f501f204ac06a91bf0b5a35f469e83250b52376a2d6c525019614fc21ecd7b06c235ca1bcc9410e91096e29e801883ff07fc6bc41d18aae001c07a80f904b604ac1a180d503a246fc8e68d7d1a7a04942928307064a20bca9f95251042119404c87bd28e603c214ccb43087a34f212dc00701ea03e412d812b01aa46fc292853f0aba22043cc829929520dbc68e429991021e6443c87c506de538207bc0f71641096e003891b0257461407cc777030603d407c87690b5903e60c1877301f2001c07a86570a4a0cec10e89130e62096c1bc82690eca04ac6f5899d1a7504ae19b821d02562674a2e83010f2a5312095c313149a34e40bf82990256231c9ca8e9d2a5a1b1c36085a70c421a5a3b2cc35133a30321bcc3370a4a14fc1bc8765133a5174a62855d1a761e564ee84530f29244e59f94a916211cc60f385250a7e) (q (ReplayFast.packedGroup 6 0x230a197c37d16410a66291948080b700d43ad805a83ff14f46e440ff8a4a014c00380ff296a21e43e285771c921f8c169912719d503fe59d854101fe33b202dc299000e014c01a812b03fe14ec02d8d7b11860c9c1cb8ca080b7016c01a82990a4a001c029812b03fe52d443c92970f8a14ec18a8e9d05520cbc00c8425064e20d41cb8be8865f558c0298d7285af0e84078812528e5016e292800700a600d409581ff296a21e43e28e4919aa0c1c14c853b00320c9c1cb805a853304ac8c242399682546c6bd41ff8a4a37846ba830903a22cec6e4853d00320c9c1cb8c9a82571da401a40ff81fe0be208dc53f06621b2407b84f50ddd03e629281e481ef22dc097840e806b1494003805301ee00d4a5a88790f8a4a0c08788b8806b378c29f8dd3006a162207bc52501f21dac08d853b01ee014c0c1843c81f3014c07b811b0256253439994b510ee4a340c18d7d1af207fc80f825d19020f6c07c41cd83da0092095d4b510f21f140c1812a823703dc0298007030635d207fc7c510f216246e940f781fe014c07b876b0a4a52d443b887925264a343e28e49023607345908b4316820c5c11c88b7162108e615d8790839b52d443b929301761ddc6be411b8aee02ec67a40f78a4a046c07f80530ee603da08dc0ff00a6149408d829903ca244a08dc053000e548c29281cd023503de6be81e501ed073612e94b510f2155c3bd8317056e09bc2c281e51681046ea5a88790f8a21dc94984cf0176392467a40ff800e548c0298de30a4a35d40038053167603fc3bb8dde81ff0cdca548ac50dde3d3469a836319d9032e0898238817b0ae4824405380a61d6c05e405380a61d8405e40538196073400380bd05ae03fc20983970a4214ec2ae88790f8a0b0c0858ad910f61ef494b887710ca4b8447e8beb129e2fd41fe872b023620f4343832f0682055422f84bf00a61aec47340ff81fe14f44718449072f03543df42d5864a0b547e941cd817a1d6c05e876103990e56193953885af0e5c06541cd817a06cc2908007017a032c0e6853b0aba21e442f87c510ee0e5420982d71969104e19385210ba90e5600380bd019607341cb83950a4214ec2ae887906962dcc209816f107d104e395853b0a42157443c929729021f14a8484130e1e123c941810b1c9211bc43d87bd10ee21949708c61130a0cbc1a08155097e117422f80530f2d0e562908394872f0d2c8c243958a76157419387c0839b1d840e685210f5e0e542348dff122e329a1cac3950a7a37fc653830911c90e562af887909464a5c193874b19761e3c154c16f16e507360d981cd10721f2c00f41cd83a22d7a065c0cb000e073415485210a76157443c87c515b2148429d855d10f2217c3e2887705ae30721a0c397072a2322197c12509620e8405a845e8553307c1978ad881ff30f41e48dfe819703fc06581cd017a461400387610a420aa429d855d10f61ef443c875b068204bc2ad8555068e05540a9807502123be481c86690cc63a642898ebc8ab720fc5d74341907e34a2154c75b1b0214f430788791b321d8441f41b383ce517a07fc1cd019602f400380ff017a1d6c290853b0aba21e443b918502de217c3e282d716e636420b7c7350636151c0f4834104ba05647bb81b303620aa416e82b481ff03fc3ad8d9881ff360429e83611b15032e06580bd000e073407f85210a76157443c87c510ee4a4c2ad80b501aa05bc442455b83ce1b0a197c7c50ac236020e6c7690179032e05e80070196073406585210a76157443b88790306217c3e2832f19b20b5e2459127085a045416b432f8a4214ec4b241cd830603fe66d80ff10a9032e29080cb0ed214ec2ae887b0f7a21e43e288850e624f440898c5c8197032c41c8680819721dc43c92930f8a032c17c8b04819714840e68469019507362a08521065e43cc065ce4919f1003e15c8947256e003c16e40bd819602f400381cd0ab6148429d855d10f21f141a589368ab7313c3b28ad90f8a21e42c48e14839b14840e6855b0a76157443c87c5060e449c25183251a9d156e41b85ea839b14842ad861f0a76157443b887925261f14a8d878b039a1ccc12e830702d2449c04c862307b632da311caf905ce4a9a0e6c5210a76157443b92932a361e2c43c87c504ba0c6c1838169013219d40e6825d1992188c5c941cd8636079c0e683da8ceb09745b68acf0c470ae4137461f83a22d8430f86751979187e19385eb8b5238522adc5210ab617ac29d855d10ee21e494987c52a36187c311867581aa13da311ce491619187e17c8c6c8bd714846878e490f8a21e44958e008ab71484193855b0bab14ec251455b8b7a343a28bc2f305ca0a2a257c7ef0fbd11265f783c91975032e05e85210195001615f85eb000a12dc38e92b685af129c16b87b688231064828440f8d9221a21d7c7d50f650de608a8d92865f20a46324167916e2bac80f8b1a81ff11a46c040bd800e02f419785210eee529c1bc8167075e1f6c43b8879251a1f1407f8907116e302c15d825d0ed61cb43e28ad925c24a3429093ff184a05a4222846f04de104c17288530ab218f460d887d095e11720b3c37901aa0d0c0ac94a70a42079c3b588450e0218f420787db10ee21e4a2e928d25c21f14169887d1c92059c362810b0a2e4a5c3e289b319c2335c473846f07fa0e5c22e440f940e) (ReplayFast.packedGroup 6 0x3c0d1815902d60c7c3998213042a0a1c44780ab02024cac28d855303271bac27594f481ef003c0d1812102d61d6c1528245059e18d418f844b0362064c14582eb05e6097c10b86cb014e1d8c20780f6832704843ad82a5048a467c084800f08da14743ad8193175909160d1816b001e0c7c399825d067e151c0f4824504e606c42cc82dd055509ce0b581a3067e003c18f82450e66151c0f48635042a02ac16e8273052e13b2152cc89198609c4658429782d61a8c34e81a3067e003c3ad863502b20c7c15a82a5071a4e9427589350ce109ce12e828105550916399831f0a8e07a419f825d0c6a11b428084ff048a06c416e818101a223e413e82aa848b08549a980ab04890486007816b034a068c0ac831f0c6a12847d787191eee09cc09085fb01d255ac3ae42738c6a3ebc05581a50e3211b474c84ff048b4cac06f8180846f349477985a91a91064e2d485dd1c3505ae3b9800f02d6246c0c440c780ba0ebc063416b82d6322466e8d770eb636846c1852f008a39220b5c193065605ac11b836f103a0d9467d4237865605ac1959539103a4a3424b87291b95064e11b832703261d6c68a42378eb6330a0c9c75b0e5237a20b5cc9d0e52319a007c7730eb6003c21e8c20801f064c18e800f24f61a1429a86332a2e1dcc11b816b048a367469283310d723b0c8be88ba848b064c00785350c66545c0b58237060a0cac2d483511c2e352440e86b9251a51dc2a48df282d708dc3968193063a003c93d86850c6611fc29a87730e6609cc6c681a303e6365418881150a56151412283eb10c60fec3e6816b088509ce11b8193063a003c93d86850a6a18cca8b847f0e66068c0f982971c2e09cc7114297865617b42d48e0e846f1d6c3b98e1b1b4208dc9e985a8846f003c0c9831d0eb618cc70d927b0d0a11fc29a8733046e07cc713827382fe04542959022846f1dcc3ad8da11c36521c2d44175866e1cb40f186490186200c0ba823683e7151c8df80df01aa07ca007c773001e311c0078c210eb63154138c32b0b51003e3b5800e83ef137c994400f8ee6003c3ad8da11aee36740fb8d2506621ae49af8ad881ef36846928d950a8a03da0fbc00f03121d6c6d08d7703ee46fc06a8d8315b2011464441f7801e06246bb875b1b4236546ce8ad90f864a34435901f0c7a140c644400f8312003c19581f706160c14007832b06a22074946845f0d7251dc2a4827083ef0624007832b04e607dc06a91bf052e0c2e5648de4852f0cac1828351103a207c94687c528aa2b646ee42738dd20cac138cac91b95003e3ad815903260c74399827106464f4c193825d0a8e330c87681ed01aa003c5ee4123866e1adc09142718eb62b246f441f7959232720e9c0cf295d066e10c82f083271dcc0cd8c210326107a0cdc1930336337466781d31a05066e3b5819b032634942288d9c8337064c3b582cb023e044c77a819b064a09543ad912f03ee207c14b93f91c35066e089811f061635646a4868f271209c43f291390f8e117403a84f11016181c0cd827283ef0c2c40481f71005117e5648d3683271dcc0c9440f97b22f742f68bd685ab09245c6419385aa1dac0c98d9d031203548df840e83270c1c16a81930312035428191bf0c7a4dec98c419385aa1d6c68a8e31031203548df8e270326386a1a4c54d0ed90b563b5818908be0d246108cdd1912367418581e3081e360c3248549237e02d419a8cdd023e363409c868f0fca4e2436585a50f86009c27d928d0fee4b842308753046e22a4231415382260b540a9434986560d2465f8d1118a2092437c852b1c2d0d26195830706a220749468349236a2fc21a4c32b03120d242d48cb086930cac1a8881d251a515419f872d0dd2078c1248dfb027e33ec37c881309e6094c1a4440f881e337222fc75b1b42330c62a85fd103e1f148ae8e1a88bb2e6c12a8ba481ef36346ca848b01ed0b5602d82d50f7111463bc8d8c881f103c6ca43418682015a224c54b0b59107e6098325083d10f662a832b083f16a46234413867a11420cac19506a10d8e1fe836286ab14bc1aa440f9b1a064e24586d6832306440c9881287b7122c443437d8c4e520c75288ce86c7150ca4b42958a4e0ff4233841e82eb0a540ba4341867a0afc0b0941c865f1534396895116f908e611c83a88543097414740178492005a11cc59b03ff178c120412b8012036a07fc68d02c5032e04284e880b7032c724405383fe00d43ac805b047204ac0ff873b01fe09a402982a085ab13d494f42a1825e14ec3ed887710f6220443287bd0f261e644178d790d7a1bdc9548f49097e1bec25d8155022201642d083bf091e01ec34c88b30f45016e11c812b00b6014c68e83070fb621e43e291271a6508e6095823883ff07fc3b080348473016c02980071a6a35d419285a91ba507fe02d8053000e04ac0ff8239025e1494a5a88810f3221ec3c987bd10ee2194406853b02a60554015832f0dee0b5435e8d7b097e1bec150868906c50cbe1a08d788473014c02d85250256001c01a81ff047252d443c92970f8a14ec69d8d1d2902230c212846b106a1ebc6064239a96a21dc949853b04720cbc1848657003107fe69a8d75064a07fc46143638bb201941df93c081ff016c029800701fe060c1be853b0b0e0d8a1becd350a4a33b43928d7486c7333466a8341864a))))) (q (q (q (ReplayFast.packedGroup 6 0x52a4637833f04ba46fc0f9888b0022033406380a70746091212dcc8f0a7e07ae1b08c8482f3060c0bc801903d6335c29e875b046233820f5c18303d508c61b08cd883d705e400c8ce319ae14fc24b88df1086162466c41db840e2fe20bececb038105e60bc80190462014c0c1875b0042076c0b787610a4a191c29e855d10ee21e443287c502fa20fc6948d9103d63662118c7610462014c3ad816b0aae13ac12d425f8bfe3b4212dc18327fe149423f86470a7a157443c87c5252e449c0b48c1d1b22026474e861d106a081c22091ef23220ae471b42318ec21d6c0c182311b0e36449ff853d046f1ea42c442318a4a014c23f841b0a7a15741b0887710f234846c78c1d0fee1f1494b832d03c6436421a88971d3a042c088809b0d0e1a243108835037e08c48e9421381de4cda0f5c48b03d304bc35e84ba82fb363c4628da282f300640bc817d00a614f429281830aba21dc43c928d0f8a217c24b8d9302fe309c3f4863908fe1a148ce8373095505f60bc801902f9063e0bf8c5a82fb14942c681830a7a369c1b08d9282f300640c7876b02fa0cd429f80530a6a0c7439985250306157443b8879251a1f146c28d7f10b2407c0bc847f0c6605fc0f98c3c831f00640be853f0306361c1b08d7e82fb060c6c441438a7e14942ae8879252e51743968315088a1cfc1ce87fa8033050c00c817d18d2043c636875b18d64704631417d8ec2050c00c8c6d0a7e1dac635816d86c2318a0a1c3270a4a0c1c12d8327003216a467b40d786c23422063c0af0c6e53f40104019803205b402980d70eb6035c063852504be21e444087c5252e1e64941882f148214f40a18299086e109441a8c7505522fb20a1c1151969035e0638213021e32f2063c0d70eb6035c0b58143018e10dc94b8272818f035c0b5830718ea031c652414381ae05ac1838c7d195a031e19280c681af1bcc1a5855708fe035c18d8637015e50ac0538faf233a1dec17982ed03d2050c240927b239a52340f5929a81af11fc0878bf701ae3324399831d0c6614d40f99531031d035e2928caf01ae14f443c84250f8a4a5c11b416d80a600640b6817c84bf14942ae87db0a7a329a0bec17d0eb61d840c98cc504670d84659417d84be1dac06b88790f8a4a0c08a83070a4a32dc65a817d088a08cc41a8bec84e7149440f8879086620bc639416d803205b40b5875b0ec2331463d8cab064a14f400f416d803205b4157825f821e331a0b6c01901ae54c448a40d78a4a179c2ae853d195d006600c80d6818f14f448c4019818e0c1c292832704b60c1c292832700320c9c29d85a91be1031e12f80c70d621b7c3aa86d9000e04c423f8307064e53043d640c784be001c0ed847f060e14943ad832704b63af431e816b0a4a0c9c0b68273181e351412481e30d820d343fb95250062042c04d80c684e73af431e882f10421ef440e87f70a4a0c9ca9280990b520b5c61d80b504924e2a0c7c3070a4a063a12fc3070a4a0c9c0c7c10f0b52006429e8df881af063c06b42358a6e1262115c53d1bfd07ae23c80d10d960bc442341db863650ac0f48637014e11fc8ce80af045623540108555068e0f843b18459048a1b2c1e58344831f1d840c741938a7614f46fe418f864e244429e85a91be905ae1a3890c81af035c0b5876b064e063c2d48e1e831f1494193805302f318d4053831d015e1fa4010847f285646741158faf09021a7413f81eb2842076c2fc819282d705ac193876b18b209243688e1e82d714fc183876b031e0c9c620824902f1035e029810f02d60c9c11a80af06360d2c2ab863708fe50ac2208f7b014e08ac17982ed03d607a41b980d70cb617842f1877b048a00dc12f836109f212d212fcd4f02563852122c7630286138424a86ca846b0c1c2928889003108ce05783070a7e0c6c1a58557285608ac17981eb0e06035e057847f0c6e110401090e90ef617dc383871301ae015a0c9c88d21d1063e324859282d70c1c0b58193031e316c1b08c48831f164c3248c4306c230ea0b5c32704920d34085832704920d3408a816b1c3e17f441188430fb60c9c124834d022a149440f87c52a12026c018881d0fee4a340f183df055e38846a78df90e564abc1a7853d1026169c33b8621123a4c820b5c5fd1046210c40e928d092e0f440b58e08818f08cc11a818f018d08de41a829884271f6c43b8879251a1f141b6892f2505064e29f88f682f31494272416b8ed6383429f85891bed04ae29d8121864a007a083c47f015e18dc27e40f788fe3cca055d4d1212d01ce025838a8017002c095401d810601fc012400f8ee601cc29a800f0fd218e405781890eb605e410a82f305da07a4083869f014e09fc142847f1ef6110c28880ab003a0b7407b41078ed6003c039817903d602bc31c82150eb60c7c95c87e908fe467496894a508b2196c30390e880e7003c0d1891b0346060c3b58072803b056400e80ab03d2050a07bc6eb09d6097c6a8923126e23562055c1070d960602053c0ab1d8d01ce090800f02d618d43ad82a5048a0b3c11b80f70e8a09dc10981b12832068c12f816b001e09dc18f819305da085c0538143291a023436580ed01d201cc47683a709e24f1ca7a419384be068c0ac800f003a07a444781430325097e375936309d648c20c9c1930aa60564399851b03021b2c24a81928427) (ReplayFast.packedGroup 6 0x10c6718cdf0fb621dc946849b10d50abe02985870032246c02180d508fe14ec25687db0a4a0c1c0878879084a302468c87c50c6605a404c81fd01e2110461580c483d707ac6c242ab96022c2c44f8b0282e305c405cc457017e02e4429878d096619e424842998c6e008407b80af23410a5e29483da8427152c2d5403b8076084a063c47f018d041e29590ee81ef041c07b428b814e319a003c269000d09fe294869284e7056c42d425b826e21ba08cc30d0a3e04640b64211842208cea648203217508468e382fd241905b62a0816d0ab9078e0539389190903ee07d8a8a82f34e246bf414388163d7a07dc72d0739022e2a088a08087014c2ab8269000e022c07d81890636079c19d8043015e0b9c10840fb84fe050c07d8269000e1504291855d10f20c5c3bb826907321504291855d10f24a5c43b954f0e560cec18a83611d3a225c6a58c110c4a188434381790ed2353a0bcd28d25260cdca03934b291624940f081270b9e0e742578812828703ec3bb808b028609743b482b702f208cc5b541798a460c5c04595330a7e096a0a1c77701161da40bc91c103c60d8207dc76901f61dcc134800704e60adc2a085250aba21dc43c93a70f8a050a139c0fb0ee609ca07dc773011603ec3b48b6c81f7022c292853f01f6157213fc08b2309033e0f680cf080e02a404b425f85e211020f4c2f1091905e6292884916b105b69c18878823714fc3ca408b80a607a413480070116181416280d50482197c155408b88fe09a400380d5011607a41a1811b02da05e438b823d05e60b94157808727960b6c147417982f2021c9e5881b21fd05e601f803d02f105b608d81e908fe09a400380d50686020c03f803502da08f40e6824104d2001c38b87230caa097c0cc870b04cd05b6134800708fe03540458343051609a400381e90236020c03f860308fe035404587770ed60d0c34286a10d3606e40e4855903a619c417284d10c3a09fc08481810a72149439e855d02da21e41839382823707a416b8721023505961e383bd24bd046e134800703d211fc16b87170576035407880ad006a0a6411c80990a4a022c3bb8761068608f417982e5023638dc14781092656060429c81648237155c274952f02360a5a16bc269000e0d0c04580d508fe0a2c134800708fe035407880ad006a07a414c82390aae13a404c876b0ec21a8434d929b039215640f7871304f254bc338861d02363e1c6dc429988fe035407880ad006a022c1a1860305d60a6439183f907ee38dc21d8671047a43e417982e505ad0a6606a82eb08fe022c1a1828b847a0bcc1728f45053225ec71b828a85d71a8434d818e82372e8408d8bc085bf1404a3242db81d203ca16bd3cb051d0abe01f94da82cb157443c87c502c90aae0ee81d701de03a404294fc806b03541a191cd027a04dc3b182f100690aa60408932854b0bcc172934c85334d349ae42979ad2043c6dd428b91f60602011c34302b2079c742831b0a0e008a0e6c1cd047907a60f48052850b07bc12141e984d2001c06a855704d2001c0f483970a1d09fe286935c84ef0e5c3bd41e9863a49ec351869d031f0724120417989a208f20b3c07101eb43e4281403583da458a003c0350032029c003877701ea0c5c3b98179296a21e43b4816704ba0adc1378b6d05be2da20b3c16716b2046c58a41678a761f6c2458877251a21940b38b6b03d22c7a07dc8790f8a2d5c0bf8ae481eb14943984007814e006401a800701ea1dcc3b480530eee103407d40f58ee62d7c3b4952306c22d42003c007081a03d20a1c18f1c41001e0538035000e1da413f40fb8666150413b8523298a1574aa780c310f24a5c24e8d431a8e277c07d88970bb647fc33986410c8a050a13bc52506661504a62855d2a9e030c13b887684ff1dcc2928333298a030c2a0855d10f221dcaa7827f04ee127469f427f8a82157443c87c510ee553c46282779a8a0b6c70642738a8214942ae88790f8a553c6a6817f18290936199824c81f70c4c07d4007806a1ddc003425baa161572003c035014e006400342458262158a003c7730ed2001c5b58b69046714fc1b08b54800f1da400387730a4a08cc450855d10f2091412d833523fe176c35a86b30c82050a12dcae70c6e16ea122c8a10aba21e494b87c510ee4a34a968685048a52a424b856d1625091645083130da62d62119cb6d0b1a2d320f1c53f16d503ee0f1872b066615042ae8f4d29521bbca2e844510ee1ad435986410c4a204c3ef80fb0fdd05d624b88d911ba237c3fc87d702e907ce6fb83711c4107ae1b88da482f3148c28f8b5682db30943af8d90814f029c0bc877318d60064574854102d905e6053801915d2074462e40a7814e1ddc01a40d98b122bba053c019006a1dcc0538af5198a150411940a78ee60c5c3b48525014e1504aa7855d10ee21e4949928d0f8a4a5c06c833904ba0adc13785751991036663f8c7d13123cd49a5948b124a10d486c88971d3a022409481270c1a1acc35a80310d121e22053c525062e2bdc57c853f295215743668aea806b461400cc183006a05e400c875b1906323429e81ea806b060c0bc801918ba00d40538c870a4a323c29f94b510f2217c0f58c8d063a18cc06c868521de3212053c0a704b63232053c5530a4a11fc64781590e660c743b586330a6a036464586a30d3a)) (q (ReplayFast.packedGroup 6 0x614595816d018f05fc0638c2482db1f0c3e387bd02e102a60038d9f1b22045407c8d6f0a560614595809901d203b421687c30f8e1ef4430816d015a02a40b884890202129c8a483c320bd05c60038d9f0a9e2df46d38171055a34a20b8c6e3046105b66c88099085a1f244208d7b052a361a090cd91000e03e46b78d9f0a9e04540908171000605b40749413008e10aca1082190b664d848a79149078e417a0b6c0f91ade048422c816d29ba10a41e990ab225644c40fe8021184905c607c845901da1f840b6c211042a30920abc6df0cb104ae2b78d9e81f3001c6cf812b01f23642091c1c90332090a07cc00702e2369c19b872d1b0e152c6cf852b022a048c6cc854f09c61dd46d181570b5e49f409286b109b6122425480f910b9055e0038da3133a34a41b88c8d022a367c241889d02da1ac44928e4d11b2236c05a87c50f7a10b47a7815682db152c08a83370b5e049412e830281f34a4c946885301f23cd2091c0071b3e048c0b64171800e1d9c6cf416d8eea368a0a5c007030a367a090c0071b3e14cca0283731af60ecc1c49413114a53740208215184a028c24390d320a20f1c090412b830a2caa090d2452826434208dc7370e72015a08cc307272e457208bc2e121e1043e2a1848b072612e207cc4572915035e26f8eaa819f1d540f883e0815702ac71c923281571a144388e392469029e00382111841022e055808b24da0f0c928408b878e5432029c007159901160228bd50d1a2e62022c68b0d1e2e7a021c0072161007e7038007808603e40c1800700a6007c29f810f06c203e404580cf0a4a01145818cf7180226f405387771a09007e0878045003e2c342a080d6821f001c02980f901161dcc0228b0b180e150418882371a0d03e6029847f000e461406a80f9062a043c08b8035015a03c401d861d0889045e087853f01f20d8406780451a01043e07c8007230a0354029847f019e011400f8d0f19c600d43f580ad19a603c41928e710c3a00ea07cc00700a6461448d80d508fe033c2928045003e03e408780350fd602b4078803b0c6633840a5956719a1043e067810f19b503e606a847f1a32343c3198035015a00ec07840a786260cdc29f872d0602517436986ef1e9a531422288770c8618fc359812708ae18943fa881510a5022e05785f0808b220c022801f0a4a0be43e2881f10f2157429e8d471056029c0c1808a814f007c2bc404591060112049d28d25261cb419b8f352696522c492819102e101161868525000e007c17c81130f8a05b443c855d0a7a01143f58b4e808b007c08d401983ce0cf441681c92819001e05380070032024c02293f9100e207a022c0930a7e0114003801905f21f1443c85891909024e02280070032007c65782f90a7a1f1443c80f8808b001c0c18093000e011400c40d9a5e219c2022c53f0efe162419a85250b7a01146bf40a78306001a049c0070306007c003801905f21f1440f8879072a364c2bc8588800f007c0498007014e2be429f82f90f8a21e406c4045808a0be2003c1190a7e024c00381210256045c9c687c3251a125c5a241218232024c00385570a4a04840d18b0a82430cd429f82f90b7a1f1443c858916461dcc5ab41198126007c0458b590126001c00f8b0d0a3e16249ef88788127024c43680a681f3162465b40938a8203e4049836106e215040038ac519ed03e60498371000e007c07c877303e6046467e40f983a215046bf80f90b11024e003809301860932049c01f1bf2046467f401f8086024c00f83970031007e04980cf0eb608ac0f2801f16162c1458087850a7a048457d401f819e1d6c11581e50a820ca400f809303250796049876915fa338466d85230f0a0792115c093014e08ec3ad8b0b04560c9c00f853d160108ee0e8822a8463050426d422b8eb6024c3b48afd19c2148c19980930ed253140618cd683cb553c665419383a22c2a049c7610eb6024a058c4f109ad024e0498523022e02c40f2819304561e143928d4a8457079408b85230f5632ca0c9c0b103262b120f2c1170ed2363a058d3910127079429282ab04d2047c02982310b0e08ac0f28093047646fc09c80e70d962264058409384d2047c3b480530462161c11581e50642024c11d42ab81aa0e84092805a81270d1c0ac91bf0aa204e4073809301be1b2c315882d0ca6197ca1c8056847714942de8ac50a7a2302115c22b158908c63b48ac50a7a361a0f2c7692309078e396872b1c69076e07180c482f3014411d40f990f203e43e2817919ad03e643b887925261f1487981e2819f03e43b081e50b0e033c29d81db0a46157443c929701f21d6c02182310fc60b4c39f8769113908c63ad831505562c220f2c587019e14ec0ed85230aba21dc94980432a3604aa0edc0f90eb6161c06780431616010c0e8876919c103e62c3853b01f2010c06b8587019e14ec291804303ca04ae1b08b0281f3161c067804302561dcc58580f91a3104ae2c380cf008604ac57e80f919c504ae2c380cf008607440878b0c819f161c00c83970b0e010c29d82af03061dac16b823100a6161c00c82af0ed6246c021818312060b5c291853b0aba21e494b87410c3a1f1406a8343019e11fc256812b086a026407884411ef600ec6158181018a0b740ed42d799c2043c68c42af855e060c39d894a855f060c15785870032) (q (ReplayFast.packedGroup 6 0x4641ed417782ee038c8b641bf801e0e2c23480b1864e02c2049c54d012506b659481eb191506ae1dd909e8353083410c846908d6112c1848448834f0f64988417d958e2e0c5d48371176105e6168831b054103e607c87f3075a071a0b4cb3f1af2182c6eb4153a3820122083c2c31bb103e63f980f907860ed484840f9a1160ef491f40d1a5ee1a2c4668861020d033e1958f9680b7054c279805a818710cc1c58325016316a41ed40a7a9ba22d204fc00f0645000617b8001050d026e0db93910719023e1ce80c3089502061b983c90615015630381dc807f0d1c2a98183001e05643b080a70302049409e813701363af444980550a0a194c3278667007e023c04f81d703b20b2c03a80e90102021406780250882458ca23929b29ad027e167809f01d20b6c175800723e1023e007808f013e01d407480f3019d027e00780f101320bc416d82ed05ae0ab41be82ea811f027c07881dd011e0704165409f801e01d4074808525da027c0588c2b0882033e0aa87bd1042127412f817c816306b4130409f8b7e015c33f80b0807f154c04d8ebd0cce193c329850511260d1c0538181026e04f40c18761001e232c43f80f1007e019c12d82170a220b8c18d82cb013e015c3548682813f00fc2ce81a90b7e021c24883b323ea4764885956d2465026e0c1809b0f5e232c04f81a901a1027e04d87af1132232c1a380a70306033c3b181a701a1026e0c18761068e154c0538181027a04dc3aa84c90762049407c822d0d62003c9ff809f01360bc423f84592aca0c0c0bc824c8137003c9ff809b0621027e00793ff0d6206ac0b4809b82fa118c21f8373103a14c4136880f064a2034a92814d053e090404d809f0c42117c343868904ae06fc11541698dbe1b640988381070605a2116c1830ec21ac400793ff04be06ae19183011ed20c0a0b4c0cf004903e600781690cde11fc24280ef2a0a08b421e836f0c2603e20b4c6df0db2003c0d5822d001e097c24e8169103d097e29783c901460e2c4a4843282d34a5c3e293ff15b214bc19181691d3a11bc1f7422da7fe559420f41ab8262097a0bec463087e192c1b940cdaa0a077415540a78ec2033428280a7068e154c81c80d503061d5433480d102ee037c07181d50c0e0a44116845909e2485c8eb90c323de48b41ad922a819b0d1c06a80e30ec2060c0ac80cd1d7a193c06881dd02fa0b2a068c2db055e11d42d440cd81aa039c07181830ec2003c05381dd05b60b5c23a814d0c3a229a053c1770306038c06680d105960b3c05381d904ea09f40d5948d0049029e0c182cf0d62037c06a85e9039e181c465866909e2029c108830108ea0c1c3d6449d86460c2c325832c82fb3be40be81d8880719c40e785b50805126e00f90f302ad122e057863708fe110216ac3c30915001e00382d4801f001c0074491800e1982247c0070d49122e00388be8913001c5ad4483800e521a240c00728e911e600393d288eb001c7794473800e2892238c00712ed11b60038bf088d7001c5794469800e3302233c0071c5d118e0038de688c3001c6e5445f800e379222ec00708e9115e003847288a3001c707444b800e31e2222c007199d10fe0038d36887b001c697443b800e349221bc0071ab110ce0038d5a8853001c6ae4425800e36c220fc0071ba9106e0038b52881f001c6a443eb800e36321f0c00719610f7e0038e1687b7001c70c43d3800e386a1e8c0071b290ebe0038e24874f001c59843a3800e2cf21cec00716310e660038b068727001c593438d800e2d8a1c5c0071b3d0dce0038d7686df001c6b5436d800e36721b2c007138d0d860038c02869b001c6774345800e340a1a0c00719b90ce60038d108667001c689432f800e3452196c00718250c8e0038c52863f001c570431d800e30fa188c00718650c2e0038c208607001c6234301800e314217ec007127d0be60038b9a85db001c5c642eb800e2de2173c00717490b6e0038bac85af001c5ed42d3800e2f72157c00717a10ab60038bc68557001c5dd4295800e2f62134c00708e109460038e04849b001c6f9423b800e350211bc0071b0508c60038bce8457001c64e4219800e32a2106c007191107f60038cbe83e3001c5a441e5800e33ea0e8c0071c0506de0038b648347001c6df419d800e36820c9c00716cd05fe0038de882e3001c719416d800e38c20abc0071985052e0038c548257001c6e04121800e36f2087c00719cd04060038c9481f3001c61640c7858a3a1a04ac33d018e0b9c0f3940d01f207244168095041a19740ec80e309ed02560638215034e0cf417381e7281a03e40e4882d0632201408d86ad0ca20d0427b80950ef615a42b2937f01a503e63189450818f037c27b40a9865606da00cc61d0c62013c00c4049800e04ac003814b1656367c3b38da7066e01246cc8d8701f235bc386812d0fa64b5c0878d908093001c6cf854f01f235bc0908d91022a02a40638d7b06ea432c8a080a30142047c9e580492656040426c857b09b5012613480f91ade36446bd8375009246a40ce87dd100209448fe40c7800e02a46cf8d910a5604840c28b2b0a9e03e4299847d087e0fec2888d870a9605b400480c70f864a4c19790f32652369c6468d2902ae1b8c97684d6818f364407c80c682db001c6cf847d024214cc054843f080e14446c8811501f2) (ReplayFast.packedGroup 6 0x1c2c9c24045808a0402009c183030a003c10e806309d613a43798603076601a40a481b5265603a4059801302260b2482b912d04da44ea059c7230c1101a609d80f500d2061403184eb026a13a430180d5068603e400e808783da08f2034c18500c613ac00280d506b204d409d86f309d2060c007834302b2511c1f2801301e2044c04682f1008e0c8405981ed0e463bdc17f40638306061400783970ef6018c09a813b030a050c1bd8101001e0354379800500d203c49e682f10026504c0b34069830a018c00286f3072e050c0c1800f00ea55740098199022607ac247832b0e09018e0a181850306003c06a834301860524995822900d2021c082876100c6034c9bd848e80c70b14031422982860dec08080d5008a198c1204167822619f20a1c1050de6180c0a181b501d2059c1fb41b582924cac0c18185001e03541a1821d03de08f400981e702260b240da912f224a44ec1d590a88287041430183430a061e8432a81ed080a0b72082c183030a003c13b40d38a62034c23c85bd06ca0cbc067844481a70d041e880d30339018e4a3877b1f4e048c34d85170479004e1a180d5282a504414a80d5068605648768063047a0bec0094063857609e4a37401382b20d0c17f81ed02f643b401180d502924c0408280d5068608f417d82e502925054009802306f6165c031847f047e11fc080815902f608d414787ed230e1c8ca824063820203c403182b1051e1c6c022406380c63c4407c4105890a08a405980f1201e04140a14229890a074c07880f329e1074e301848501d21c5438b8f0907f1068e16982fd019e0b9a07cc3f301f204020b1d505020104ae1ba8100824312fc27c84bc821f0cc493e41018202043c0908255021e04043b8836e8243043c080877506dd043e0c387770ed21dcc090812b03464e4408781630f8a4a5c86c889702121a143358263133a074a0b1c77303461ddc0909391021e1da4095816303a7060c1d34163933a0d9c131410182021d9c0b181d3065216a46db41d382c6074c223810083a71d9c08041a185720dfa0b1c1630ee204020b1c163034204040e987750241074e19585a9145e04a20d0c32b0b5236d20b1c101030a0cac2d48b2e82031094114812b0202003c0d18761074e0ca4a668120820308a4095839702020c9c3b08121001e09d40d140cf86560c242e185a9029a058c0d080cf03a64c6213ad4cd084908a619582288243048413a81871ad909d613a8db30c162cca13ac185024104a6184832b06a22074946948b0a9a4a4c7558615103e4a5c3e290d91d3a225c21a85a70d0e00c43c08129024e022435a860d0f1109b62fa82ee845b06140074113822608b2131c2631a3610f40c28b0f065216a46964263830e10f212acd6d1ace47046b7423f8816185c14242298b5210920ffc947024507be242890483c307c423584970325075635c83310e5a0954946822910261d3423581e12921074e339860d0d8e20c20dec06f21f106e62a68614810302041c541b3862a18ea0d5c30906260c2a0ccc30d060e0d020b2c1e701ce03b416c81170479030e00780c281ef125c11b40c3818603dc0078183036d057e197899d067103de07b800f009210cc0af84670ec205c4183929482bf03dc007804908661bcc3bd815f08d20c941838e7504a1057e0af83050366027a0afc00f0b5a152c12840f78ed21dcc3bb81710866267423340d3a6e610ea04dc68b1179016e0ff9306808b537c0b281ab211d00f602280d317bd00660c38777007a006419c805b007a026c358818307321da4197892511b24a5c94c83448033060c00c80530ed2016c0dc809b0d62249446c87c5271a016a00cc2bd01ee0af419d809b03320bcc9c281ed03de00640c1803d0eee074c12080e303ba07540af86010dba105c0de41d38bc2198c0eb859f037a0504a074199896e08fc07181d281ef026c19d86db0dc20f743aa80e3047e07740ea85b50331016e00782d7007a0ccc04d86b1030606dc9d781710dc60ebc096805a80330c6420e80df00324b4a069c73b008a2f4c3488b9c81370d7c069861b0eee1da407b8187001e026c0e1c17103734e440b6409b8306061c007877701a6186c3b480f701364e9c3e19389271a0f6a07bc187001e060c01e833307320cbc298939d274e0d8406687c3118e0da407b952925e63a72099c0a302fd034e09981b906ba034a0dcc33d28b5034e09980d3001a06e40e18187001e0cf4099823d01c607240e9c66303b9072616b82eb07920ab20e1c0d3001a0bc4246833d105a08f4069800d05e2039c32f8441070a07220dcc08d0cbe4ae2069d1b905e6098c06984b6819b0ccc1b083c9069900f60e1826d030e060c15b825d062e1bf419e904904ea074c01e88ad21fa105c14487550eee198c37381dd0b0606e201ec33d2092097436e84d5099207243338663019a038c01e823d03da0502066c3f7019a17048f442758bc21b9498a938084db0c5c12e81c30dfe0adc0c3800f04d9074e0c3800f056e0c5c3bb81d304da070a0e9c187001e097415b931503060c5c19e81d3270205049a6803d0096070c26a84c90b6203361fa80cc84db09747ad42618ba641a212fc3410716096e1f5871f0875095e12b820d066a067212bc32b064e055a116c115068907ae1a083eb27ee0e2a0e3c5a90499070608a83ea8233)))) (q (q (ReplayFast.packedGroup 6 0x446488a8137223501860fe80870515017622985d300ba08bc455402fa3220184242856f005e043c8c580e523260434048889125b60acc06f90b2812300bc06e918d01ca464c087918b0b460184048919b098a06f48cb85c7032902460729193021e462c2d1943700c100be087918b00c203748c683d920ca00bc07291930b4604341278f3f21d6089c0fc840d082a4eac00780f1232a22548c4810509d6024429b84c0820b018407291930de61c4480585c9233503e6002818881bb043c072839101f2041408780e5072203e4256918b021a464c06e90eb00be396407490b281bb12b4072919301ba42cc72c806522ed043e8c4872300c20f9483283cb231a016407291930b9613ac256815f107650a43d381d920ca01640309177055e0a548bf8293059a003c16b868b23320a04891802b00f50186072919300c2419409e918d021e0184072919320ca047c0868149231604f48c6824f1e7e053c213842f09824efa0a7c0e5232601848328149231642e40a7406181de03948c9810d028604dc8c5918d276a20cc8cc917723361bd433981a701ca464c2e684ad098e4564030829b27f9043eac8915881cb06848c680e520ca0fb4087810d024603f48c5410f81ca03bc83240e583424634072810d07d204cc8c592bd2166039c875866522ee16548cb40e58342463409d83e32316043c0b391950ba203920b3c13b021e465432e9197089a059c9a78e548343235c337810d273e45641eb81a0829f053c89141a1a0ca05140a7918b27ae448a07fc0ff000a08ac12481a48317470401d40ff831603fc21f8325299a107a07fc18b0366068407f834c834304540c581a1055906ce19483270746001411541a584fe107a0c5c00d08c5045618881150ece30e208ac32b0b5230c2067c489019e0454112822122d10456871822321cd033e8b2916f045e4392025c08b00960232054c115052d023e047823a8077106c0d28b5900762b7405481cc8077074c0d28b590836061c5918b450a9206cc5ab832b121200ec5778acb019e1b0458a928d20da062a0e9cb0303a62c8c0d98b57034a175c5ac41d3830e106a0e6c187164500ee0548add0366092401d41b38ee2106a0d2c767083502a60068b57065607345ab86af11a63a7430e80a901323ebc565403b96ae00ec56e853106120cac39689090bae4ba4957834f0d82207c2d38621251a1f1486c8435168a042c0fd85491026033c3a787510cf61fbc32187de80772d5c184832b00762bbc4268b4480772d5c19581e7034a074c01d41a585322ce4298832b0bae0d541a78f7f160500ee5ab832b167200ec2eb81b3034a2c0a0e9c0af255a07362e18b0281ef03dc0ce41c982960f240bf41b587c2125c12641a38146189c21141978636085a03dc3b300f506561d985ee831f0ecc22e41678766115a0afc3b3073d04061d9936680f301e40804149878a04020a2c3c30201050e1e0810080ef01dc080413d877e040209dc3bd020104de1dd810082670ee40804131876e0402091c3b50201047e1e381008227121c185403f830a00fa053d413014d043e01782d480ab021402a410581de076a02ec05d04c10006174800081fb16cc22a40f5866e0652008c11b0021036e988953b011501ce2d98072802b096c1a04007800e0baa005c00b002a047206cc10f09e6036439f40d5862a14c406a838d073a064c1cc882701b3075446340d581aa05b49c8832e81ab153406a84372722111206ac0fd02bd033677e82ca8197065c36e932d293e101c0a040b3899a134c151408d89ba45c200dc10124a649bc1da9260802b006c00a80da8117022c1fc8100801b1dc40074009801200340a24087a72211a2041c8b101b100ee5ab83c915b900d647a813080474e440f2401389e21aa408f849102264542002c34301aa06140078183000a46fc8e6803f027a04dc009847f05e200d407880231272016caae8041007618bc3bd808321ae063a041c2c9022644dc854913522660a0c86d4063865a0f2421f401381aa06140028343239a04f48df80c30a6204dc01f8183001e004c06a806301e2199c281406381aa00141a180ef00c624e404387628103052c238831d065a1524067406381aa06141a1800f047a079c0e44023890a03c404181cc80270264046808108f25492002c397030a004c23f8485047204040778183001e03541a18023128e0014061877b0c0a199c42294af04863c7c04080b300c60b140ef82a501961fb401295050e12099a059c4790b860332002c023030a060c00780050ef5008e0c2801308fe060c0078159020a008c16b82db05a607242eb826505f1008e06182db05a64dec0d140138306061400780d500260e84011877a80c71a8434d812280470d0c06a8013030214e41d08183030a018c06180b30e461c8401180e9008a08e428187a105ea43e417982e503ce034c00a82c5023a074a011c18500c6030c1a180d50026060429c83a10306003c07a80230356140c31e865f1ef614c4040847926325494099814a81eb0614061834301aa060429c83a10306034a022c3f70089032e30289470de207fc39380cb1d2902ce0c2806301860d0c06a8013030214e41d08183001e140c3d0863d0cc6197c0f381ab016603a47bd808108f24c640a58ac902fd02ce0ee806983460b6a031c01301aa0d0c3d0841305e6) (q (ReplayFast.packedGroup 6 0x23843e2879921b20d440e0403f8042001409e401180220e7201bc49508ed00965ce8bdf27ee2f4a00fc6710826196a00bc10f1cd9005618f80a30745001e243847f000e1214232809b002e014c061801f004a05fc18884610a920c4c01b822b02ea060c00a4037883e00143d883a2804b11942428007090e014c0618037004a0014243805301861194242800708fe007c04d803f02960c0c18f85490f6100fe1fe848700a6030c29684652906233c42081a2804b005c0c18024806f093401b831c804b121c02980c308ca1214003847f013600fc0124053802e121c04d800f08fe119400c800100a605c4128846308d20d240db405388fe121c04d801700320004029817f08c20e8c1b8822a80a71194003847f090e026c00b801900020094242803fa906231c9468121006f04ac0518420804b052c188831d063e0d24236401f847600fc1964017890e026c0038017000a009406181ab003e044c1968053063d007e243809b002e00140128007018606ac00f847f090a119401f801500a600dc1b94015890e11fc2428465007600541d1405389be16b201fc40f002a10fa00fc01f046e08ec94a81f0802f121c04d800f08fe001c2428465002e00fc00080530a5a01543139483118e233c9468841024204aca308219041208da02ac14b063a11b41b8831e807f121c003800f0136005c23f848508ca01a401f8081022500fe01f948302560152034c17f04560c441b984610492041201fc52d0c4e00fa02ad2bf0241005e0b8825106460e2c234809f002e06da029c17f04560c441b98461002e0e8a01fc1ab0e82233c46988410f32518410c80a7046d009600c8025090e003c3bd847f0032121c0078025000a001c242803f00a60c0c18f8323029606ac2db8361057603d2029c487090a11fc0078007000a009400c803f08ca0c14333805300aa00ec1d181f1002b04ac00a4055800a0c142418351103a4a4c99180d680a705c413d81b6807f1194089823706e60e2c01bc0d1002b14b431383fd0409004e22581fd02ae2674235400788fe121c00382ad04620ff400782d702ca0bb4232809b05a619242a4821300a600040c18068802308ec1b88428800f199c0778487013600dc30280c7002211fc242803f08fe121c0098037001e119400a8723006e1814008847f090a01540b7800720fe04c4841401584be000404a801480ab1a9c24287ed0436087c0ef40378026121c007877b004b121c04d4013890e003c242802505820b1c00940258cde03bc0ee4015841a067411b837306920e4a008c0ef01ce12143378ef903ba0d7c3368487001e09040768117002a0dec0088761057e030c01281810a72034a012c0cf035100560ee800f002a1dec2a880cc802b09040ee8ef90ec20afc0618257033204f400a4011890a19b4243800f0ef61a54030801101c2166c2f2811726250046242866d220221d407681170eae130c9e4400783ea12140a486670696121c007877b00ea0774391920b23ce4d4493b4001830600040bb873b03d6026c0028257000205dc298873b0e5616f424783450516029405840018136060c002825702ee0c5400082bb027a0fac8e0836c8003026c0c1800504ae000412e8177062a1cec19f81590ef600dc36a86cf0022009416d800706a5009640e881f251a1f1401240119ee60042012c8c50241000619f80bd0572097475481770e76026c19f8159027e04d43bd860505521b2c0bd800100aa13a2000c2b90c0a0aa408e8fa7004a000407680e905e20e3c04540019f4e0ae430282a904ba07bc439942102c603bc0008441048e4c22000c537000210240b093088003000424c8517012d05de116818307160f6c04d827102e1027e04f8183045a0f6c0028469013605c419a838b049252e48ae40a58a56125c46c92971f7652042d388e10f321f142a483070dd2436421a83530062127c41e83ff08020ff43148611014904f61a8881d251a16a4090c1b507a5029e2fe831c81371da40108188807f029c0b14021800a060c3b08021018600fc18a84eb013611d42d4835108a20f7c207881d10421af43d6812f10ca1ef409085e902aa0e4409e8075090a011204dc3eb06da10ec1e886bd013505be83e9213027a48620b5c53327e5059e21c819a805b00b403d414f8c1a088c2e9864c8267491484b813324b104660a2856f2141045608a8c18821f401c08f901a813b063404e810b0ef90416184876e81ff428409d926081f3434c93a841924d903ce84b8411214103968fe9207028a41e2068c3eb02560dca058c021003e0cac0e3402181f20082054cec10f9d00860df8761004202a41a0939106d902a63b080a9271a4e443e281fd103e0e52054c76100420a2c19c8327299a0d12010c761004202a40c480b101a211b41808327299a0c0a068c0b10ec20394193820901a203fc22f40d18bfa207c3e28435013243640848249064e05ac23f84eb23de0ae40bb814d01e203cc11940b1801e0c8c2348249064e0462054c18900421d84007838b27fe05ac1b683d101a20faa010c761001e02c41c5836d0e5614c43da839302d605bc1e8802107d60dcc054885d06c608da058c761001e02c423480e583fa47041f040b181ca003c05840e5864e0624183816f0b1d036635c868d061e0362011c1d10046094206ec571008902461709410810f) (ReplayFast.packedGroup 6 0x3612010c021001a00642b54021801a01540108e0d06562482010c0550042004c5a78329299a37e2010c01306120cac1a8881d0e5600840c8812880430cac0104033903216a2013ce2b16ba365c19b85a8804b00f4107915321be45342399146803f0ca44a1401b842a46840dd40098b5200ea000c011000e006c00080a4800b369405d8b288003007c003800501d200240009311003601040718087081a01ac062821128421674019802721a1007e00d8005008251aa00bc2d1056a0b3a004c01b01fa0012000c005003603f400d80050082001c1cd80e900021164a10946b03ae15fc16f93a900110006002801b073603a40208037000e5084a35857f05be0004221930712020054047814100aa23ca004d307011d00160038005003603c402392e3008a50842bf92ed279601c43c180a508b21d1c2c08051075210ac00b80390006132c0038019001a014c02a801f059e02ac01240058036001c0028009008a22943318669081a016a004c06f0c32001406f90792146006c978907108b2088c0044005800a047c06f805d00de186400d845925e2482c93b90d323ce03ac8e2400580ee037c02e86190036001c90390d124e24794036926f0b7200148e588e8800b001c937900901be01bc246801b0b3602cc002405d800e017406f80450cd2001c09d920721a249bc02c91e500da198c938405d800e011492c805d0cd203fa035c4590035017600380450cc6480c06f90cd0406498c9a891e080b7001c84b90792142428c847844d04d2212c451814f20e100e601b94128037016c074805d0072006a02dc03900b6001c035403980b6001c05180e901be027c2ef86690cc601e4880803880bb001c02d80a300b901ae02e809e80b7001c045809700d6016c00380050105016e00380970116038c07480750026006402a800d0102110406d90a500b61444285861d09b604940aa87bb0f7a4a5c41080951d3a012204ac0c12679017646b80070cc600142ef807900720a448804039800e039401c809b012a477c844925500ee0174036911101be432a04dc007021a100c04d4095828a41c4851805d0522415201cc039039501e6929809524dd01ce02488c5175500e603c80392111014698381d880974d5411087e710022662004d05120d60eac84f4005801219a400240098cd2001c008805100121d0c98380530b15010e0248c23079235e2004c669007e010c00380110c3a000c00c8053001a197c00494dd011601ac07480e3009607d43169307214a09cc05385c501563eaca1d9101013a1ffc3fe92f9104a01cc14981c5230206bc8ef407380e60b3a053c2412202029a025c0b725d9002600480b707510026988808b0fda41048de81d90012012c0bc80cc814f33142738cb2813b440412591fd2416050c90340738ace0b2a028c0a5011500160038011012e22bc0024027a19a04dc869401b800e004400c801b013e01143f690bd00e619a401380470422085408a80f300ee0144868810d229249bc0cf809d0fb1014607f813b0832433200dc019000e0044074801b00a2025c3f68041237a084410a811501f204dc866841924c1014600d80e301d2001c0088ce50cc6014433483770482440464b401b81c603a40038011240e4964868911900be02240538ce50cc64914491927108b603243d9889b286219a400d40a7a232481c04b926d0fda0434a0587d9104a4d548f240a5914a0e1c1cd83890afe040c02240a38cd2110204fc133013e4224091908e813f04cc09d81452479009614680248137488c90b81452101025e04b9245247a04dc9284097812e4964098926c812f048c0a1925e800305ac000409582320002047c4770001020696e800080d3219c000400980120002031c54f00010186271800080ab1d9c00040538eea0002021c569000100fe2b28000806f14cc000402f8002050401b4023800211f4299843100ae185c0b384428033061c00040158afa0002009c185000100462b78000800b00042b780dd000300143bb8000801f0c240dc40018136003c0008011032610a40b680130fa207da009c0010326120400280c3000e4a5c95a832f0be6052c01781c88023001c00780c3000a0044000839d066207c41c692cd11b2004c1cc85f30f8a10d4000831f005e0052009c00101b1004600780c30022000406a800480230cdc00780050186001c0088013004600bc46c87d104b20062017c531062a0c5c39587c5252e10d474e80990c3a110441a820703f600bc4018e3704a60b0413740238602267419640198fa23cd47f78001011d004e00780c3002200140038637015e122c16f8f7b1f5e0d7c48f88d90fa2522c492934b0c7a1ac4021812521d24fec2704011800a000400c939d002600441b8899d03a10066031899d08be0f24180400f8002003c04d8005003201540028023056e0c5c04d825d0032000413788d9007e0d9c0f0403f800a008c12e8317056e026c13787d10032000424d81928047008c007809b0386008c04d8001001e001400c8053036e0e3401f92b480a7003c02980048047003c002801900c2026c000839900460cba02ac1b702e211a41b8825080a70064030802386e2008a01fd2bf03c10086a66803a800b0624000c1830042001412b805300aa00040618315007d015600280f70419014e00080c3062a0084002825711b2))) (q (ReplayFast.packedGroup 5 0x19c431e803f001a002402580110722178c1e7811b002a0e94010803d0046152c249851b28020fec07880b50dd9005600980090096014c02a8019000e06f40788099000a011c28a83510066207c8198e128023002c00680130022002400386710c7a011403a80210a960054025805300aa00640098017004d0056003800b00220114000803701d24fcc00e82df088601fc0ae803f01c60214006867107020e0c0298055002a032c04794170b224cac96f804d0056009200bc019025a3a8485a815125260de418391a28017008400580010c0e02bc71b80df002600242a5840d079a00a40c788510f4e0f9c00c800d0cc6015c0238017007602fc227802d2129005e0098009009605cc3e892930f8a20741a8801900e5002e009800107c60024010854b07ce181c2f4838300a6015401b8019000e03c49f9800d016a012c0b987d30fae1e4c46f8041022e006c03e800b011a005c35880a90df609aa020c01300020f8c004800d0096001c1f380f1016a181c71b80408097014c02a8019066e0ca46d281531b2501060068019008e004c0048173252620740208351009101063e8800d0032011c02092970f8a00648938e9d04663072020d293103a004c100800880733d5c013402b848202447cd8ee726dd00a602d8029002200ac0008007212e481c07180e92232434402f808923ca1764028402b802200a402d80070056011400386690cc6426c84e845b20a6037c003909d209e001c83b906f00ca01b2015c05b002203a40718007240e4464868845b24e2198c32f926d24de012c8f2402980220104003917300d6001c03a80450e4200e402d8059000200a4015810d2a6e01ec3cf879d25f24ce40008013028e12b40af80190ae62042015c1cf284d00a60038293054e0174a9b80290056073c9bc90d11e0201bc968405d800e479402c805d000101be1058f1080d7001c0354041800e0104035c01124450176a11917e8083049403a8007008254dc008804526f223a2020c00100b6016403d879d000e010400891e480834ce441285d90081016e008800724b1015e33191b300410146080822128350106284812f02bd00ee2298020803f349c6c78b29053a0122004c00d0032002400f8048801300ec1958008807701545b6801f8316014c02a80191652007c0044027807600cc0a98026807700ec6c58e131c2a29cc0948e10805f17e42ff8040802b018c24a802f296e005425292c0800b0124002803b1b16363c9178d92800b10b48e087c31b2e4a4c0024047862a0c1c0244041806e091402b403d82b607a2001c11b0702000a01cc3f1013d0086029802100aa382c00c8df504e2) (q (ReplayFast.packedGroup 4 0x2842a6892d0f02003c08580a901720082000c00d0006001400387cf103a4a4c000934b024e0ca42d4830700aa207c07d81290f8a041c6ec81110a5e13bc0f980928003001400380030f9e207c94b87c5060e3d5c19485a90002014c02a80191c2a376c0068ac909de1ca41618e21189202647f38d090212053441f8b73005204e430e81b1074a019c0cb400780a6015400280030032004c0068049000e36940218d8f004206b4462893d003d001e00c800d009201548e08d930006001400c800d009247044ce856b1ae634841b883c9190a0dac60e400580260022001c00b000600640038049000a187474e88d106ae231c9498f8707aa00c418a8531118a042c6bf90f3012601546c9400b800600640038049000a187474e88d106ae004c4628b228007000c003c6330009000e02a8003060e0064009805300720022001c0070002018403180050cd2000a003c013000200241948085000a038c010865f060e1874120814d1cea2e42001c0050c3a013c000800701164cbc0018034800b0034008800b0032011c000847b0132014c02a8013001200e40024011800e002c00c8047000211ec05680df01d201a428c802111f6015401b801300c2002404586630096152c303802f019609040be85ad1cea2e02005c0370026000400383810016) (ReplayFast.packedGroup 1 0xa001c194805300aa000c00c8013000200340f181690b521f3c29784ef1c3a387c53f881d0bba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37457 : (runProg 6 (evenMask 217) (s37457,get4 s37457 0) p37457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h20 h28 h44 h56 h64 h72 h76 h80 h83 h88 h103 h106 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,Z6588,(R u1 Z3 1)⟩,⟨Z1109,(R Z4526 u106 106),(R Z7652 u88 88),Z1109⟩,⟨(R u45 Z1886 45),(R Z5436 u106 106),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u120 Z2667 120),(R Z5827 u103 103),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u72 Z179 72),Z3764,(R (R Z6832 u28 28) u44 44),(R u72 Z179 72)⟩,⟨Z1349,(R Z4662 u106 106),Z7846,Z1349⟩,⟨(R u120 Z2073 120),Z5533,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2933 113),Z6022,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4218,(R (R Z7100 u44 44) u83 83),(R u65 Z441 65)⟩,⟨Z1500,(R Z5239 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2314 109),(R Z5632 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3080,Z6202,Z3080,Z3080⟩⟩,⟨⟨Z776,Z4366,(R (R Z7494 u44 44) u83 83),Z776⟩,⟨Z1750,(R Z5328 u20 20),Z1750,Z1750⟩,⟨(R u113 Z2507 113),(R Z5726 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3319,(R Z6428 u83 83),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R Z6636 u44 44),(R u65 Z31 65)⟩,⟨Z1154,Z4551,(R Z7699 u28 28),Z1154⟩,⟨Z1947,Z5459,Z1947,Z1947⟩,⟨Z2743,(R Z5852 u106 106),Z2743,Z2743⟩⟩,⟨⟨(R u14 Z265 14),Z3817,(R Z6864 u44 44),(R u14 Z265 14)⟩,⟨(R Z1384 u28 28),Z4698,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2154,Z5557,Z2154,Z2154⟩,⟨Z2987,Z6066,Z2987,Z2987⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4251,(R Z7202 u83 83),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1552 u78 78),Z5259,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2331 45),(R Z5656 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3096 128),(R Z6248 u88 88),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4396 u106 106),(R (R Z7515 u28 28) u44 44),(R Z907 u20 20)⟩,⟨Z1791,(R Z5353 u20 20),Z1791,Z1791⟩,⟨(R u49 Z2524 49),Z5746,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R Z6464 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,Z6682,(R u65 Z65 65)⟩,⟨(R (R Z1197 u83 83) u88 88),(R Z4590 u103 103),Z7736,(R (R Z1197 u83 83) u88 88)⟩,⟨Z1973,(R Z5485 u103 103),Z1973,Z1973⟩,⟨Z2802,Z5954,Z2802,Z2802⟩⟩,⟨⟨Z319,Z3864,(R (R Z6975 u44 44) u88 88),Z319⟩,⟨Z1450,Z4731,Z1450,Z1450⟩,⟨Z2217,Z5579,Z2217,Z2217⟩,⟨Z3012,Z6106,Z3012,Z3012⟩⟩,⟨⟨Z558,(R Z4294 u20 20),(R Z7250 u44 44),Z558⟩,⟨(R u93 Z1592 93),Z5283,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2386 45),(R Z5682 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3182 u64 64),(R Z6355 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z954,(R Z4444 u106 106),Z7543,Z954⟩,⟨Z1830,(R Z5381 u20 20),Z1830,Z1830⟩,⟨(R u113 Z2558 113),Z5782,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3439,(R Z6504 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3710,(R Z6766 u83 83),(R u1 Z102 1)⟩,⟨(R u93 Z1287 93),(R Z4628 u103 103),(R Z7777 u44 44),(R u93 Z1287 93)⟩,⟨Z2001,(R Z5513 u103 103),Z2001,Z2001⟩,⟨(R u120 Z2869 120),Z5990,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u72 Z383 72),Z3886,Z7054,(R u72 Z383 72)⟩,⟨(R u93 Z1484 93),Z5217,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2241,Z5606,Z2241,Z2241⟩,⟨Z3043,Z6146,Z3043,Z3043⟩⟩,⟨⟨(R u14 Z689 14),Z4330,(R Z7313 u44 44),(R u14 Z689 14)⟩,⟨Z1659,Z5302,Z1659,Z1659⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5707,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u128 (R u120 Z3295 120) 128),Z6388,(R u128 (R u120 Z3295 120) 128),(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨Z1042,(R Z4482 u103 103),(R (R Z7598 u44 44) u83 83),Z1042⟩,⟨Z1857,(R Z5417 u20 20),Z1857,Z1857⟩,⟨(R u113 Z2612 113),Z5805,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3496,Z6548,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R Z6604 u44 44),(R u65 Z19 65)⟩,⟨Z1119,Z4530,(R Z7661 u88 88),Z1119⟩,⟨(R u109 Z1917 109),Z5442,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2674,(R Z5835 u103 103),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z195 1),Z3771,(R Z6841 u44 44),(R u1 Z195 1)⟩,⟨Z1355,(R Z4668 u106 106),Z1355,Z1355⟩,⟨Z2083,Z5537,Z2083,Z2083⟩,⟨Z2957,Z6036,Z2957,Z2957⟩⟩,⟨⟨Z459,(R Z4225 u106 106),(R (R Z7121 u28 28) u44 44),Z459⟩,⟨(R u29 Z1504 29),Z5244,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2318 109),(R Z5637 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 Z3084 128),Z6210,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4373,(R (R Z7501 u28 28) u88 88),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1760 u106 106),(R (R Z5332 u20 20) u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2511 113),(R Z5731 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,(R Z6436 u83 83),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R Z6648 u44 44),(R u1 Z36 1)⟩,⟨Z1161,Z4556,(R (R Z7712 u28 28) u44 44),Z1161⟩,⟨Z1956,Z5464,Z1956,Z1956⟩,⟨(R Z2757 u56 56),Z5860,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u72 Z277 72),Z3823,(R Z6906 u28 28),(R u72 Z277 72)⟩,⟨Z1396,Z4703,Z1396,Z1396⟩,⟨(R Z2159 u44 44),(R Z5561 u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2995 u106 106),(R Z6074 u44 44),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u12 Z517 12),(R Z4258 u20 20),Z7207,(R u12 Z517 12)⟩,⟨(R u29 Z1556 29),Z5265,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2335 45),Z5661,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3105,Z6260,Z3105,Z3105⟩⟩,⟨⟨Z922,Z4410,(R Z7524 u44 44),Z922⟩,⟨(R Z1812 u103 103),(R (R Z5365 u20 20) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2528 49),(R Z5753 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3372,(R Z6472 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,Z6694,(R u65 Z69 65)⟩,⟨Z1203,Z4602,Z7743,Z1203⟩,⟨Z1978,(R Z5493 u106 106),Z1978,Z1978⟩,⟨Z2807,Z5962,Z2807,Z2807⟩⟩,⟨⟨(R Z323 u8 8),Z3874,Z6993,(R Z323 u8 8)⟩,⟨(R Z1460 u76 76),(R Z5198 u20 20),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2225,Z5586,Z2225,Z2225⟩,⟨Z3018,(R Z6120 u83 83),Z3018,Z3018⟩⟩,⟨⟨(R Z562 u76 76),(R Z4308 u20 20),(R Z7265 u44 44),(R Z562 u76 76)⟩,⟨Z1604,(R Z5287 u103 103),Z1604,Z1604⟩,⟨(R u45 Z2396 45),(R Z5688 u106 106),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3209,Z6362,Z3209,Z3209⟩⟩,⟨⟨(R Z960 u20 20),Z4450,(R Z7548 u44 44),(R Z960 u20 20)⟩,⟨Z1845,(R Z5387 u20 20),Z1845,Z1845⟩,⟨(R u49 Z2577 49),(R Z5790 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3455,(R Z6516 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,Z6798,(R u65 Z116 65)⟩,⟨Z1307,(R Z4640 u103 103),Z7785,Z1307⟩,⟨Z2032,Z5518,Z2032,Z2032⟩,⟨(R u128 (R u120 Z2877 120) 128),Z5998,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z3946 u106 106),(R Z7082 u83 83),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1488 93),Z5222,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5617 u103 103),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3047,Z6156,Z3047,Z3047⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4336,(R Z7328 u83 83),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5310,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z5711,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 (R u120 Z3299 120) 128),(R (R Z6402 u83 83) u88 88),(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨(R u93 Z1076 93),Z4494,(R (R Z7614 u44 44) u83 83),(R u93 Z1076 93)⟩,⟨Z1861,Z5422,Z1861,Z1861⟩,⟨Z2628,Z5810,Z2628,Z2628⟩,⟨Z3503,Z6556,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,Z6612,(R u65 Z23 65)⟩,⟨(R Z1142 u88 88),Z4536,(R Z7680 u88 88),(R Z1142 u88 88)⟩,⟨Z1931,(R Z5447 u106 106),Z1931,Z1931⟩,⟨Z2705,(R Z5840 u106 106),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z227 65),Z3794,Z6850,(R u65 Z227 65)⟩,⟨Z1359,(R Z4672 u106 106),Z1359,Z1359⟩,⟨Z2107,Z5542,Z2107,Z2107⟩,⟨Z2965,(R Z6050 u83 83),Z2965,Z2965⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4235,(R Z7130 u44 44),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5249,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2322 109),Z5644,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3088,Z6218,Z3088,Z3088⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4380,(R (R Z7505 u44 44) u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1765,(R Z5338 u20 20),Z1765,Z1765⟩,⟨(R u113 Z2515 113),(R Z5736 u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3331,(R Z6444 u83 83),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,Z6660,(R u1 Z40 1)⟩,⟨Z1169,(R Z4564 u106 106),(R (R Z7716 u28 28) u44 44),Z1169⟩,⟨Z1962,(R Z5474 u106 106),Z1962,Z1962⟩,⟨(R u120 Z2773 120),Z5867,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z292,Z3843,(R Z6946 u83 83),Z292⟩,⟨(R Z1410 u83 83),Z4708,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨Z2204,(R Z5567 u106 106),Z2204,Z2204⟩,⟨Z2999,Z6082,Z2999,Z2999⟩⟩,⟨⟨Z531,(R Z4274 u20 20),(R (R Z7231 u44 44) u88 88),Z531⟩,⟨(R u29 Z1566 29),Z5272,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5672 u103 103),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6272,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z926,Z4422,Z7533,Z926⟩,⟨(R Z1817 u103 103),(R Z5372 u20 20),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2550 113),(R Z5769 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3382,(R Z6480 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3696,(R Z6724 u44 44),Z88⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z4614,(R Z7748 u44 44),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z1986,Z5500,Z1986,Z1986⟩,⟨(R u120 Z2817 120),Z5974,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u72 Z331 72),Z3878,(R Z7009 u44 44),(R u72 Z331 72)⟩,⟨(R Z1465 u76 76),Z5208,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2232,Z5596,Z2232,Z2232⟩,⟨Z3031,Z6130,Z3031,Z3031⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4314,(R Z7275 u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5292 u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2420 109),Z5693,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3235 u64 64),Z6368,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1031,Z4463,(R (R (R Z7567 u28 28) u83 83) u88 88),Z1031⟩,⟨Z1849,(R (R Z5398 u20 20) u106 106),Z1849,Z1849⟩,⟨(R u49 Z2587 49),(R Z5795 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3462,(R Z6528 u28 28),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3738,(R (R Z6811 u44 44) u83 83),(R u65 Z129 65)⟩,⟨(R Z1330 u28 28),(R Z4648 u103 103),(R Z7799 u44 44),(R Z1330 u28 28)⟩,⟨(R (R Z2054 u8 8) u56 56),Z5523,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6006,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4196,Z7086,(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1492 93),Z5229,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5622,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3051,(R Z6184 u83 83),Z3051,Z3051⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4344 u106 106),(R (R Z7346 u28 28) u44 44),(R (R Z747 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5317 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5717 u103 103),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 (R u120 Z3304 120) 128),(R Z6412 u83 83),(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨(R u93 Z1088 93),Z4508,(R (R Z7638 u28 28) u88 88),(R u93 Z1088 93)⟩,⟨Z1866,Z5426,Z1866,Z1866⟩,⟨(R Z2652 u20 20),(R (R Z5817 u103 103) u106 106),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3524,Z6572,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,Z6624,(R u65 Z27 65)⟩,⟨Z1146,Z4546,(R Z7691 u28 28),Z1146⟩,⟨Z1940,Z5455,Z1940,Z1940⟩,⟨(R u113 Z2720 113),(R Z5845 u106 106),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,Z3806,Z6857,Z247⟩,⟨Z1376,Z4686,Z1376,Z1376⟩,⟨(R Z2133 u106 106),(R Z5552 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2971,(R Z6058 u28 28),Z2971,Z2971⟩⟩,⟨⟨(R u14 Z478 14),Z4246,(R Z7145 u44 44),(R u14 Z478 14)⟩,⟨(R u93 Z1528 93),Z5253,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),Z5652,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3092,Z6240,Z3092,Z3092⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4388,(R Z7509 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1784,(R (R Z5345 u20 20) u106 106),Z1784,Z1784⟩,⟨(R u113 Z2519 113),Z5741,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3339,(R Z6456 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,Z6674,(R u1 Z45 1)⟩,⟨Z1190,Z4584,(R Z7725 u28 28),Z1190⟩,⟨Z1968,Z5480,Z1968,Z1968⟩,⟨Z2780,Z5899,Z2780,Z2780⟩⟩,⟨⟨Z315,Z3857,Z6951,Z315⟩,⟨Z1441,Z4726,Z1441,Z1441⟩,⟨(R Z2211 u44 44),Z5574,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3006,Z6090,Z3006,Z3006⟩⟩,⟨⟨Z554,(R (R Z4282 u20 20) u103 103),(R (R Z7241 u28 28) u44 44),Z554⟩,⟨(R u93 Z1580 93),(R Z5278 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2382,Z5677,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6288,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z932,Z4436,(R Z7539 u44 44),Z932⟩,⟨Z1822,(R Z5376 u20 20),Z1822,Z1822⟩,⟨(R u113 Z2554 113),Z5777,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3432,(R Z6488 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3704,Z6754,(R u1 Z92 1)⟩,⟨(R u29 Z1267 29),(R (R Z4622 u103 103) u106 106),(R Z7769 u44 44),(R u29 Z1267 29)⟩,⟨Z1995,Z5507,Z1995,Z1995⟩,⟨Z2831,(R Z5982 u88 88),Z2831,Z2831⟩⟩,⟨⟨Z343,Z3882,Z7039,Z343⟩,⟨(R u29 Z1473 29),Z5213,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2237,(R Z5601 u106 106),Z2237,Z2237⟩,⟨Z3037,Z6138,Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4322,(R Z7308 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5297 u106 106),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5699,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R u128 Z3291 128),Z6380,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R (R Z1038 u83 83) u88 88),Z4474,(R (R Z7585 u28 28) u83 83),(R (R Z1038 u83 83) u88 88)⟩,⟨Z1853,(R Z5409 u20 20),Z1853,Z1853⟩,⟨(R u49 Z2591 49),(R Z5800 u106 106),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3488,Z6540,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3759,(R (R Z6822 u44 44) u88 88),(R u12 Z156 12)⟩,⟨Z1344,(R Z4654 u106 106),(R Z7823 u44 44),Z1344⟩,⟨(R u72 Z2069 72),Z5527,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u49 Z2907 49),Z6014,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4210,Z7090,(R u1 Z415 1)⟩,⟨(R u93 Z1496 93),Z5234,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2302 45),(R Z5626 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3076 u28 28) u44 44),Z6194,(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨(R u80 Z756 80),Z4350,(R (R Z7490 u28 28) u83 83),(R u80 Z756 80)⟩,⟨Z1734,(R Z5322 u20 20),Z1734,Z1734⟩,⟨(R u49 Z2497 49),Z5722,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u128 (R u120 Z3310 120) 128),(R Z6420 u83 83),(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨Z1101,Z4520,(R Z7643 u88 88),Z1101⟩,⟨Z1870,Z5431,Z1870,Z1870⟩,⟨(R u120 Z2660 120),(R (R Z5822 u103 103) u106 106),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3540,Z6580,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3559,Z6592,(R u1 Z6 1)⟩,⟨Z1111,(R Z4527 u106 106),(R (R Z7653 u44 44) u88 88),Z1111⟩,⟨Z1894,Z5438,Z1894,Z1894⟩,⟨(R u120 Z2671 120),(R Z5829 u103 103),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u72 Z180 72),Z3765,(R Z6833 u28 28),(R u72 Z180 72)⟩,⟨Z1350,(R Z4663 u106 106),Z1350,Z1350⟩,⟨(R u72 Z2074 72),(R Z5534 u103 103),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2942,Z6024,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z446 65),Z4220,(R (R Z7107 u28 28) u88 88),(R u65 Z446 65)⟩,⟨(R u29 Z1501 29),(R Z5240 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),(R Z5633 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3081,Z6204,Z3081,Z3081⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4368,(R Z7495 u83 83),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1751,(R Z5329 u20 20),Z1751,Z1751⟩,⟨(R u113 Z2508 113),(R Z5727 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3320,(R Z6430 u83 83),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R Z6638 u44 44),(R u65 Z32 65)⟩,⟨Z1155,Z4552,(R (R Z7705 u28 28) u44 44),Z1155⟩,⟨Z1948,Z5461,Z1948,Z1948⟩,⟨Z2751,Z5854,Z2751,Z2751⟩⟩,⟨⟨(R u14 Z267 14),Z3818,(R Z6865 u44 44),(R u14 Z267 14)⟩,⟨(R Z1385 u28 28),Z4699,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2156,Z5558,Z2156,Z2156⟩,⟨Z2990,Z6068,Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4254 u20 20),(R Z7203 u88 88),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1553,(R Z5261 u106 106),Z1553,Z1553⟩,⟨(R u45 Z2332 45),Z5657,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3097 128),(R Z6252 u28 28),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z908,Z4398,(R Z7516 u28 28),Z908⟩,⟨Z1799,(R Z5354 u20 20),Z1799,Z1799⟩,⟨(R u49 Z2525 49),Z5750,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3355,(R (R Z6466 u44 44) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,Z6683,(R u65 Z66 65)⟩,⟨(R Z1198 u88 88),(R Z4592 u103 103),Z7737,(R Z1198 u88 88)⟩,⟨Z1974,(R Z5486 u103 103),Z1974,Z1974⟩,⟨Z2804,Z5956,Z2804,Z2804⟩⟩,⟨⟨Z320,Z3866,(R (R Z6985 u28 28) u44 44),Z320⟩,⟨Z1452,Z4732,Z1452,Z1452⟩,⟨Z2220,Z5580,Z2220,Z2220⟩,⟨Z3015,Z6114,Z3015,Z3015⟩⟩,⟨⟨(R Z559 u76 76),(R Z4296 u20 20),Z7251,(R Z559 u76 76)⟩,⟨(R u93 Z1593 93),Z5284,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2393 45),(R Z5684 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 Z3195 128),(R Z6356 u88 88),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R Z957 u20 20),Z4445,Z7544,(R Z957 u20 20)⟩,⟨Z1831,(R (R Z5383 u20 20) u106 106),Z1831,Z1831⟩,⟨Z2574,Z5786,Z2574,Z2574⟩,⟨Z3451,(R (R Z6508 u28 28) u44 44),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3715,Z6770,(R u1 Z103 1)⟩,⟨(R u93 Z1292 93),(R Z4631 u103 103),(R Z7778 u44 44),(R u93 Z1292 93)⟩,⟨Z2003,(R Z5514 u106 106),Z2003,Z2003⟩,⟨(R u128 (R u120 Z2871 120) 128),Z5992,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z3910 u20 20),(R Z7055 u83 83),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1485 93),Z5219,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2273,Z5607,Z2273,Z2273⟩,⟨Z3044,Z6148,Z3044,Z3044⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4332,Z7314,(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5304,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5708,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3296 128),Z6392,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4486 u106 106),(R Z7599 u83 83),(R u29 Z1044 29)⟩,⟨Z1858,Z5418,Z1858,Z1858⟩,⟨(R u113 Z2613 113),Z5806,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3498,Z6550,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,Z6606,(R u65 Z20 65)⟩,⟨Z1127,Z4532,(R (R Z7667 u44 44) u88 88),Z1127⟩,⟨(R Z1920 u103 103),Z5443,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2678,(R Z5836 u103 103),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z201 1),Z3773,Z6842,(R u1 Z201 1)⟩,⟨Z1356,(R Z4669 u106 106),Z1356,Z1356⟩,⟨(R u45 Z2084 45),Z5539,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2958,Z6038,Z2958,Z2958⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4226 u106 106),(R Z7125 u28 28),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1505 29),Z5245,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),Z5640,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3085 128),Z6212,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z830,Z4374,(R Z7502 u88 88),Z830⟩,⟨Z1761,(R Z5334 u20 20),Z1761,Z1761⟩,⟨(R u113 Z2512 113),(R Z5732 u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3326,(R Z6438 u83 83),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,Z6654,(R u1 Z37 1)⟩,⟨Z1164,(R Z4558 u103 103),(R (R Z7713 u28 28) u44 44),Z1164⟩,⟨Z1957,(R Z5465 u103 103),Z1957,Z1957⟩,⟨(R u120 Z2763 120),Z5861,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u72 Z285 72),Z3825,(R Z6910 u44 44),(R u72 Z285 72)⟩,⟨(R Z1407 u83 83),Z4704,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R Z2162 u44 44),(R Z5563 u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2996 u106 106),(R Z6076 u44 44),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4262 u20 20),(R Z7208 u44 44),(R u12 Z518 12)⟩,⟨(R u29 Z1557 29),Z5266,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5662,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6262,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z923,Z4414,Z7525,Z923⟩,⟨(R Z1813 u103 103),(R (R Z5366 u20 20) u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2529 49),(R Z5754 u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3373,(R Z6474 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,Z6696,(R u65 Z70 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z4604,Z7744,(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z1981,Z5496,Z1981,Z1981⟩,⟨(R Z2809 u56 56),Z5964,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z325 u8 8),Z3875,(R Z6994 u44 44),(R Z325 u8 8)⟩,⟨(R Z1462 u76 76),(R (R Z5201 u20 20) u106 106),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2229,Z5587,Z2229,Z2229⟩,⟨Z3023,(R Z6122 u88 88),Z3023,Z3023⟩⟩,⟨⟨(R Z563 u76 76),(R Z4310 u20 20),Z7268,(R Z563 u76 76)⟩,⟨Z1606,(R Z5289 u103 103),Z1606,Z1606⟩,⟨(R u45 Z2397 45),(R Z5690 u106 106),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3232 u64 64),Z6364,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z962,Z4452,(R Z7550 u44 44),Z962⟩,⟨Z1846,(R Z5388 u20 20),Z1846,Z1846⟩,⟨(R u49 Z2578 49),(R Z5791 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3456,(R Z6518 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R Z6799 u44 44),(R u65 Z118 65)⟩,⟨Z1317,(R Z4642 u103 103),Z7789,Z1317⟩,⟨Z2035,Z5519,Z2035,Z2035⟩,⟨(R u120 Z2878 120),Z6000,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u72 Z392 72),Z3963,(R Z7083 u88 88),(R u72 Z392 72)⟩,⟨(R u93 Z1489 93),Z5223,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5618 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3048,Z6164,Z3048,Z3048⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4338 u103 103),(R (R Z7332 u28 28) u88 88),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5311,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u128 Z2478 128),Z5712,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨(R u128 (R u120 Z3301 120) 128),(R (R Z6404 u83 83) u88 88),(R u128 (R u120 Z3301 120) 128),(R u128 (R u120 Z3301 120) 128)⟩⟩,⟨⟨(R u93 Z1077 93),Z4502,(R Z7625 u83 83),(R u93 Z1077 93)⟩,⟨Z1862,(R Z5423 u103 103),Z1862,Z1862⟩,⟨(R Z2649 u56 56),Z5814,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3505,Z6560,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,Z6614,(R u65 Z24 65)⟩,⟨(R Z1143 u88 88),Z4542,(R Z7688 u28 28),(R Z1143 u88 88)⟩,⟨Z1934,Z5449,Z1934,Z1934⟩,⟨(R u113 Z2708 113),(R Z5841 u106 106),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3795,Z6851,(R u65 Z232 65)⟩,⟨Z1360,Z4676,Z1360,Z1360⟩,⟨(R u109 Z2121 109),(R Z5543 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2967,(R Z6052 u83 83),Z2967,Z2967⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4236,Z7131,(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1509 29),(R Z5250 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2323 109),Z5645,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3089 128),Z6220,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4382,(R Z7506 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1770,(R Z5339 u20 20),Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R Z5737 u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3333,(R (R Z6450 u28 28) u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,Z6662,(R u1 Z41 1)⟩,⟨Z1170,Z4572,(R Z7720 u28 28),Z1170⟩,⟨Z1963,Z5476,Z1963,Z1963⟩,⟨(R u120 Z2774 120),Z5868,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z298 u78 78),Z3847,(R Z6947 u88 88),(R Z298 u78 78)⟩,⟨(R Z1411 u83 83),Z4722,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2205,(R Z5569 u106 106),Z2205,Z2205⟩,⟨Z3000,Z6084,Z3000,Z3000⟩⟩,⟨⟨Z538,(R Z4276 u20 20),(R Z7238 u28 28),Z538⟩,⟨(R u29 Z1567 29),Z5274,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2357 109),(R Z5673 u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6274,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z927,Z4425,Z7535,Z927⟩,⟨Z1818,(R Z5373 u20 20),Z1818,Z1818⟩,⟨(R u113 Z2551 113),(R Z5771 u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3384,(R Z6482 u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3697,Z6740,(R u1 Z89 1)⟩,⟨Z1254,Z4616,(R Z7749 u44 44),Z1254⟩,⟨Z1987,Z5501,Z1987,Z1987⟩,⟨(R u120 Z2818 120),Z5976,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u72 Z332 72),Z3879,(R Z7016 u44 44),(R u72 Z332 72)⟩,⟨(R u29 Z1468 29),Z5209,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2233,Z5597,Z2233,Z2233⟩,⟨Z3033,Z6132,Z3033,Z3033⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4316,Z7280,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5293 u106 106),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2421 109),Z5695,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3237,(R Z6374 u44 44),Z3237,Z3237⟩⟩,⟨⟨Z1035,Z4466,(R (R Z7570 u83 83) u88 88),Z1035⟩,⟨Z1850,(R (R Z5400 u20 20) u106 106),Z1850,Z1850⟩,⟨(R u49 Z2588 49),(R Z5796 u106 106),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3463,Z6534,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3739,(R Z6819 u88 88),(R Z139 u83 83)⟩,⟨(R Z1333 u28 28),(R Z4649 u106 106),Z7810,(R Z1333 u28 28)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5524 u103 103),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u49 Z2895 49),Z6008,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z406,Z4198,Z7087,Z406⟩,⟨(R u93 Z1493 93),Z5230,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),Z5623,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3052,(R Z6186 u88 88),Z3052,Z3052⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4345,(R Z7370 u44 44),(R (R Z748 u13 13) u16 16)⟩,⟨Z1712,(R Z5318 u20 20),Z1712,Z1712⟩,⟨(R u49 Z2490 49),(R Z5718 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 (R u120 Z3305 120) 128),(R Z6414 u83 83),(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨Z1091,Z4510,(R (R Z7639 u28 28) u88 88),Z1091⟩,⟨Z1867,Z5428,Z1867,Z1867⟩,⟨(R (R Z2653 u20 20) u56 56),(R (R Z5818 u103 103) u106 106),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,⟨Z3527,(R Z6574 u44 44),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R Z6630 u44 44),(R u65 Z28 65)⟩,⟨(R Z1147 u88 88),Z4547,(R Z7694 u28 28),(R Z1147 u88 88)⟩,⟨Z1943,(R Z5456 u103 103),Z1943,Z1943⟩,⟨Z2731,(R Z5846 u106 106),Z2731,Z2731⟩⟩,⟨⟨(R u14 Z255 14),Z3811,Z6858,(R u14 Z255 14)⟩,⟨Z1380,Z4687,Z1380,Z1380⟩,⟨Z2144,Z5553,Z2144,Z2144⟩,⟨Z2976,(R Z6060 u28 28),Z2976,Z2976⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4247,(R Z7152 u44 44),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1531 93),Z5255,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2328 109),Z5653,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3093,(R Z6242 u83 83),Z3093,Z3093⟩⟩,⟨⟨Z883,(R Z4390 u103 103),(R Z7510 u88 88),Z883⟩,⟨Z1787,(R Z5347 u20 20),Z1787,Z1787⟩,⟨(R u113 Z2521 113),Z5742,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3341,(R Z6458 u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,Z6676,(R u65 Z62 65)⟩,⟨Z1194,Z4586,Z7733,Z1194⟩,⟨Z1969,(R (R Z5481 u103 103) u106 106),Z1969,Z1969⟩,⟨Z2785,(R Z5907 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z316,Z3858,(R Z6952 u44 44),Z316⟩,⟨Z1443,Z4727,Z1443,Z1443⟩,⟨(R Z2212 u44 44),Z5575,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3007,Z6092,Z3007,Z3007⟩⟩,⟨⟨Z555,(R (R Z4284 u20 20) u103 103),(R Z7242 u28 28),Z555⟩,⟨(R u93 Z1581 93),Z5279,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),Z5678,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3158,(R Z6350 u83 83),Z3158,Z3158⟩⟩,⟨⟨Z933,(R Z4440 u103 103),Z7540,Z933⟩,⟨Z1824,(R Z5377 u20 20),Z1824,Z1824⟩,⟨(R u113 Z2555 113),Z5778,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3433,(R Z6494 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3706,Z6755,(R u1 Z99 1)⟩,⟨Z1278,(R (R Z4623 u103 103) u106 106),Z7770,Z1278⟩,⟨Z1996,Z5508,Z1996,Z1996⟩,⟨(R Z2839 u103 103),(R Z5984 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z352 u103 103),Z3883,(R Z7042 u28 28),(R Z352 u103 103)⟩,⟨(R u29 Z1476 29),(R Z5214 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2238,Z5602,Z2238,Z2238⟩,⟨Z3038,Z6140,Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4325,(R Z7309 u28 28),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1644 80),Z5298,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5700,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u128 (R u120 Z3292 120) 128),Z6382,(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨(R Z1039 u83 83),Z4476,(R Z7588 u83 83),(R Z1039 u83 83)⟩,⟨Z1854,(R Z5410 u20 20),Z1854,Z1854⟩,⟨(R u113 Z2602 113),(R Z5801 u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3489,(R Z6542 u44 44),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3760,(R Z6823 u88 88),(R (R Z164 u8 8) u20 20)⟩,⟨Z1346,(R Z4655 u106 106),(R Z7825 u44 44),Z1346⟩,⟨(R u120 Z2070 120),Z5529,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u49 Z2908 49),Z6016,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4212,Z7091,(R u1 Z420 1)⟩,⟨(R u93 Z1497 93),Z5235,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),(R Z5627 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z6196,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u80 Z757 80),Z4352,(R Z7491 u83 83),(R u80 Z757 80)⟩,⟨Z1735,(R Z5324 u20 20),Z1735,Z1735⟩,⟨(R u49 Z2502 49),Z5723,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u128 Z3313 128),(R (R Z6422 u44 44) u83 83),(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨Z1105,(R Z4522 u103 103),(R Z7644 u88 88),Z1105⟩,⟨Z1871,Z5432,Z1871,Z1871⟩,⟨(R u120 Z2661 120),(R Z5823 u103 103),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3542,Z6582,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3560,Z6596,(R u1 Z8 1)⟩,⟨Z1112,(R Z4528 u106 106),(R Z7654 u88 88),Z1112⟩,⟨(R u109 Z1905 109),Z5440,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2672 120),(R Z5830 u103 103),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u72 Z186 72),Z3767,Z6839,(R u72 Z186 72)⟩,⟨Z1353,(R Z4664 u106 106),Z1353,Z1353⟩,⟨(R u120 (R u72 Z2075 72) 120),(R Z5535 u106 106),(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨Z2946,Z6030,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z447 65),(R Z4223 u103 103),(R (R Z7111 u44 44) u88 88),(R u65 Z447 65)⟩,⟨(R u29 Z1502 29),Z5241,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2316 109),(R Z5635 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3082,(R Z6206 u44 44),Z3082,Z3082⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4369,(R Z7497 u83 83),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1757,(R Z5330 u20 20),Z1757,Z1757⟩,⟨(R u113 Z2509 113),(R Z5729 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3321,(R Z6432 u83 83),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R Z6640 u44 44),(R u65 Z34 65)⟩,⟨Z1158,Z4553,(R Z7706 u28 28),Z1158⟩,⟨Z1950,Z5462,Z1950,Z1950⟩,⟨Z2752,Z5855,Z2752,Z2752⟩⟩,⟨⟨(R Z270 u8 8),Z3820,Z6876,(R Z270 u8 8)⟩,⟨Z1390,Z4700,Z1390,Z1390⟩,⟨(R Z2157 u44 44),(R (R Z5559 u103 103) u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2993 u106 106),Z6070,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z512,(R Z4255 u20 20),(R Z7204 u28 28),Z512⟩,⟨(R u29 Z1554 29),Z5262,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5658,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3098,Z6254,Z3098,Z3098⟩⟩,⟨⟨Z920,Z4402,Z7522,Z920⟩,⟨Z1800,(R Z5358 u20 20),Z1800,Z1800⟩,⟨(R u49 Z2526 49),Z5751,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3357,(R (R Z6468 u44 44) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3680,Z6684,(R u65 Z67 65)⟩,⟨(R (R Z1199 u83 83) u88 88),(R Z4594 u106 106),(R Z7741 u44 44),(R (R Z1199 u83 83) u88 88)⟩,⟨Z1975,(R Z5487 u103 103),Z1975,Z1975⟩,⟨Z2805,Z5958,Z2805,Z2805⟩⟩,⟨⟨(R Z321 u8 8),Z3868,(R Z6989 u28 28),(R Z321 u8 8)⟩,⟨Z1454,(R Z5193 u20 20),Z1454,Z1454⟩,⟨Z2223,Z5584,Z2223,Z2223⟩,⟨Z3016,Z6116,Z3016,Z3016⟩⟩,⟨⟨(R Z560 u76 76),(R Z4304 u20 20),Z7257,(R Z560 u76 76)⟩,⟨(R u93 Z1594 93),(R (R Z5285 u103 103) u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2394 45),(R Z5685 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3196 128),(R Z6358 u28 28),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R Z958 u20 20),Z4446,(R Z7546 u44 44),(R Z958 u20 20)⟩,⟨Z1834,(R Z5384 u20 20),Z1834,Z1834⟩,⟨Z2575,Z5787,Z2575,Z2575⟩,⟨Z3452,(R Z6512 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R Z6794 u88 88),(R u1 Z104 1)⟩,⟨(R u93 Z1293 93),(R Z4632 u103 103),Z7782,(R u93 Z1293 93)⟩,⟨Z2030,Z5515,Z2030,Z2030⟩,⟨(R u120 Z2872 120),Z5994,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u72 Z386 72),Z3919,(R Z7056 u88 88),(R u72 Z386 72)⟩,⟨(R u93 Z1486 93),Z5220,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2276,Z5608,Z2276,Z2276⟩,⟨Z3045,Z6150,Z3045,Z3045⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4333,(R (R Z7320 u83 83) u88 88),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5305,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5709 u103 103),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3297 128),Z6394,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨Z1065,(R Z4487 u106 106),(R (R Z7605 u44 44) u83 83),Z1065⟩,⟨Z1859,Z5420,Z1859,Z1859⟩,⟨(R u113 Z2615 113),Z5808,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3500,Z6552,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z6608,(R u65 Z21 65)⟩,⟨Z1139,Z4534,(R (R Z7668 u44 44) u88 88),Z1139⟩,⟨Z1924,Z5445,Z1924,Z1924⟩,⟨(R u49 Z2682 49),(R Z5837 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3774,Z6848,(R u65 Z221 65)⟩,⟨Z1357,(R Z4670 u106 106),Z1357,Z1357⟩,⟨(R u45 Z2090 45),Z5540,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2959,Z6046,Z2959,Z2959⟩⟩,⟨⟨(R u12 Z462 12),(R Z4227 u106 106),Z7128,(R u12 Z462 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5246,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2320 109),Z5641,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3086,Z6214,Z3086,Z3086⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4377,(R Z7503 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1762 u106 106),(R Z5335 u20 20),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2513 113),(R Z5733 u106 106),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3327,(R Z6440 u83 83),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,Z6656,(R u1 Z38 1)⟩,⟨Z1165,(R Z4560 u103 103),(R (R Z7714 u28 28) u44 44),Z1165⟩,⟨Z1960,Z5468,Z1960,Z1960⟩,⟨(R u120 Z2764 120),Z5862,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u72 Z286 72),Z3830,Z6918,(R u72 Z286 72)⟩,⟨(R Z1408 u83 83),Z4706,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2189,(R Z5564 u103 103),Z2189,Z2189⟩,⟨(R Z2997 u106 106),Z6078,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4270 u20 20),(R (R Z7216 u28 28) u83 83),(R u12 Z519 12)⟩,⟨(R u29 Z1564 29),Z5267,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2337 45),(R Z5665 u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6268 u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z924,Z4416,Z7531,Z924⟩,⟨(R Z1814 u103 103),(R Z5368 u20 20),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),Z5758,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3375,(R Z6476 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,Z6704,(R u65 Z71 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4609,Z7745,(R (R Z1225 u8 8) u56 56)⟩,⟨Z1983,Z5497,Z1983,Z1983⟩,⟨(R Z2810 u56 56),Z5966,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u72 Z328 72),Z3876,(R Z7002 u44 44),(R u72 Z328 72)⟩,⟨(R Z1463 u76 76),(R Z5203 u20 20),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2230,Z5589,Z2230,Z2230⟩,⟨Z3028,(R Z6124 u88 88),Z3028,Z3028⟩⟩,⟨⟨Z564,(R Z4312 u20 20),Z7269,Z564⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5290 u103 103),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u45 Z2398 45),(R Z5691 u106 106),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3233 u64 64),Z6366,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1029,Z4458,Z7554,Z1029⟩,⟨Z1847,(R Z5389 u20 20),Z1847,Z1847⟩,⟨(R u49 Z2579 49),(R Z5793 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3458,(R Z6520 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R Z6809 u83 83),(R u65 Z125 65)⟩,⟨Z1327,(R Z4643 u103 103),(R Z7797 u44 44),Z1327⟩,⟨Z2041,Z5520,Z2041,Z2041⟩,⟨(R u128 (R u120 Z2880 120) 128),(R Z6002 u44 44),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4190 u20 20),(R Z7084 u28 28),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1490 93),Z5224,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5619,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3049,Z6180,Z3049,Z3049⟩⟩,⟨⟨Z724,(R Z4340 u103 103),(R (R Z7336 u44 44) u88 88),Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5312,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2479 80),Z5714,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u128 Z3302 128),(R (R Z6408 u28 28) u83 83),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R u93 Z1082 93),Z4506,(R (R Z7635 u28 28) u88 88),(R u93 Z1082 93)⟩,⟨Z1864,(R Z5424 u106 106),Z1864,Z1864⟩,⟨(R (R Z2650 u20 20) u56 56),Z5815,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,⟨Z3506,Z6564,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z6616,(R u65 Z25 65)⟩,⟨(R Z1144 u88 88),Z4543,(R Z7689 u28 28),(R Z1144 u88 88)⟩,⟨Z1936,Z5452,Z1936,Z1936⟩,⟨(R u113 Z2713 113),(R Z5842 u106 106),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3799,Z6852,(R u65 Z233 65)⟩,⟨Z1374,Z4682,Z1374,Z1374⟩,⟨(R u109 Z2122 109),Z5546,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2968,(R Z6054 u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4242,(R Z7138 u44 44),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5251 u106 106),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2324 109),Z5646,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3090 128),Z6224,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4384,(R Z7507 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,(R Z5342 u20 20),Z1782,Z1782⟩,⟨(R u113 Z2517 113),Z5738,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3335,(R (R Z6452 u28 28) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,Z6664,(R u1 Z42 1)⟩,⟨Z1172,Z4578,(R Z7721 u28 28),Z1172⟩,⟨Z1966,Z5478,Z1966,Z1966⟩,⟨(R u120 Z2775 120),Z5872,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z300,Z3848,(R Z6948 u28 28),Z300⟩,⟨(R Z1412 u83 83),Z4723,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2206,(R Z5570 u106 106),Z2206,Z2206⟩,⟨Z3004,Z6086,Z3004,Z3004⟩⟩,⟨⟨Z550,(R Z4278 u20 20),(R Z7239 u28 28),Z550⟩,⟨(R u29 Z1568 29),Z5276,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2363 109),Z5674,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6278,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z930,Z4426,Z7536,Z930⟩,⟨Z1819,(R (R Z5374 u20 20) u103 103),Z1819,Z1819⟩,⟨(R u113 Z2552 113),(R Z5772 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3385,(R Z6484 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3701,(R Z6741 u44 44),(R u1 Z90 1)⟩,⟨(R u29 Z1255 29),Z4618,(R Z7750 u44 44),(R u29 Z1255 29)⟩,⟨Z1990,Z5502,Z1990,Z1990⟩,⟨(R u120 Z2820 120),(R Z5978 u83 83),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u72 Z334 72),Z3880,(R Z7017 u44 44),(R u72 Z334 72)⟩,⟨(R u29 Z1469 29),Z5210,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2235,Z5599,Z2235,Z2235⟩,⟨Z3034,Z6134,Z3034,Z3034⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4317,Z7285,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5295 u106 106),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2424 109),Z5696,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3242 128),(R Z6376 u44 44),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R (R Z1036 u83 83) u88 88),Z4470,(R (R (R Z7571 u44 44) u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨Z1851,(R (R Z5401 u20 20) u106 106),Z1851,Z1851⟩,⟨(R u49 Z2589 49),(R Z5797 u106 106),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3464,Z6536,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R Z6820 u88 88),Z141⟩,⟨Z1335,(R Z4650 u106 106),(R Z7818 u44 44),Z1335⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5525 u106 106),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u49 Z2901 49),Z6010,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4202,(R Z7088 u44 44),(R u1 Z408 1)⟩,⟨(R u93 Z1494 93),Z5232,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2298 45),Z5624,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3054,(R Z6191 u28 28),Z3054,Z3054⟩⟩,⟨⟨(R Z750 u13 13),Z4346,Z7390,(R Z750 u13 13)⟩,⟨Z1723,(R (R Z5319 u20 20) u103 103),Z1723,Z1723⟩,⟨(R u49 Z2491 49),Z5719,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 (R u120 Z3307 120) 128),(R Z6416 u83 83),(R u128 (R u120 Z3307 120) 128),(R u128 (R u120 Z3307 120) 128)⟩⟩,⟨⟨Z1095,Z4514,(R (R Z7640 u28 28) u88 88),Z1095⟩,⟨Z1868,Z5429,Z1868,Z1868⟩,⟨(R (R Z2654 u20 20) u56 56),(R (R Z5820 u103 103) u106 106),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,⟨Z3531,(R Z6576 u44 44),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,(R Z6632 u44 44),(R u65 Z29 65)⟩,⟨Z1148,Z4548,(R Z7697 u28 28),Z1148⟩,⟨Z1945,(R Z5457 u106 106),Z1945,Z1945⟩,⟨Z2734,(R Z5850 u106 106),Z2734,Z2734⟩⟩,⟨⟨(R u14 Z256 14),Z3813,Z6859,(R u14 Z256 14)⟩,⟨(R Z1382 u28 28),Z4688,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2145,Z5554,Z2145,Z2145⟩,⟨Z2979,Z6062,Z2979,Z2979⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4248,(R Z7154 u44 44),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1533 93),Z5256,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2329,Z5654,Z2329,Z2329⟩,⟨Z3094,(R Z6244 u83 83),Z3094,Z3094⟩⟩,⟨⟨(R Z904 u20 20),(R Z4392 u103 103),(R Z7513 u28 28),(R Z904 u20 20)⟩,⟨Z1788,(R Z5349 u20 20),Z1788,Z1788⟩,⟨Z2522,Z5744,Z2522,Z2522⟩,⟨Z3351,(R Z6460 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,Z6678,(R u65 Z63 65)⟩,⟨(R (R Z1195 u83 83) u88 88),Z4588,(R Z7734 u44 44),(R (R Z1195 u83 83) u88 88)⟩,⟨Z1971,(R Z5482 u103 103),Z1971,Z1971⟩,⟨Z2787,Z5915,Z2787,Z2787⟩⟩,⟨⟨Z317,Z3860,Z6953,Z317⟩,⟨Z1444,Z4728,Z1444,Z1444⟩,⟨(R Z2213 u44 44),Z5576,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3009,Z6094,Z3009,Z3009⟩⟩,⟨⟨Z556,(R (R Z4288 u20 20) u106 106),Z7248,Z556⟩,⟨(R u93 Z1590 93),Z5280,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2384 45),Z5679,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3179 u64 64),(R Z6352 u83 83),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z934,(R Z4441 u106 106),Z7541,Z934⟩,⟨Z1825,(R Z5379 u20 20),Z1825,Z1825⟩,⟨(R u113 Z2556 113),Z5780,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3434,(R Z6496 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3707,Z6756,(R u1 Z100 1)⟩,⟨(R u93 Z1281 93),(R (R Z4624 u103 103) u106 106),Z7771,(R u93 Z1281 93)⟩,⟨Z1998,Z5510,Z1998,Z1998⟩,⟨(R u120 Z2867 120),(R Z5986 u28 28),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u72 Z380 72),Z3884,Z7045,(R u72 Z380 72)⟩,⟨(R u29 Z1477 29),(R Z5215 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2239,Z5603,Z2239,Z2239⟩,⟨Z3041,(R Z6142 u44 44),Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4326,Z7311,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5300,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5701,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3293 128),Z6384,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R (R Z1040 u83 83) u88 88),Z4477,(R Z7589 u83 83),(R (R Z1040 u83 83) u88 88)⟩,⟨Z1855,(R Z5411 u20 20),Z1855,Z1855⟩,⟨(R u113 Z2603 113),Z5802,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3491,(R Z6544 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3762,(R Z6829 u28 28),(R u72 Z173 72)⟩,⟨Z1347,(R Z4656 u106 106),Z7835,Z1347⟩,⟨(R u72 Z2071 72),Z5530,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u113 Z2921 113),Z6018,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4214,Z7092,(R u1 Z421 1)⟩,⟨(R u93 Z1498 93),Z5236,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5630 u103 103),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z6198,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u80 Z759 80),Z4358,(R Z7492 u83 83),(R u80 Z759 80)⟩,⟨Z1736,(R Z5326 u20 20),Z1736,Z1736⟩,⟨(R u49 Z2505 49),Z5724,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3317,(R (R Z6424 u44 44) u83 83),Z3317,Z3317⟩⟩,⟨⟨Z1107,(R Z4523 u103 103),(R (R Z7645 u44 44) u88 88),Z1107⟩,⟨(R u45 Z1873 45),Z5434,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2662,(R Z5825 u103 103),Z2662,Z2662⟩,⟨Z3545,Z6584,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3561,(R Z6602 u44 44),(R u1 Z18 1)⟩,⟨Z1114,Z4529,(R (R Z7660 u44 44) u88 88),Z1114⟩,⟨(R u109 Z1906 109),Z5441,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2673 120),(R Z5831 u103 103),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z191 u76 76),Z3769,Z6840,(R Z191 u76 76)⟩,⟨Z1354,(R Z4666 u106 106),Z1354,Z1354⟩,⟨(R u120 (R u72 Z2076 72) 120),Z5536,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨Z2947,Z6034,Z2947,Z2947⟩⟩,⟨⟨Z455,(R Z4224 u103 103),(R Z7113 u88 88),Z455⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5242,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2317 109),(R Z5636 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3083 128),(R Z6208 u44 44),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4370,(R Z7499 u83 83),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1759 u106 106),(R Z5331 u20 20),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2510 113),(R Z5730 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3323,(R Z6434 u83 83),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z6644 u44 44),Z35⟩,⟨Z1160,Z4554,(R Z7707 u28 28),Z1160⟩,⟨Z1951,Z5463,Z1951,Z1951⟩,⟨Z2754,Z5856,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z276 72),Z3821,Z6887,(R u72 Z276 72)⟩,⟨Z1392,Z4702,Z1392,Z1392⟩,⟨(R Z2158 u44 44),(R Z5560 u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2994,Z6072,Z2994,Z2994⟩⟩,⟨⟨(R u12 Z513 12),(R Z4256 u20 20),Z7206,(R u12 Z513 12)⟩,⟨(R u29 Z1555 29),Z5263,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2334 45),Z5660,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3102,Z6256,Z3102,Z3102⟩⟩,⟨⟨Z921,Z4404,Z7523,Z921⟩,⟨Z1811,(R Z5363 u20 20),Z1811,Z1811⟩,⟨(R u49 Z2527 49),Z5752,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3359,(R Z6470 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3682,Z6692,(R u65 Z68 65)⟩,⟨(R Z1200 u83 83),(R Z4596 u106 106),Z7742,(R Z1200 u83 83)⟩,⟨Z1976,(R Z5489 u106 106),Z1976,Z1976⟩,⟨Z2806,Z5960,Z2806,Z2806⟩⟩,⟨⟨(R Z322 u8 8),Z3873,Z6992,(R Z322 u8 8)⟩,⟨Z1457,(R Z5197 u20 20),Z1457,Z1457⟩,⟨Z2224,Z5585,Z2224,Z2224⟩,⟨Z3017,(R Z6118 u83 83),Z3017,Z3017⟩⟩,⟨⟨(R Z561 u76 76),(R Z4306 u20 20),Z7262,(R Z561 u76 76)⟩,⟨(R u93 Z1595 93),(R Z5286 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2395 45),(R Z5686 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3197 128),(R Z6360 u28 28),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R Z959 u20 20),Z4449,(R Z7547 u44 44),(R Z959 u20 20)⟩,⟨Z1837,(R Z5385 u20 20),Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R (R Z5789 u103 103) u106 106),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3454,(R Z6514 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,Z6797,(R u65 Z115 65)⟩,⟨(R u93 Z1299 93),(R Z4638 u103 103),Z7783,(R u93 Z1299 93)⟩,⟨Z2031,Z5516,Z2031,Z2031⟩,⟨(R u128 (R u120 Z2874 120) 128),Z5996,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3931,Z7064,(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1487 93),Z5221,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2285,Z5612,Z2285,Z2285⟩,⟨Z3046,Z6154,Z3046,Z3046⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4334,(R Z7323 u83 83),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5306,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2474 80),(R Z5710 u106 106),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u128 (R u120 Z3298 120) 128),Z6396,(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨(R u93 Z1070 93),Z4490,(R (R Z7612 u44 44) u83 83),(R u93 Z1070 93)⟩,⟨Z1860,Z5421,Z1860,Z1860⟩,⟨(R Z2626 u83 83),Z5809,(R Z2626 u83 83),(R Z2626 u83 83)⟩,⟨Z3501,Z6554,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,Z6610,(R u65 Z22 65)⟩,⟨Z1140,Z4535,(R (R Z7669 u44 44) u88 88),Z1140⟩,⟨Z1930,(R Z5446 u103 103),Z1930,Z1930⟩,⟨(R u49 Z2687 49),(R Z5838 u106 106),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3793,(R Z6849 u44 44),(R u65 Z226 65)⟩,⟨Z1358,(R Z4671 u106 106),Z1358,Z1358⟩,⟨(R u45 Z2095 45),Z5541,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2962,Z6048,Z2962,Z2962⟩⟩,⟨⟨(R u14 Z466 14),(R Z4228 u106 106),Z7129,(R u14 Z466 14)⟩,⟨(R u29 Z1507 29),Z5248,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2321 109),Z5642,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3087,Z6216,Z3087,Z3087⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4378,(R Z7504 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1763 u106 106),(R Z5337 u20 20),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2514 113),(R Z5735 u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3328,(R Z6442 u83 83),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,Z6658,(R u1 Z39 1)⟩,⟨Z1167,(R Z4561 u106 106),(R (R Z7715 u28 28) u44 44),Z1167⟩,⟨Z1961,(R Z5473 u103 103),Z1961,Z1961⟩,⟨(R u120 Z2772 120),Z5866,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u72 Z289 72),Z3842,(R Z6921 u28 28),(R u72 Z289 72)⟩,⟨Z1409,Z4707,Z1409,Z1409⟩,⟨Z2203,(R Z5565 u103 103),Z2203,Z2203⟩,⟨(R Z2998 u106 106),Z6080,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4273 u20 20),(R (R Z7227 u28 28) u88 88),(R u12 Z522 12)⟩,⟨(R u29 Z1565 29),(R Z5270 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5667,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6270,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z925,Z4418,(R Z7532 u44 44),Z925⟩,⟨Z1815,(R Z5371 u20 20),Z1815,Z1815⟩,⟨(R u49 Z2532 49),Z5760,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3380,(R Z6478 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z87,Z3691,Z6723,Z87⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z4612,Z7746,(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z1984,Z5498,Z1984,Z1984⟩,⟨(R u120 Z2815 120),Z5968,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u72 Z329 72),Z3877,Z7003,(R u72 Z329 72)⟩,⟨(R Z1464 u76 76),(R Z5207 u20 20),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2231,Z5593,Z2231,Z2231⟩,⟨Z3029,(R Z6128 u28 28),Z3029,Z3029⟩⟩,⟨⟨(R u12 Z567 12),Z4313,(R Z7272 u44 44),(R u12 Z567 12)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5291 u103 103),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u109 Z2409 109),(R Z5692 u106 106),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3234 u64 64),Z6367,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1030,Z4462,Z7559,Z1030⟩,⟨Z1848,(R (R Z5392 u20 20) u103 103),Z1848,Z1848⟩,⟨(R u49 Z2586 49),(R Z5794 u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3460,(R Z6524 u28 28),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3737,(R Z6810 u83 83),(R u65 Z127 65)⟩,⟨(R Z1328 u28 28),(R Z4644 u103 103),(R Z7798 u44 44),(R Z1328 u28 28)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5521,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u128 (R u120 Z2883 120) 128),(R Z6004 u44 44),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4194,Z7085,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1491 93),(R Z5228 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2293 u76 76),Z5620,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3050,(R Z6182 u83 83),Z3050,Z3050⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4342 u106 106),(R Z7339 u88 88),(R (R Z746 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5313 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z5715,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 Z3303 128),(R Z6410 u83 83),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨(R u93 Z1083 93),Z4507,(R (R (R Z7636 u28 28) u44 44) u88 88),(R u93 Z1083 93)⟩,⟨Z1865,Z5425,Z1865,Z1865⟩,⟨(R (R Z2651 u20 20) u56 56),Z5816,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3521,Z6570,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,Z6620,(R u65 Z26 65)⟩,⟨(R Z1145 u88 88),Z4544,(R (R Z7690 u28 28) u44 44),(R Z1145 u88 88)⟩,⟨Z1937,Z5453,Z1937,Z1937⟩,⟨(R u113 Z2719 113),(R Z5844 u106 106),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z244,Z3800,(R Z6856 u44 44),Z244⟩,⟨Z1375,Z4684,Z1375,Z1375⟩,⟨(R u109 Z2128 109),(R Z5551 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2970,(R Z6056 u88 88),Z2970,Z2970⟩⟩,⟨⟨(R u12 Z475 12),Z4243,Z7139,(R u12 Z475 12)⟩,⟨(R u93 Z1527 93),Z5252,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2325 109),Z5651,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3091 128),Z6228,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4386,(R Z7508 u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1783,(R Z5343 u20 20),Z1783,Z1783⟩,⟨(R u113 Z2518 113),Z5740,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3337,(R Z6454 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,Z6668,(R u1 Z44 1)⟩,⟨Z1174,Z4580,(R Z7724 u28 28),Z1174⟩,⟨Z1967,Z5479,Z1967,Z1967⟩,⟨(R u120 Z2776 120),Z5875,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z314,Z3854,Z6950,Z314⟩,⟨Z1440,Z4724,Z1440,Z1440⟩,⟨Z2209,(R Z5571 u106 106),Z2209,Z2209⟩,⟨Z3005,Z6088,Z3005,Z3005⟩⟩,⟨⟨Z551,(R Z4280 u20 20),(R Z7240 u28 28),Z551⟩,⟨(R u29 Z1569 29),(R Z5277 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2381 u78 78) u106 106),Z5675,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6280,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z931,Z4434,Z7537,Z931⟩,⟨Z1821,(R (R Z5375 u20 20) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2553 113),(R Z5773 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3427,(R Z6486 u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3703,(R Z6753 u28 28),(R u1 Z91 1)⟩,⟨(R u29 Z1266 29),Z4620,Z7761,(R u29 Z1266 29)⟩,⟨Z1993,Z5506,Z1993,Z1993⟩,⟨(R u120 Z2822 120),(R Z5980 u83 83),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z340,Z3881,Z7029,Z340⟩,⟨(R u29 Z1472 29),Z5211,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2236,(R Z5600 u103 103),Z2236,Z2236⟩,⟨Z3035,Z6136,Z3035,Z3035⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4318,(R Z7307 u83 83),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5296 u106 106),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2435,Z5697,Z2435,Z2435⟩,⟨Z3263,Z6378,Z3263,Z3263⟩⟩,⟨⟨(R (R Z1037 u83 83) u88 88),Z4472,(R (R (R Z7581 u28 28) u44 44) u83 83),(R (R Z1037 u83 83) u88 88)⟩,⟨Z1852,(R Z5403 u20 20),Z1852,Z1852⟩,⟨(R u49 Z2590 49),(R Z5799 u106 106),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3465,Z6538,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3758,(R Z6821 u88 88),(R u12 Z150 12)⟩,⟨Z1342,(R Z4652 u106 106),(R Z7819 u44 44),Z1342⟩,⟨(R u120 Z2068 120),Z5526,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u49 Z2902 49),Z6012,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4206,Z7089,(R u1 Z414 1)⟩,⟨(R u93 Z1495 93),Z5233,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2299 45),(R (R Z5625 u103 103) u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z6192 u28 28),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4349,(R (R Z7489 u83 83) u88 88),(R u80 Z755 80)⟩,⟨Z1733,(R Z5321 u20 20),Z1733,Z1733⟩,⟨(R u49 Z2496 49),Z5720,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 (R u120 Z3308 120) 128),(R Z6418 u83 83),(R u128 (R u120 Z3308 120) 128),(R u128 (R u120 Z3308 120) 128)⟩⟩,⟨⟨Z1096,Z4516,(R (R Z7641 u28 28) u88 88),Z1096⟩,⟨Z1869,Z5430,Z1869,Z1869⟩,⟨(R u120 Z2659 120),(R (R Z5821 u103 103) u106 106),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3536,Z6578,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3615,(R Z6634 u44 44),(R u65 Z30 65)⟩,⟨Z1149,Z4550,(R (R Z7698 u28 28) u44 44),Z1149⟩,⟨Z1946,Z5458,Z1946,Z1946⟩,⟨Z2742,(R Z5851 u106 106),Z2742,Z2742⟩⟩,⟨⟨(R u14 Z264 14),Z3816,(R Z6863 u44 44),(R u14 Z264 14)⟩,⟨(R Z1383 u28 28),Z4690,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2146,Z5556,Z2146,Z2146⟩,⟨Z2985,Z6064,Z2985,Z2985⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4250,Z7165,(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1535 93),Z5257,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2330 45),(R Z5655 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3095 128),(R Z6246 u88 88),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4395 u106 106),(R Z7514 u28 28),(R Z906 u20 20)⟩,⟨Z1789,(R Z5350 u20 20),Z1789,Z1789⟩,⟨(R u49 Z2523 49),Z5745,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3352,(R Z6462 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,Z6680,(R u65 Z64 65)⟩,⟨(R (R Z1196 u83 83) u88 88),(R Z4589 u103 103),Z7735,(R (R Z1196 u83 83) u88 88)⟩,⟨Z1972,(R Z5483 u103 103),Z1972,Z1972⟩,⟨Z2801,Z5935,Z2801,Z2801⟩⟩,⟨⟨Z318,Z3861,(R (R Z6971 u28 28) u88 88),Z318⟩,⟨Z1448,Z4730,Z1448,Z1448⟩,⟨(R Z2214 u44 44),Z5578,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3011,Z6096,Z3011,Z3011⟩⟩,⟨⟨Z557,(R Z4293 u20 20),Z7249,Z557⟩,⟨(R u93 Z1591 93),Z5282,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2385 45),(R (R Z5680 u103 103) u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3181 u64 64),(R Z6354 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z953,(R Z4442 u106 106),Z7542,Z953⟩,⟨Z1828,(R Z5380 u20 20),Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z5781,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3437,(R Z6500 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3708,(R Z6757 u44 44),(R u1 Z101 1)⟩,⟨(R u93 Z1286 93),(R Z4626 u103 103),(R Z7776 u44 44),(R u93 Z1286 93)⟩,⟨Z1999,Z5512,Z1999,Z1999⟩,⟨(R u128 (R u120 Z2868 120) 128),(R Z5988 u28 28),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3885,Z7050,(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5216,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2240,Z5605,Z2240,Z2240⟩,⟨Z3042,(R Z6144 u44 44),Z3042,Z3042⟩⟩,⟨⟨(R u14 Z688 14),Z4328,Z7312,(R u14 Z688 14)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5301,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5705,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 Z3294 128),Z6386,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R Z1041 u88 88),(R Z4481 u103 103),(R (R Z7590 u44 44) u83 83),(R Z1041 u88 88)⟩,⟨Z1856,(R Z5415 u20 20),Z1856,Z1856⟩,⟨(R u113 Z2604 113),Z5804,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3495,Z6546,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3763,(R Z6830 u28 28),(R u72 Z174 72)⟩,⟨Z1348,(R Z4661 u106 106),Z7844,Z1348⟩,⟨(R u120 (R u72 Z2072 72) 120),Z5531,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u113 Z2927 113),Z6020,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4216,Z7093,(R u65 Z434 65)⟩,⟨(R u93 Z1499 93),Z5238,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),(R Z5631 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3079 128),Z6200,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z767,Z4364,(R Z7493 u83 83),Z767⟩,⟨Z1737,(R Z5327 u20 20),Z1737,Z1737⟩,⟨(R u113 Z2506 113),(R (R Z5725 u103 103) u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3318,(R Z6426 u83 83),Z3318,Z3318⟩⟩,⟨⟨Z1108,(R Z4524 u103 103),(R Z7646 u88 88),Z1108⟩,⟨(R u45 Z1885 45),(R Z5435 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u120 Z2666 120),(R Z5826 u103 103),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3546,Z6586,Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37457 ok37457)
