import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s33185 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 57349) (lf 57349)) (node (lf 10330573011789929414664) (lf 8264916049926136627228) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4094009373) (lf 1130493676490096662) (lf 4094009373) (lf 4094009373)) (node (lf 12987084341976450662480) (lf 9932570644) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 13745036271621) (lf 3391869) (lf 13745036271621) (lf 13745036271621)) (node (lf 1368103) (lf 8264952087519248678956) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 1130537657895387172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 197919140266084) (lf 130853695766576) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 1171471) (lf 11677491246) (lf 1171471) (lf 1171471)) (node (lf 25841409253391) (lf 117659958689846) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097464516) (lf 1130537660042870852) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1684411689229664342) (lf 972874282441310256) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 15944596496389) (lf 6715398548333900709904) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702859460757) (lf 137998105182220) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415255) (lf 891787499989942280) (lf 135804250415255) (lf 135804250415255)) (lf 3326231))) (node (node (node (lf 1597579) (lf 3342673) (lf 1597579) (lf 1597579)) (node (lf 1286299) (lf 105563585773596) (lf 1286299) (lf 1286299)) (node (lf 4228243487) (lf 1130538756467507222) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 118757322850326) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370117) (lf 9664225296) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879637157) (lf 7896125292435443646508) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453641) (lf 1130533259983028262) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429720636300764741676) (lf 135253084520516) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11745239183) (lf 918844288233209928) (lf 11745239183) (lf 11745239183)) (node (lf 35737416622097) (lf 123158993305676) (lf 35737416622097) (lf 35737416622097)) (node (lf 130856783528078) (lf 10402725968) (lf 130856783528078) (lf 130856783528078)) (node (lf 16510779608) (lf 972886378143219782) (lf 16510779608) (lf 16510779608))) (node (node (lf 99516339626117) (lf 8265042144118633463824) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 16845488142) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384921) (lf 118756651761676) (lf 14564384921) (lf 14564384921)) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 10551816850382935736334) (lf 7084333437505344225310) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115624304816) (lf 2056272) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047258181) (lf 792716004769005590) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 918841536836894748) (lf 1155085) (lf 1155085)) (node (lf 15772000427) (lf 8265006131814288850990) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 96764002959387) (lf 110514274869385) (lf 110514274869385)) (node (lf 1958119) (lf 16375513192) (lf 1958119) (lf 1958119))) (node (node (lf 26939175837705) (lf 6346364587667236257808) (lf 26939175837705) (lf 26939175837705)) (node (lf 106114751766673) (lf 137997836550152) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 138004682096744) (lf 14430134419) (lf 14430134419)) (lf 3162371)) (node (node (lf 100615582834835) (lf 7379472332187444281368) (lf 100615582834835) (lf 100615582834835)) (node (lf 1405154423445291032) (lf 85221681463310) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810635) (lf 76971183112204) (lf 1810635) (lf 1810635)) (lf 3359023))) (node (node (node (lf 2617434119) (lf 3342703) (lf 2617434119) (lf 2617434119)) (node (lf 1400995) (lf 105563719991326) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 747687708499165220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 96768163708966) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321394720901) (lf 810742501865848876) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304007577765) (lf 7527172400960118521908) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 138004547862584) (lf 1679437) (lf 1679437)) (node (lf 16443662515) (lf 972867685371543588) (lf 16443662515) (lf 16443662515))) (node (node (lf 96766755192968) (lf 6420178585559972954128) (lf 96766755192968) (lf 96766755192968)) (node (lf 16308920467) (lf 1130484879725854732) (lf 16308920467) (lf 16308920467)) (node (lf 1098997070428668052) (lf 9127264264) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3293449)) (node (node (lf 7896026205551489900690) (lf 8265006119719660945432) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056383) (lf 137998641856532) (lf 2056383) (lf 2056383)) (node (lf 1810637) (lf 135249460641806) (lf 1810637) (lf 1810637)) (lf 3359035)))) (node (node (node (node (lf 548883) (lf 3227975) (lf 548883) (lf 548883)) (node (lf 119307280507029) (lf 7895990175650529263644) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953559213) (lf 137998776074262) (lf 12953559213) (lf 12953559213)) (node (lf 1585337444088873040) (lf 9932963860) (lf 1585337444088873040) (lf 1585337444088873040))) (node (node (lf 9740205143286557491204) (lf 3506557) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144912193109418018) (lf 7896026213243641315372) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 127008023060679) (lf 137999849816102) (lf 127008023060679) (lf 127008023060679)) (node (lf 197919140249672) (lf 13288128568) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 25840603750411) (lf 12080021539) (lf 25840603750411) (lf 25840603750411)) (node (lf 91277957943850287122169870) (lf 8265042170506912530496) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 138001997496390) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880247) (lf 96764003221552) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321931657363) (lf 95667175669776) (lf 86321931657363) (lf 86321931657363)) (node (lf 1098981675319574676) (lf 137998105378828) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798002144061571222) (lf 78074720927756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391773))) (node (node (node (lf 872488965) (lf 3277145) (lf 872488965) (lf 872488965)) (node (lf 10478020865789331144716) (lf 7896125283639350624284) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819292335) (lf 16845684774) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 738672806019235862) (lf 1876131) (lf 1876131))) (node (node (lf 13490069641) (lf 918823944382414872) (lf 13490069641) (lf 13490069641)) (node (lf 96768164659336) (lf 117659287601196) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933703852101) (lf 1130537658029604902) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676941) (lf 135253218738246) (lf 15906676941) (lf 15906676941))) (node (node (lf 96217938911367) (lf 963882476215304259) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879702701) (lf 698136016694919176) (lf 11879702701) (lf 11879702701)) (node (lf 44535388905489) (lf 130852286480464) (lf 44535388905489) (lf 44535388905489)) (lf 2056427)) (node (node (lf 6641530511650192507012) (lf 112159850332176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642742935) (lf 1130494775464869902) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777865) (lf 140746884644876) (lf 1777865) (lf 1777865)) (lf 3326245))) (node (node (node (lf 13221601413) (lf 3342691) (lf 13221601413) (lf 13221601413)) (node (lf 855771350710796430) (lf 6715425577628246376478) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140750441922736) (lf 2056296) (lf 140750441922736) (lf 140750441922736)) (node (lf 7315693605) (lf 96768029491236) (lf 7315693605) (lf 7315693605))) (node (node (lf 42333143932939) (lf 783715955963707422) (lf 42333143932939) (lf 42333143932939)) (node (lf 1417261) (lf 8265042160611307880494) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 1130533260654116912) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17248936173) (lf 135256305746036) (lf 17248936173) (lf 17248936173))) (node (node (lf 10035244958226898321416) (lf 7379382255796850196496) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1581233) (lf 1130512367248523272) (lf 1581233) (lf 1581233)) (node (lf 14161584277) (lf 1130537662727225452) (lf 14161584277) (lf 14161584277)) (lf 3227907)) (node (node (lf 118208171548823) (lf 7379481339386699038744) (lf 118208171548823) (lf 118208171548823)) (node (lf 516139) (lf 1130534357884059662) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 90169483231246) (lf 1827019) (lf 1827019)) (lf 3211569))) (node (node (node (lf 9597689991) (lf 3277173) (lf 9597689991) (lf 9597689991)) (node (lf 10773348927599370608674) (lf 112160789856286) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125907840344261) (lf 137999715598372) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927751) (lf 11140726822) (lf 7449927751) (lf 7449927751))) (node (node (lf 112710479126669) (lf 900827139401121836) (lf 112710479126669) (lf 112710479126669)) (node (lf 6936768500368374268044) (lf 8265060178308352278580) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 891820488761327684) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007157) (lf 7305793448880598712356) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 7379409277394614468624) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579221) (lf 738675560435449868) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254355) (lf 118756383326216) (lf 65426915254355) (lf 65426915254355)) (lf 3211535)) (node (node (lf 1253401) (lf 112160387203096) (lf 1253401) (lf 1253401)) (node (lf 1400987) (lf 1130512368053829652) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 7305649321597894688782) (lf 6510338135) (lf 6510338135)) (lf 3522875)))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 972861642219094152) (lf 98966515908636) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12684992669) (lf 85222218137622) (lf 12684992669) (lf 12684992669)) (node (lf 140752589652184) (lf 738671706507608084) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 9731907719) (lf 684626312694005776) (lf 9731907719) (lf 9731907719)) (node (lf 12282355879) (lf 7527136367765052981292) (lf 12282355879) (lf 12282355879)) (node (lf 8486466154191170060422) (lf 1130512369261789222) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 15838576696) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365067) (lf 12214362166) (lf 87420906365067) (lf 87420906365067)) (node (lf 7010555477762724118670) (lf 112163071557696) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040681615) (lf 1062958374113345606) (lf 16040681615) (lf 16040681615)) (node (lf 135805995245751) (lf 118753162035256) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10537312403) (lf 7527091316375616405520) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 1130534357749841932) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 6051207673089068548108) (lf 1777753) (lf 1777753)) (lf 3522845))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1409392645) (lf 1409392645)) (node (lf 103914386137229) (lf 123155772080156) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 1269816) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 738672809240461334) (lf 1990891) (lf 1990891))) (node (node (lf 2885804043) (lf 711654507528044572) (lf 2885804043) (lf 2885804043)) (node (lf 11812520072) (lf 8264952088618760306734) (lf 11812520072) (lf 11812520072)) (node (lf 48933166948361) (lf 138000520904752) (lf 48933166948361) (lf 48933166948361)) (node (lf 1067481769849749676) (lf 15972810832) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6420178585566483398790) (lf 14362001443) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953460911) (lf 1130485978969063432) (lf 12953460911) (lf 12953460911)) (node (lf 1513262256791060496) (lf 138003205652568) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 208915800162364)) (node (node (lf 47830836387863) (lf 6715317487938654404632) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974220161190) (lf 882790748645785614) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272217) (lf 7305649320498383061004) (lf 15101272217) (lf 15101272217)) (lf 3260711))) (node (node (node (lf 1105927) (lf 3260777) (lf 1105927) (lf 1105927)) (node (lf 8191210140077751713934) (lf 7896017198347805163550) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 614467) (lf 16846274670) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 11006509092) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 900809546275553310) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416781) (lf 117659421818926) (lf 59926672416781) (lf 59926672416781)) (node (lf 118760746287240) (lf 107762541953080) (lf 118760746287240) (lf 118760746287240)) (node (lf 17181819116) (lf 7969741127546529169444) (lf 17181819116) (lf 17181819116))) (node (node (lf 10035389090457605734408) (lf 5829873768000938803216) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3691421747) (lf 137997836943368) (lf 3691421747) (lf 3691421747)) (node (lf 16443449493) (lf 78074452492296) (lf 16443449493) (lf 16443449493)) (lf 3326211)) (node (node (lf 100615985488019) (lf 7084360455804573614104) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 1130485979774369812) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 107761669537806) (lf 2056403) (lf 2056403)) (lf 3277107))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (node (lf 11611185285) (lf 6641611587432091074604) (lf 11611185285) (lf 11611185285)) (node (lf 125907571875973) (lf 972867689868099620) (lf 125907571875973) (lf 125907571875973)) (node (lf 6912794663) (lf 134151559610406) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835717) (lf 11544059948) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709974640019669132) (lf 7379562420672666271798) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12248998395249496195084) (lf 1130522266879852612) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2007283) (lf 9002902910864219226148) (lf 2007283) (lf 2007283))) (node (node (lf 14161191059) (lf 6641602564839673528336) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412501) (lf 792718755963994124) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 882780298319167496) (lf 48934106488855) (lf 48934106488855)) (lf 3457297)) (node (node (lf 31337759301641) (lf 6346391615862070296604) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 85222084116500) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 9076536752677232869390) (lf 1843423) (lf 1843423)) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 1335431) (lf 1335431)) (node (lf 118757524668552) (lf 7379562406379015110684) (lf 118757524668552) (lf 118757524668552)) (node (lf 4362592303) (lf 1130533258909286422) (lf 4362592303) (lf 4362592303)) (node (lf 876647) (lf 972858889278717972) (lf 876647) (lf 876647))) (node (node (lf 13490004103) (lf 783715955024183312) (lf 13490004103) (lf 13490004103)) (node (lf 15503646887) (lf 7527172396562072010796) (lf 15503646887) (lf 15503646887)) (node (lf 57729259987013) (lf 1130522264866586662) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742797) (lf 108864805060676) (lf 7315742797) (lf 7315742797))) (node (node (lf 96216999387271) (lf 1008913531800387648) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959783715618958) (lf 112163608428616) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040845455) (lf 1130538759688732742) (lf 16040845455) (lf 16040845455)) (node (lf 17249001689) (lf 107759119499332) (lf 17249001689) (lf 17249001689))) (node (node (lf 10537345173) (lf 8265006115321614434320) (lf 10537345173) (lf 10537345173)) (node (lf 65424767508519) (lf 1130538755796418572) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287234073) (lf 9395699724) (lf 53332287234073) (lf 53332287234073)) (lf 3473695))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 990895282651873428) (lf 7527046288075924013086) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11806492703664705601592) (lf 16845930564) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8929278100447367282850) (lf 7305658333195195957270) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 783715955829489692) (lf 13624254603) (lf 13624254603)) (node (lf 7181033515) (lf 7896026214343152943150) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874249) (lf 1130512369932877872) (lf 57729796874249) (lf 57729796874249)) (node (lf 201218077835310) (lf 129756868477016) (lf 201218077835310) (lf 201218077835310))) (node (node (lf 44531361898509) (lf 15033720928) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879702673) (lf 1130493675550572552) (lf 11879702673) (lf 11879702673)) (node (lf 1761491) (lf 1130537661385048152) (lf 1761491) (lf 1761491)) (lf 8657838145)) (node (node (lf 47832447049751) (lf 85772107743256) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558581) (lf 85221681266702) (lf 35737953558581) (lf 35737953558581)) (node (lf 614427) (lf 8707601870102859120652) (lf 614427) (lf 614427)) (lf 3375405))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (node (lf 352291) (lf 7379562407478526738462) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 16846340214) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 130852890460196) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787531) (lf 10940039198) (lf 112709673787531) (lf 112709673787531)) (node (lf 90673421238059478307651596) (lf 100067638165556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772262603) (lf 10402529336) (lf 15772262603) (lf 15772262603)) (node (lf 17181802672) (lf 9445480653445977653284) (lf 17181802672) (lf 17181802672))) (node (node (lf 792713258540826760) (lf 7526974222785304559632) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12148170899) (lf 1130537656016338952) (lf 12148170899) (lf 12148170899)) (node (lf 16443285653) (lf 6124994647185017716744) (lf 16443285653) (lf 16443285653)) (lf 3547567)) (node (node (lf 118208171532423) (lf 98966247473176) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056381) (lf 1130493676355878932) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 9530310670) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3424567))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 15369281669) (lf 95669054717996) (lf 15369281669) (lf 15369281669)) (node (lf 1630279) (lf 1130533259848810532) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 108863462883376) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046280383705464964) (lf 864786796906020910) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189349391) (lf 109963377180726) (lf 26941189349391) (lf 26941189349391)) (node (lf 112713566560397) (lf 1130533261996294212) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007221) (lf 9076770951952484466724) (lf 2007221) (lf 2007221))) (node (node (lf 1220629) (lf 7527046280379342618640) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 1130511268005314572) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 7969876220142187741192) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3162391)) (node (node (lf 48929945329673) (lf 86871887822876) (lf 48929945329673) (lf 48929945329673)) (node (lf 532541) (lf 1130537656821645332) (lf 532541) (lf 532541)) (node (lf 1843297) (lf 82473304375316) (lf 1843297) (lf 1843297)) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 10330573028832560988180) (lf 94568469331996) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 499757) (lf 747682760361295894) (lf 499757) (lf 499757)) (node (lf 1585320401457315920) (lf 107762072190996) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 40133852274697) (lf 3416479) (lf 40133852274697) (lf 40133852274697)) (node (lf 56628540203047) (lf 98967589650476) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430052551) (lf 1107975678689460260) (lf 14430052551) (lf 14430052551)) (node (lf 1621353597059760200) (lf 134152230699056) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 17043571204107) (lf 819754099167117364) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026049777679) (lf 123157516910646) (lf 61026049777679) (lf 61026049777679)) (node (lf 990904631520952460) (lf 1107993270875504708) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1684411689229664310) (lf 882802289357127728) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 29139004497941) (lf 7379481334988652527632) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 972862741059141644) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 972852292208951304) (lf 135804116066455) (lf 135804116066455)) (lf 3408153))) (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 1302683) (lf 7527172387765978988572) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 11007123492) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 135249997512726) (lf 1892581) (lf 1892581))) (node (node (lf 13490004101) (lf 734173610880778264) (lf 13490004101) (lf 13490004101)) (node (lf 11208532105) (lf 8265060173910305767468) (lf 11208532105) (lf 11208532105)) (node (lf 57730333745223) (lf 1071947981182058534) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726093) (lf 13288210502) (lf 15906726093) (lf 15906726093))) (node (node (lf 96217938911371) (lf 13423108168) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416605713) (lf 123159664394326) (lf 35737416605713) (lf 35737416605713)) (node (lf 130856783495310) (lf 16845176912) (lf 130856783495310) (lf 130856783495310)) (node (lf 17181884632) (lf 118754235842640) (lf 17181884632) (lf 17181884632))) (node (node (lf 10537312389) (lf 109960827043856) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 738675560569667598) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384969) (lf 9396092940) (lf 14564384969) (lf 14564384969)) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (node (lf 10551960965571011592206) (lf 7527055295275178770462) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1153027620231151792) (lf 14496235547) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258149) (lf 82468741251094) (lf 7047258149) (lf 7047258149))) (node (node (lf 15944059559947) (lf 10940022812) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745452171) (lf 105564793733166) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 96767425970224) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911023) (lf 16509747304) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 6420151563962208682000) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953460909) (lf 882790748243132424) (lf 12953460909) (lf 12953460909)) (node (lf 16309182611) (lf 134150821412968) (lf 16309182611) (lf 16309182611)) (lf 3187075)) (node (node (lf 118207768879251) (lf 7527046284777389129752) (lf 118207768879251) (lf 118207768879251)) (node (lf 516157) (lf 137998239596558) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 9445705820233207054348) (lf 2056413) (lf 2056413)) (lf 3457327))) (node (node (node (lf 4764917767) (lf 3482023) (lf 4764917767) (lf 4764917767)) (node (lf 1466531) (lf 7896107270340352737310) (lf 1466531) (lf 1466531)) (node (lf 11953940559313576148996) (lf 792723704772952100) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986815079) (lf 11140530214) (lf 7986815079) (lf 7986815079))) (node (node (lf 95117487743109) (lf 819749701120606252) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915728511117) (lf 7896107282434980642868) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162635) (lf 138004682096696) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577880275) (lf 90166933258276) (lf 16577880275) (lf 16577880275))) (node (node (lf 96766755176584) (lf 6641539514444890226704) (lf 96766755176584) (lf 96766755176584)) (node (lf 8929043885775664726162) (lf 698140415009931276) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269451923604) (lf 107761266884616) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3326217)) (node (node (lf 7896026202252887867526) (lf 105563317338136) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466539) (lf 882790749048438804) (lf 1466539) (lf 1466539)) (node (lf 1810589) (lf 6125057700878335901710) (lf 1810589) (lf 1810589)) (lf 3391803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 119307280507017) (lf 8264925057125391384604) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559197) (lf 882790749182656534) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095064) (lf 134150351650836) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 9740205143287027277830) (lf 3539325) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144907794593103878) (lf 8264961094718503436332) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118210990497927) (lf 882796796832153638) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 655416) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750407) (lf 12080930868) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403519221927) (lf 109964048269376) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062970472097415308) (lf 1130522267014070342) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577781975) (lf 972874283515314224) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516071190675) (lf 7084360451406527102992) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 1062934733606715404) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076770979996205891734) (lf 81373255860236) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3440925))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (node (lf 1279038238836817932) (lf 8265060165114212745244) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819292319) (lf 11812429872) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 7231862349700968775702) (lf 1925351) (lf 1925351))) (node (node (lf 13490135177) (lf 10200834072) (lf 13490135177) (lf 13490135177)) (node (lf 11812520100) (lf 123156845821996) (lf 11812520100) (lf 11812520100)) (node (lf 57729796874309) (lf 1107976778201088038) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676909) (lf 14496235600) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671480967) (lf 13690830883) (lf 10671480967) (lf 10671480967)) (node (lf 106114751783085) (lf 1130481580922486792) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395921) (lf 138004682096720) (lf 53331750395921) (lf 53331750395921)) (lf 8658002029)) (node (node (lf 1237015) (lf 117657408552976) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 792718756098211854) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564270233) (lf 6125057699778824273932) (lf 14564270233) (lf 14564270233)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3178857) (lf 11074183301) (lf 11074183301)) (node (lf 999886538786652302) (lf 7084360459103108497438) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441906352) (lf 15838961772) (lf 140750441906352) (lf 140750441906352)) (node (lf 7852564549) (lf 11006312484) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957921293) (lf 810737553727979550) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964941) (lf 109962840309806) (lf 59926403964941) (lf 59926403964941)) (node (lf 110514207752328) (lf 1071953478740197424) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040960177) (lf 747687701855387684) (lf 16040960177) (lf 16040960177))) (node (node (lf 10035389073414974177288) (lf 7526956208386795044880) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1450129) (lf 85221278613512) (lf 1450129) (lf 1450129)) (node (lf 14832836805) (lf 1130538762373087342) (lf 14832836805) (lf 14832836805)) (lf 3260675)) (node (node (lf 100615582834823) (lf 7527055291976643887128) (lf 100615582834823) (lf 100615582834823)) (node (lf 516123) (lf 1130537656418992142) (lf 516123) (lf 516123)) (node (lf 2056415) (lf 91268994875406) (lf 2056415) (lf 2056415)) (lf 3244337))) (node (node (node (lf 10134560903) (lf 3309941) (lf 10134560903) (lf 10134560903)) (node (lf 10773348923200854310916) (lf 8265105202209998159902) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713432342661) (lf 882795697320525860) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 118758396592166) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552868493) (lf 918828892922937388) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 112162266251316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162573) (lf 1130512371275055172) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852679221) (lf 7969876235535350530084) (lf 7852679221) (lf 7852679221))) (node (node (lf 3422740499) (lf 7526983229984559317008) (lf 3422740499) (lf 3422740499)) (node (lf 64325255864371) (lf 1130493675819008012) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587159) (lf 9127657480) (lf 48934106587159) (lf 48934106587159)) (lf 3244303)) (node (node (lf 13745439023113) (lf 8265105198911463276568) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056363) (lf 85222083919892) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 7969732108252646506510) (lf 6510338079) (lf 6510338079)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (node (lf 118757524684948) (lf 7896026204447548293148) (lf 118757524684948) (lf 118757524684948)) (node (lf 864795044384964764) (lf 137998776270870) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 843877) (lf 7305649324896429572116) (lf 843877) (lf 843877))) (node (node (lf 110510650499207) (lf 774708755769425936) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745419399) (lf 7896071249239915102252) (lf 11745419399) (lf 11745419399)) (node (lf 1646665) (lf 91269867634726) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 16375513144) (lf 15906726059) (lf 15906726059))) (node (node (lf 96216999387275) (lf 900827140743299136) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651750) (lf 8265105220901695832128) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040845511) (lf 1130533262130511942) (lf 16040845511) (lf 16040845511)) (node (lf 1112522164304265398) (lf 6979977272) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12147925139) (lf 100065222246416) (lf 12147925139) (lf 12147925139)) (node (lf 31339772796967) (lf 1098963530625744908) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348809) (lf 90169349013516) (lf 53332287348809) (lf 53332287348809)) (lf 3359007))) (node (node (node (lf 2483134469) (lf 3539291) (lf 2483134469) (lf 2483134469)) (node (lf 121506572181645) (lf 6420241643651337650206) (lf 121506572181645) (lf 121506572181645)) (node (lf 70922862534705) (lf 2056248) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925315) (lf 8781388851895389683734) (lf 1925315) (lf 1925315))) (node (node (lf 80396297311661228071944203) (lf 878288799225069596) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11812503688) (lf 98967723868206) (lf 11812503688) (lf 11812503688)) (node (lf 57729259970569) (lf 882802294390292528) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 16375513168) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 14362632278) (lf 1187857) (lf 1187857)) (node (lf 11879702673) (lf 10402988040) (lf 11879702673) (lf 11879702673)) (node (lf 1513262256791027728) (lf 1130533263338471512) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 208915800096828)) (node (node (lf 47832447000599) (lf 7379400274593406222360) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974220161174) (lf 1130511268139532302) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564270233) (lf 738667310071709708) (lf 14564270233) (lf 14564270233)) (lf 3309863))) (node (node (node (lf 1006706695) (lf 3309929) (lf 1006706695) (lf 1006706695)) (node (lf 1335331) (lf 98966650126366) (lf 1335331) (lf 1335331)) (node (lf 680003) (lf 16375832692) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 118758262374436) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017446539126980612) (lf 963859941058854942) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 123156980039726) (lf 59926403915789) (lf 59926403915789)) (node (lf 5167996939) (lf 138001863180344) (lf 5167996939) (lf 5167996939)) (node (lf 140753462198448) (lf 747687705076613156) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 79724190736521) (lf 6346382602065745772560) (lf 79724190736521) (lf 79724190736521)) (node (lf 7717969971) (lf 1062934733338279944) (lf 7717969971) (lf 7717969971)) (node (lf 16443482309) (lf 639585917635510280) (lf 16443482309) (lf 16443482309)) (lf 3350935)) (node (node (lf 118208171532435) (lf 7379508360984463310872) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 9932333076) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 108861181181966) (lf 1728667) (lf 1728667)) (lf 3424565))) (node (node (node (lf 11208351879) (lf 3277175) (lf 11208351879) (lf 11208351879)) (node (lf 15369347237) (lf 7379481350381815316524) (lf 15369347237) (lf 15369347237)) (node (lf 15369609413) (lf 1130522264732368932) (lf 15369609413) (lf 15369609413)) (node (lf 16577847527) (lf 135251071254566) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552966797) (lf 11543273516) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488437388) (lf 8265006136212335362102) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124497688531386380) (lf 107762542248004) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16443662517) (lf 972867686445547556) (lf 16443662517) (lf 16443662517))) (node (node (lf 12013723795) (lf 6715389541134645952528) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 1130500272888872972) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 74772159856648) (lf 65426915254295) (lf 65426915254295)) (lf 3490065)) (node (node (lf 48929945346057) (lf 7084261378811794538524) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575925) (lf 137998642249748) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 78070694739982) (lf 1827031) (lf 1827031)) (lf 3473729)))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 1597575) (lf 1597575)) (node (lf 237595) (lf 7527136358968959959068) (lf 237595) (lf 237595)) (node (lf 4362592287) (lf 1071941933532561430) (lf 4362592287) (lf 4362592287)) (node (lf 942183) (lf 90170020102166) (lf 942183) (lf 942183))) (node (node (lf 9731907717) (lf 918841536031588368) (lf 9731907717) (lf 9731907717)) (node (lf 100617059360903) (lf 7896107278036934131756) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 91269867831334) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693645) (lf 13153992772) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956871) (lf 12885426211) (lf 9731956871) (lf 9731956871)) (node (lf 1450033) (lf 117661166649416) (lf 1450033) (lf 1450033)) (node (lf 130856783528134) (lf 1153059506604736582) (lf 130856783528134) (lf 130856783528134)) (node (lf 17248985305) (lf 972885278631592004) (lf 17248985305) (lf 17248985305))) (node (node (lf 99516071190661) (lf 105562780467216) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508503) (lf 698140415144149006) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549287205854838808) (lf 107761535320076) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3490079))) (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (node (lf 990895282651873420) (lf 7895981169550786134046) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806492703664705601584) (lf 13288824902) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1876069) (lf 792716001547780118) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 819744752848519196) (lf 11476787339) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 8264961095818015064110) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745161) (lf 96767425773616) (lf 57730333745161) (lf 57730333745161)) (node (lf 201218077802542) (lf 130856380121176) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 26939175854089) (lf 15033172035) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460909) (lf 747682759421771784) (lf 12953460909) (lf 12953460909)) (node (lf 1990867) (lf 1130538760896692312) (lf 1990867) (lf 1990867)) (lf 2105569)) (node (node (lf 84022336846697872777953286) (lf 8264852997332330070040) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772813337) (lf 137998239399950) (lf 31339772813337) (lf 31339772813337)) (node (lf 1558297153620230170) (lf 8781388846397831544844) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3391789))) (node (node (node (lf 1543626759) (lf 3162479) (lf 1543626759) (lf 1543626759)) (node (lf 417827) (lf 7527136360068471586846) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 17180917787) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 134151425392676) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049483) (lf 10603749406) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421238057828838834188) (lf 7896071253637961613364) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 16844980280) (lf 13758980235) (lf 13758980235)) (node (lf 7986913395) (lf 7969786163542802956324) (lf 7986913395) (lf 7986913395))) (node (node (lf 79724123619464) (lf 8264843985735028801552) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308936883) (lf 1130538755527983112) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269854691524) (lf 7305586267904576503816) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 3358983)) (node (node (lf 118209782210711) (lf 8264961083723387158552) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 747682760227078164) (lf 1564851) (lf 1564851)) (node (lf 1843421) (lf 129751902421006) (lf 1843421) (lf 1843421)) (lf 3178809))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 99517413499013) (lf 7084360466799689891884) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687883271) (lf 1071946881670430756) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781927) (lf 11811815472) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046286980976582794) (lf 900815593925050414) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941189316623) (lf 8265060179407863906358) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 1071964473856475204) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443547829) (lf 972868784883367974) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944596496403) (lf 8264916043329066860560) (lf 15944596496403) (lf 15944596496403)) (node (lf 93091568025198314593337364) (lf 891797947766325260) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 882780300735184904) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211543)) (node (node (lf 48932092846101) (lf 6641602571436743295004) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094074925) (lf 1130538756333289492) (lf 4094074925) (lf 4094074925)) (node (lf 70925010329689) (lf 6051207677487115059220) (lf 70925010329689) (lf 70925010329689)) (lf 3178821))))) (node (node (node (node (node (lf 286727) (lf 3162439) (lf 286727) (lf 286727)) (node (lf 10330573028832560988168) (lf 6641611578635998052380) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 499741) (lf 1130494776001740822) (lf 499741) (lf 499741)) (node (lf 1585337444088922200) (lf 9932767252) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 9739988966106397196292) (lf 3441021) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628003266567) (lf 7379517379178834346028) (lf 56628003266567) (lf 56628003266567)) (node (lf 15503794375) (lf 1130538757407031332) (lf 15503794375) (lf 15503794375)) (node (lf 1621353597059760200) (lf 135251742343216) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 25839664226315) (lf 864790095440904244) (lf 25839664226315) (lf 25839664226315)) (node (lf 91276186993368266130636814) (lf 7527172407557188288576) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062962225558880396) (lf 1130538759554515012) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13798700558169410289718) (lf 891809488611885104) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 29139004465157) (lf 7527055287578597376016) (lf 29139004465157) (lf 29139004465157)) (node (lf 846776247694688404) (lf 1130522263121756172) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076798002144061571270) (lf 74773770665992) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3424537))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1269907) (lf 7896107269240841109532) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 16845668388) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 140747555733526) (lf 1990885) (lf 1990885))) (node (node (lf 10268844169) (lf 774708756306296856) (lf 10268844169) (lf 10268844169)) (node (lf 11879637129) (lf 112161729380396) (lf 11879637129) (lf 11879637129)) (node (lf 48933166964745) (lf 1130534359494672422) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726061) (lf 118760544075846) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671480971) (lf 13422362691) (lf 10671480971) (lf 10671480971)) (node (lf 1369121227842879504) (lf 698134917183275016) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1071978770662473870) (lf 129752774836304) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 17181868248)) (node (node (lf 12147990677) (lf 7896125277042280857616) (lf 12147990677) (lf 12147990677)) (node (lf 100617327796375) (lf 1130493675953225742) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384921) (lf 134149814779916) (lf 14564384921) (lf 14564384921)) (lf 3260709))) (node (node (node (lf 10000375941) (lf 3162467) (lf 10000375941) (lf 10000375941)) (node (lf 10551960982613777399830) (lf 7895990176750040891422) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140750441922748) (lf 16846094424) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 972859988790345750) (lf 7852630117) (lf 7852630117))) (node (node (lf 42332338626571) (lf 10469531676) (lf 42332338626571) (lf 42332338626571)) (node (lf 15772016811) (lf 7527172397661583638574) (lf 15772016811) (lf 15772016811)) (node (lf 119310502109321) (lf 138000521297968) (lf 119310502109321) (lf 119310502109321)) (node (lf 1958063) (lf 135255768875116) (lf 1958063) (lf 1958063))) (node (node (lf 44533509398541) (lf 6715299469142098378768) (lf 44533509398541) (lf 44533509398541)) (node (lf 11879686289) (lf 1130511267736879112) (lf 11879686289) (lf 11879686289)) (node (lf 14564352197) (lf 138005084799080) (lf 14564352197) (lf 14564352197)) (lf 3195139)) (node (node (lf 87421443301511) (lf 94568200896536) (lf 87421443301511) (lf 87421443301511)) (node (lf 499763) (lf 1130533258372415502) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 82472901722126) (lf 1810587) (lf 1810587)) (lf 3506479))) (node (node (node (lf 4765048839) (lf 3178869) (lf 4765048839) (lf 4765048839)) (node (lf 1351717) (lf 109961766567966) (lf 1351717) (lf 1351717)) (node (lf 11953940561512599404548) (lf 1130500274499485732) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 107763280150566) (lf 7047274567) (lf 7047274567))) (node (node (lf 112709673787525) (lf 864785697394393132) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577741) (lf 8265042163909842763828) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710733) (lf 138005084799032) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880243) (lf 1071946878650089508) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 6715326490739862650896) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 10403020812) (lf 1482805) (lf 1482805)) (node (lf 1098999269854576788) (lf 108860778528776) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 3522827)) (node (node (lf 7896026205551489900678) (lf 7527172385566955733016) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466523) (lf 1130511268542185492) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 738668407972724750) (lf 14832738461) (lf 14832738461)) (lf 3473723)))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1106053) (lf 1106053)) (node (lf 119307280490633) (lf 95667980976156) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058221) (lf 1130511268676403222) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668572) (lf 135249863294996) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 9740205143287027277828) (lf 3383707) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 10847144912192639614982) (lf 100067101294636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503909063) (lf 1130511269750145062) (lf 15503909063) (lf 15503909063)) (node (lf 7315742795) (lf 14496235576) (lf 7315742795) (lf 7315742795))) (node (node (lf 9961376916589078724614) (lf 12080144436) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 105015105872015) (lf 7896125303430559924288) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040681671) (lf 108862053875782) (lf 16040681671) (lf 16040681671)) (node (lf 16577781943) (lf 107757508788280) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876947) (lf 7527082309176361648144) (lf 10268876947) (lf 10268876947)) (node (lf 9002857884217955877012) (lf 1130533258238197772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 6051198665889813790732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3473693))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 1279055281468424212) (lf 112160655638556) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12819226783) (lf 16845766704) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 7305649325995941199894) (lf 1990887) (lf 1990887))) (node (node (lf 7379382255801213173892) (lf 10939990040) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96768164659336) (lf 6715425586424339398702) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120437257) (lf 1130538757541249062) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906480301) (lf 852048) (lf 15906480301) (lf 15906480301))) (node (node (lf 11745222791) (lf 13691543628) (lf 11745222791) (lf 11745222791)) (node (lf 97318524526737) (lf 698139315229851656) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750363153) (lf 138005084799056) (lf 53331750363153) (lf 53331750363153)) (lf 208915800162412)) (node (node (lf 17044108140563) (lf 123154966773776) (lf 17044108140563) (lf 17044108140563)) (node (lf 135801968320663) (lf 1130500273023090702) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777817) (lf 738667308461096972) (lf 1777817) (lf 1777817)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 999903581552459926) (lf 7379508364282998194206) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 16846258284) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 107763145932836) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143965709) (lf 864780749256523806) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055082509) (lf 112161863598126) (lf 26941055082509) (lf 26941055082509)) (node (lf 972888033719779464) (lf 1130537658700693552) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17248936113) (lf 7231871364596804927524) (lf 17248936113) (lf 17248936113))) (node (node (lf 10035389090457605750796) (lf 7895891089861657165840) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12953460881) (lf 137997836746760) (lf 12953460881) (lf 12953460881)) (node (lf 16443449541) (lf 1130538762775740532) (lf 16443449541) (lf 16443449541)) (lf 3293443)) (node (node (lf 118207768879239) (lf 7895990173451506008088) (lf 118207768879239) (lf 118207768879239)) (node (lf 417835) (lf 1107970730014720014) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 96766553096206) (lf 1826971) (lf 1826971)) (lf 3162419))) (node (node (node (lf 11208302727) (lf 3342709) (lf 11208302727) (lf 11208302727)) (node (lf 10773348927598900822020) (lf 117658348077086) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15369576645) (lf 891802896575283236) (lf 15369576645) (lf 15369576645)) (node (lf 7986798663) (lf 11140923430) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049477) (lf 918841537910636588) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 117659824472116) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 107762542051396) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852564533) (lf 7969885242734605287460) (lf 7852564533) (lf 7852564533))) (node (node (lf 10134659219) (lf 86871082516496) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 747682759690207244) (lf 29140480991253) (lf 29140480991253)) (node (lf 65427317923927) (lf 135249057988616) (lf 65427317923927) (lf 65427317923927)) (lf 3293455)) (node (node (lf 31337759301653) (lf 117657945423896) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056347) (lf 137998642053140) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 738668411193950222) (lf 6376054815) (lf 6376054815)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 972861642219094152) (lf 8264961085922410414108) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564735) (lf 1130522263792844822) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 7969732111551181389844) (lf 876645) (lf 876645))) (node (node (lf 10268778631) (lf 774698305241579536) (lf 10268778631) (lf 10268778631)) (node (lf 15503581351) (lf 8265006130714777223212) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453701) (lf 137999850012710) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234301610) (lf 16509747256) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956875) (lf 918839888039215168) (lf 9731956875) (lf 9731956875)) (node (lf 8781442908838841073806) (lf 117660629778496) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14966907023) (lf 1130534361642156102) (lf 14966907023) (lf 14966907023)) (node (lf 17249001717) (lf 7969885260326791331908) (lf 17249001717) (lf 17249001717))) (node (node (lf 86321931657349) (lf 7379562399781945344016) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772796951) (lf 1130537656284774412) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348761) (lf 91268860657676) (lf 53332287348761) (lf 53332287348761)) (lf 3408159))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 846763051944411276) (lf 6641602572536254922782) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806208975238779568176) (lf 13153894427) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 9002749780780306956310) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 774708756574732316) (lf 9597722763) (lf 9597722763)) (node (lf 3154485291) (lf 7084369475098456277038) (lf 3154485291) (lf 3154485291)) (node (lf 57730333810761) (lf 1130511270421233712) (lf 57730333810761) (lf 57730333810761)) (node (lf 201218077835366) (lf 16509747280) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 9346855575561) (lf 14362001475) (lf 9346855575561) (lf 9346855575561)) (node (lf 1450159) (lf 16845438984) (lf 1450159) (lf 1450159)) (node (lf 1728595) (lf 1071975468972752984) (lf 1728595) (lf 1728595)) (lf 208914994790460)) (node (node (lf 47830836371475) (lf 7526974227183351070744) (lf 47830836371475) (lf 47830836371475)) (node (lf 1107986125593821334) (lf 891797947900542990) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778315) (lf 7969732107153134878732) (lf 778315) (lf 778315)) (lf 3326247))) (node (node (node (lf 1543577607) (lf 3342697) (lf 1543577607) (lf 1543577607)) (node (lf 303139) (lf 8264961087021922041886) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 16846323828) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 11006705700) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321394720907) (lf 963857187447791646) (lf 86321394720907) (lf 86321394720907)) (node (lf 90671650296583557193433100) (lf 7896026217641687826484) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12175328511995280900106) (lf 108862053597240) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15973843120) (lf 9002758795676143108132) (lf 15973843120) (lf 15973843120))) (node (node (lf 97316511015053) (lf 7084252365015470014480) (lf 97316511015053) (lf 97316511015053)) (node (lf 92487031301390908245950482) (lf 1130533257969762312) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832672917) (lf 81372987424776) (lf 14832672917) (lf 14832672917)) (lf 3449251)) (node (node (lf 118209782145171) (lf 7896017195049270280216) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548459) (lf 16845537300) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 9530114062) (lf 2056395) (lf 2056395)) (lf 3359031))) (node (node (node (lf 13355835527) (lf 3309943) (lf 13355835527) (lf 13355835527)) (node (lf 12148056197) (lf 7895990184446622285868) (lf 12148056197) (lf 12148056197)) (node (lf 13758931077) (lf 90170356203556) (lf 13758931077) (lf 13758931077)) (node (lf 16040911047) (lf 140748629475366) (lf 16040911047) (lf 16040911047))) (node (node (lf 6346382602072256233604) (lf 810743601377476654) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 105565330604086) (lf 1433647) (lf 1433647)) (node (lf 12249124496039062568972) (lf 138001863475268) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007269) (lf 8707836070477622345764) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 7084324422609508073488) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 137998104985612) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 74773770469384) (lf 65426780905495) (lf 65426780905495)) (lf 3522833)) (node (node (lf 48932092846103) (lf 7526983236581629083676) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362575917) (lf 1130533258775068692) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 882783597659455502) (lf 14967038111) (lf 14967038111)) (lf 3506497)))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 253979) (lf 7896071240443822080028) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 1130534358420930582) (lf 4228309039) (lf 4228309039)) (node (lf 843843) (lf 10066788374) (lf 843843) (lf 843843))) (node (node (lf 110510650499205) (lf 9663963152) (lf 110510650499205) (lf 110510650499205)) (node (lf 127005875364007) (lf 8265042159511796252716) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852103) (lf 137999850209318) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693613) (lf 118760409858116) (lf 7315693613) (lf 7315693613))) (node (node (lf 96217938927759) (lf 12886237248) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416622125) (lf 123158724870216) (lf 35737416622125) (lf 35737416622125)) (node (lf 122059348295822) (lf 118757658394704) (lf 122059348295822) (lf 122059348295822)) (node (lf 140753999134936) (lf 972886377069412422) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 10268876933) (lf 7527172381168909221904) (lf 10268876933) (lf 10268876933)) (node (lf 65424633159703) (lf 1130485979371716622) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384969) (lf 108861046964236) (lf 14564384969) (lf 14564384969)) (lf 3522847))) (node (node (node (lf 9463472261) (lf 3473761) (lf 9463472261) (lf 9463472261)) (node (lf 8117414155484147122316) (lf 8264916051025648255006) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11806492703664705568816) (lf 16845946950) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7315726437) (lf 792716003158392854) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 819740898585133084) (lf 13624270987) (lf 13624270987)) (node (lf 11745468587) (lf 100067235512366) (lf 11745468587) (lf 11745468587)) (node (lf 99135164195684672269221896) (lf 138000521101360) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1958123) (lf 134154915053656) (lf 1958123) (lf 1958123))) (node (node (lf 44531361898505) (lf 15033983072) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879686289) (lf 1130494775062216712) (lf 11879686289) (lf 11879686289)) (node (lf 1728659) (lf 129752774836328) (lf 1728659) (lf 1728659)) (lf 2105537)) (node (node (lf 84023517546404981246148614) (lf 86871619387416) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558553) (lf 972862741193359374) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 9002749775282748817420) (lf 1827037) (lf 1827037)) (lf 3457325))) (node (node (node (lf 2617368583) (lf 3244399) (lf 2617368583) (lf 2617368583)) (node (lf 1351843) (lf 7896071241543333707806) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 17181139072) (lf 1613893) (lf 1613893)) (node (lf 1099008066820014244) (lf 135250937036836) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 112710479093899) (lf 783720904101576748) (lf 112710479093899) (lf 112710479093899)) (node (lf 130303739125925) (lf 8265006135112823734324) (lf 130303739125925) (lf 130303739125925)) (node (lf 1925323) (lf 138003205521464) (lf 1925323) (lf 1925323)) (node (lf 7852679219) (lf 882795691481956388) (lf 7852679219) (lf 7852679219))) (node (node (lf 792713258540826760) (lf 85771570872336) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12282388627) (lf 698136016963354636) (lf 12282388627) (lf 12282388627)) (node (lf 990910679371776148) (lf 675614716265152520) (lf 990910679371776148) (lf 990910679371776148)) (lf 3178761)) (node (node (lf 6715326495144419672198) (lf 100065759117336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564843) (lf 1130494775867523092) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 130851414065166) (lf 15101305037) (lf 15101305037)) (lf 3211577))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 7379508371979579588652) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504451858498) (lf 1130534359360454692) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15503777959) (lf 118759067680816) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980775231620) (lf 963865988708352046) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026184060967) (lf 112162400469046) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 1130534361507938372) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023543) (lf 1098969576328790054) (lf 2023543) (lf 2023543))) (node (node (lf 29138736029715) (lf 94567664025616) (lf 29138736029715) (lf 29138736029715)) (node (lf 99517816152213) (lf 1130512367516958732) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 891787498379329544) (lf 135804250415303) (lf 135804250415303)) (lf 3277079)) (node (node (lf 48932092846089) (lf 7527046286976412385308) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094074909) (lf 16845553686) (lf 4094074909) (lf 4094074909)) (node (lf 70925010329681) (lf 90169885884436) (lf 70925010329681) (lf 70925010329681)) (lf 3195205))))) (node (node (node (node (node (lf 548871) (lf 3211591) (lf 548871) (lf 548871)) (node (lf 84122774184073) (lf 7527055294175667142684) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 1130500273559961622) (lf 12953559221) (lf 12953559221)) (node (lf 1585337444088922192) (lf 118757188632596) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 9740205138888510980100) (lf 3473789) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 7527091331768779194412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512007) (lf 1130500274633703462) (lf 13490512007) (lf 13490512007)) (node (lf 197919140266056) (lf 13153894456) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 25840603766799) (lf 918833290969448500) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122169894) (lf 7896107289032050409536) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472097464460) (lf 108862053679174) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880279) (lf 972874282441506864) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182836929063844724740) (lf 8264925050528321617936) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098981675319574692) (lf 85221547245580) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8191327264458147414166) (lf 972852293282758664) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375389))) (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (node (lf 1269899) (lf 109961632350236) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 11141341222) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 6125057705276382412822) (lf 1876163) (lf 1876163))) (node (node (lf 110511187435657) (lf 774702703288090648) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879620745) (lf 8265105209906579554348) (lf 11879620745) (lf 11879620745)) (node (lf 57729259986953) (lf 1098969578946330662) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307900154029) (lf 13288407110) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222795) (lf 13423370312) (lf 11745222795) (lf 11745222795)) (node (lf 1369129474381414416) (lf 1130480481410842632) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 53331750395977) (lf 138004547862608) (lf 53331750395977) (lf 53331750395977)) (lf 2056435)) (node (node (lf 12147925125) (lf 8265060158517142978576) (lf 12147925125) (lf 12147925125)) (node (lf 135801968418983) (lf 747682759824424974) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843417) (lf 135249326424076) (lf 1843417) (lf 1843417)) (lf 3309861))) (node (node (node (lf 11074117765) (lf 3195235) (lf 11074117765) (lf 11074117765)) (node (lf 10551960982613777399822) (lf 95668115193886) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1153027620231151792) (lf 1269864) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693637) (lf 91270471270436) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957888523) (lf 774708756708950046) (lf 24740957888523) (lf 24740957888523)) (node (lf 8633859947400709554314) (lf 7896107279136445759534) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118760746303684) (lf 1062946279485440048) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943791) (lf 135255903092846) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398537) (lf 7084234350616960499728) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953460881) (lf 891797947497889800) (lf 12953460881) (lf 12953460881)) (node (lf 16443400389) (lf 138005219033192) (lf 16443400389) (lf 16443400389)) (lf 3219847)) (node (node (lf 100615985504407) (lf 7084333434206809341976) (lf 100615985504407) (lf 100615985504407)) (node (lf 516147) (lf 1071941932995690510) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 6051207674188580175886) (lf 1827027) (lf 1827027)) (lf 3178801))) (node (node (node (lf 79187223900077411688054791) (lf 3195253) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 29140078338053) (lf 7896125284738862252062) (lf 29140078338053) (lf 29140078338053)) (node (lf 13758963909) (lf 90170355810340) (lf 13758963909) (lf 13758963909)) (node (lf 7047274535) (lf 108862791794726) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293082253) (lf 900814494413422636) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 109963242962996) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 138005219033144) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224480056519836713138) (lf 1107975676205924388) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 7084261372214724771856) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579237) (lf 16845471756) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 9127460872) (lf 1761367) (lf 1761367)) (lf 3244301)) (node (node (lf 7896026205551422750854) (lf 109961363914776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056371) (lf 891797948303196180) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 7231862345302922264590) (lf 1826911) (lf 1826911)) (lf 3506491)))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1138821) (lf 1138821)) (node (lf 84122707067016) (lf 8264952078723155656732) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685058205) (lf 1130512368188047382) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668568) (lf 6125057704176870785044) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 84122371432583) (lf 684626310546522128) (lf 84122371432583) (lf 84122371432583)) (node (lf 88859811120685952352403462) (lf 7379562415175108132908) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430036103) (lf 891803996086911014) (lf 14430036103) (lf 14430036103)) (node (lf 7315742763) (lf 852024) (lf 7315742763) (lf 7315742763))) (node (node (lf 9961448974183116652550) (lf 864791188510081078) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 8265060184905422045248) (lf 131403384938639) (lf 131403384938639)) (node (lf 13624729743) (lf 138001997692998) (lf 13624729743) (lf 13624729743)) (node (lf 16577650871) (lf 107759119401016) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626131) (lf 98965710602256) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098981675319459988) (lf 1071941932861472780) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9076798001593970114710) (lf 82472767504396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490077))) (node (node (node (lf 4630585349) (lf 3473755) (lf 4630585349) (lf 4630585349)) (node (lf 1279055281468424204) (lf 117658213859356) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 864796144030826654) (lf 458779) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892515) (lf 7969732112650693017622) (lf 1892515) (lf 1892515))) (node (node (lf 1006739467) (lf 10201096216) (lf 1006739467) (lf 1006739467)) (node (lf 11141415048) (lf 7084360467899201519662) (lf 11141415048) (lf 11141415048)) (node (lf 57730333745221) (lf 1153059504457252902) (lf 57730333745221) (lf 57730333745221)) (node (lf 130307497500845) (lf 15838576720) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745353871) (lf 13690830915) (lf 11745353871) (lf 11745353871)) (node (lf 11879702701) (lf 1130484879457419272) (lf 11879702701) (lf 11879702701)) (node (lf 1513254010118275088) (lf 118757658525784) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 1711438234930479164)) (node (node (lf 30238650343447) (lf 6346382606463792283672) (lf 30238650343447) (lf 30238650343447)) (node (lf 855784546461073558) (lf 137998239203342) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272265) (lf 7231862344203410636812) (lf 15101272265) (lf 15101272265)) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3228009) (lf 13221798021) (lf 13221798021)) (node (lf 999903581552459918) (lf 7527082316872943042590) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 581699) (lf 15973179502) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 108862657576996) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217707533) (lf 864777994370547742) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416805) (lf 8265105211006091182126) (lf 59926672416805) (lf 59926672416805)) (node (lf 118760746303624) (lf 1130538758212337712) (lf 118760746303624) (lf 118760746303624)) (node (lf 17248919729) (lf 7305658340891777351716) (lf 17248919729) (lf 17248919729))) (node (node (lf 10035389090457605750792) (lf 83572547584016) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1466419) (lf 1130522262853320712) (lf 1466419) (lf 1466419)) (node (lf 14564237461) (lf 76974940848136) (lf 14564237461) (lf 14564237461)) (lf 3318163)) (node (node (lf 118209782161559) (lf 95667712540696) (lf 118209782161559) (lf 118209782161559)) (node (lf 11584834534455200006170) (lf 1130538755930636302) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728715) (lf 9529917454) (lf 1728715) (lf 1728715)) (lf 3195187))) (node (node (node (lf 13355786375) (lf 3211639) (lf 13355786375) (lf 13355786375)) (node (lf 12148121765) (lf 123155906297886) (lf 12148121765) (lf 12148121765)) (node (lf 13490495621) (lf 1130512369127571492) (lf 13490495621) (lf 13490495621)) (node (lf 7986798631) (lf 130853024677926) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093893) (lf 11543085091) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488486540) (lf 123157382692916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124497688531386436) (lf 138001863278660) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1675403390463279156) (lf 891802893152731172) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 12013707411) (lf 6420241635954756255760) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 1130494775330652172) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 7305658325498614562824) (lf 65426915254343) (lf 65426915254343)) (lf 3408145)) (node (node (lf 48929945346069) (lf 123155503644696) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150015983770) (lf 1130522263658627092) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 9002749776382260445198) (lf 15101321431) (lf 15101321431)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 118757524684936) (lf 100066027552796) (lf 118757524684936) (lf 118757524684936)) (node (lf 4362592311) (lf 137998776467478) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 738671709728833556) (lf 942181) (lf 942181))) (node (node (lf 110511187370119) (lf 878296495001272336) (lf 110511187370119) (lf 110511187370119)) (node (lf 12282290311) (lf 105564659515436) (lf 12282290311) (lf 12282290311)) (node (lf 48933166964805) (lf 972868789379727398) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 17180917816) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365063) (lf 1008911880586788928) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959783715651726) (lf 123158187999296) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040648847) (lf 1130537660177088582) (lf 16040648847) (lf 16040648847)) (node (lf 16577896665) (lf 972885277557784644) (lf 16577896665) (lf 16577896665))) (node (node (lf 99516339658901) (lf 7527136352371890192400) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772698647) (lf 1107970729880502284) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106505241) (lf 96766418878476) (lf 48934106505241) (lf 48934106505241)) (lf 3440927))) (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (node (lf 990878240020267148) (lf 7084324430306089467934) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 96718788228421268288241712) (lf 13154607172) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990819) (lf 9076536757075279380502) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 878296495806578716) (lf 11476770955) (lf 11476770955)) (node (lf 3154468875) (lf 7379517380278345973806) (lf 3154468875) (lf 3154468875)) (node (lf 48933703852041) (lf 891809493645049904) (lf 48933703852041) (lf 48933703852041)) (node (lf 1648378493627318318) (lf 14496366680) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 26939175854093) (lf 15033172003) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953460911) (lf 738675560167014408) (lf 12953460911) (lf 12953460911)) (node (lf 7718232147) (lf 1130534362850115672) (lf 7718232147) (lf 7718232147)) (lf 2105473)) (node (node (lf 47830836371463) (lf 7895909108658213191704) (lf 47830836371463) (lf 47830836371463)) (node (lf 1107989974220062870) (lf 1130512367651176462) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778267) (lf 738667311682322444) (lf 778267) (lf 778267)) (lf 3162411))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (node (lf 319523) (lf 100066161770526) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 16510050422) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 129753378816036) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743115) (lf 1008895937332641822) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238059478307651620) (lf 8264961099116549947444) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679563) (lf 138001997414456) (lf 1679563) (lf 1679563)) (node (lf 17181819056) (lf 9076545771971115532324) (lf 17181819056) (lf 17181819056))) (node (node (lf 97316511015049) (lf 7379400270195359711248) (lf 97316511015049) (lf 97316511015049)) (node (lf 12282405043) (lf 1071941932593037320) (lf 12282405043) (lf 12282405043)) (node (lf 16443482261) (lf 82472499068936) (lf 16443482261) (lf 16443482261)) (lf 3514795)) (node (node (lf 100615985488007) (lf 8264952076524132401176) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548443) (lf 738675560972320788) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 118756785979406) (lf 1663131) (lf 1663131)) (lf 3408183))) (node (node (node (lf 11208417415) (lf 3342711) (lf 11208417415) (lf 11208417415)) (node (lf 15369412773) (lf 8264925065921484406828) (lf 15369412773) (lf 15369412773)) (node (lf 8412634141899923931268) (lf 1062939682415673380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 11811618864) (lf 16040911015) (lf 16040911015))) (node (node (lf 7526974222789667537028) (lf 819750800632234030) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941189349415) (lf 8265042165009354391606) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124497688531337228) (lf 1062957274601717828) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16443547829) (lf 8781623046772594769956) (lf 16443547829) (lf 16443547829))) (node (node (lf 7748434236364146507923) (lf 7379472327789397770256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 882790748511567884) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151174) (lf 882780299124572168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277077)) (node (node (lf 31337759285257) (lf 7895918118056491204636) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575901) (lf 1130534358286712852) (lf 4362575901) (lf 4362575901)) (node (lf 1826975) (lf 972855590743834638) (lf 1826975) (lf 1826975)) (lf 3522881)))) (node (node (node (node (lf 1335435) (lf 3293521) (lf 1335435) (lf 1335435)) (node (lf 221195) (lf 8265006121918684200988) (lf 221195) (lf 221195)) (node (lf 4228309023) (lf 1130537656955863062) (lf 4228309023) (lf 4228309023)) (node (lf 942147) (lf 10066984982) (lf 942147) (lf 942147))) (node (node (lf 10268778629) (lf 10939924496) (lf 10268778629) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 109962706092076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 1062940781927301158) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315497005) (lf 13154189380) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671497359) (lf 12885450816) (lf 10671497359) (lf 10671497359)) (node (lf 26941189365777) (lf 117661435084876) (lf 26941189365777) (lf 26941189365777)) (node (lf 130855441318030) (lf 138003205521488) (lf 130855441318030) (lf 130855441318030)) (node (lf 17181884660) (lf 108858631127110) (lf 17181884660) (lf 17181884660))) (node (node (lf 12147957909) (lf 7896107262643771342864) (lf 12147957909) (lf 12147957909)) (node (lf 93694038668630720082395158) (lf 10403037198) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777879) (lf 9395896332) (lf 1777879) (lf 1777879)) (lf 3178789))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 1302559) (lf 94568603549726) (lf 1302559) (lf 1302559)) (node (lf 11806492703664571351088) (lf 1269840) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7852597349) (lf 7969786155846221561878) (lf 7852597349) (lf 7852597349))) (node (node (lf 7453250302387237781643) (lf 918823944650850332) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 7896071250339426730030) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125765) (lf 1130522265537675312) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943791) (lf 135254426697816) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398543) (lf 5829855753602429288464) (lf 44533509398543) (lf 44533509398543)) (node (lf 1450157) (lf 792718755695558664) (lf 1450157) (lf 1450157)) (node (lf 16309215443) (lf 138004547862632) (lf 16309215443) (lf 16309215443)) (lf 17248821441)) (node (node (lf 87421443301523) (lf 7084324427007554584600) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953542169) (lf 1130522263255973902) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810643) (lf 9076536751577721241612) (lf 1810643) (lf 1810643)) (lf 3506477))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 1368227) (lf 8265006123018195828766) (lf 1368227) (lf 1368227)) (node (lf 11953940561512800755778) (lf 17181925504) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892455) (lf 140748495257636) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835723) (lf 878297596391964716) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390243469) (lf 105565196386356) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663115) (lf 16845176888) (lf 1663115) (lf 1663115)) (node (lf 16577896691) (lf 891802890870915108) (lf 16577896691) (lf 16577896691))) (node (node (lf 96766755192972) (lf 6346391609265000529936) (lf 96766755192972) (lf 96766755192972)) (node (lf 16308953267) (lf 698139315498287116) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269854691476) (lf 96766150443016) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 3211529)) (node (node (lf 7895918115861830975622) (lf 7527136356769936703512) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564827) (lf 1130500273425743892) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 134149948997646) (lf 15101304989) (lf 15101304989)) (lf 3277113))) (node (node (node (lf 40133315338247) (lf 3375485) (lf 40133315338247) (lf 40133315338247)) (node (lf 8412526040113556504708) (lf 7527082324569524437036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736542807803314182) (lf 1098968479434702884) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1621353597059760200) (lf 11812012080) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7527046286980976582788) (lf 1008901984982138926) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61026184060943) (lf 8265105215404137693238) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629901) (lf 1098986071620747332) (lf 130306960629901) (lf 130306960629901)) (node (lf 65428660084791) (lf 96762392412208) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 29139004465171) (lf 6641611572038928285712) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996881045) (lf 85221547048972) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 7969885227341442498568) (lf 119311441649815) (lf 119311441649815)) (lf 3293463)) (node (node (lf 10330428896601853558792) (lf 7895981168451274506268) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499765) (lf 738675561106538518) (lf 499765) (lf 499765)) (node (lf 70925010280529) (lf 91269397528596) (lf 70925010280529) (lf 70925010280529)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p33185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41f63b1907b8fd6203c7fe466d889e19b42b78480a0f3214c342485590aa1ed283bc39706ee1f6c82850758cce0e5c8288ff120d941ce7c18806a0e320d43d9506f8e861fea836c63d0d0941ae34290699fbe212a833c2e3046240ca832c2fd05151636226864b08c5162e2c585c70b19418e29c8588a0c31b7c32b8638800701540de80030111417e1ce905090ab1fac42a86809b6700b40148db2a0bb40f402c885301121d8641a8760876f19e40378490876b0ed41ed83b6a0b700f40a990169f9f09547e7505184ae414282cc1e303c2004408f80aca0af095c1cc828d1fe21a1a82ac8710ed5414e008800d03b9414633380610519413e12b816703da0e5c14681bd0f621df642f877c871f09d40d3838b871e0f4c1c5504d8be6120c2c24e07839217d42c4486f8332178c2af460d8be21832380c6210e02211c43e886e9c030fe42018a7a83cb079470081f91d1907960fb81fd1c0d07860f2801703c1412e20d85eb1f7d412626b851c9bf337e47038e8d03da38826fcd0491c0207d46fc504983f607bc70e504782da06a22d7c5af208b1cec3075043819e3f1434f82d92083221c3dec8630f7940fe291851b017a04c281ec6650d0940ee15a8308a073196c13f5037875a0aaa81ac5490bb140ce05a80f4a0630494012429f885610b414f502f8cb6069413f502d88520eba815c16d03bd40a63f58854a04f199c812c06520471a14810c743109509ae12a803305a609aa80fc73d0db140760d28388a03702d409850198be6176280bc0b501f13d861118f610bb1402e0c8900aa02b097c809c67b053d40462de85c10a35403e19d8448849b17dc12646118676111a307c6110b7a183a3f4c3cf0ff21fa23ecc8790fb140362f185590879402e2f1843c849f10b4127423b844208ea804c0b501ed401e29d86e690cf213443e8866a00b098415f80249fdf01647f7500387320a32800c75d0e871d0c402847e9fff006431c4ffd8ce211fe227847e90d3173428e47a58f4a217c4344ffb84be19dc31c4ff99e961d727fbc0870f431e847fac87d0ebd1f2e43887ca9fe71a0c1458ff19e96212a40fc835103d1f1e43d87c69fdf113c23f80871fdb201443d875c9fd712e424f8b489fd333941b98bf89fcf18e439386e30bb13f961e787ed111a1f8221bc419086d118622684609fc7113c23e4fe18f3e3f7e43d88049fbb17142eb85029fb709541354fd980d602b27ebc2ab05660a4c056493f929a25140dc893e9fab113432084ab08c13f4e3b387a29fa317c43054fcf86e6190c01b826c9f9b190425786848fb70f043d5887b0fb503fe15e80bb026103ee07d800f01fd3f2e295814c9e9b10ac7a64fbf9f7e18127e4c5e108ce140a7e3c21d083e06bc1224faf88323eba7e2c4030d3e1cca7e1c3f90bd23f063038fbf88763ef641f88410fe91b4e111824c88970cdc369444988960f4422447478ebe1d1600587470e893e361958f6a8f5320ec3c2c8790f0901fe321826a800b050c02c8053000a37547c68eb0800b05040a1807f00ae00140008e7b1cd23ab415086611d16394432187a90d0a3a6c42687470f4209b41b983751c0a15647594fbb8a8e154c2ec4fb98cc21a1a414c007000220a27dbc35f07dd3ed62f085069f671be43904fb186ae0ec27d7c3f908751f767c387dc9f5b21ec42547df90be1f7a7d5c45504ba013c0124fa98bc21762435cfa70d09216e43d885a8e9f1d3c4354bc797922f1c2ec4fa79f0e21327d2c65b009e11da7d1c40708853e8641a88009f0f21f43d047a98cc2190400280011f0e1a14067885504d61d4e3a987a8817f089c05f48298c821a147bb8462904f217c4144793904e1e4a7cfc4d70a051d663ce86070eb2210a7cacf950f253e7612f829e9f3705b40ee4f99825e0c5a7cbc41104713e5644688369f27068c0c880249f2306340ce80248473178c11c4f8f8bc215727c6c5171d45093e2fb8223025e093a7bfc2211efd3e2e12f867d053d3e2620584468ecf21c43b34f878cc23dea7c2c5b31e551dde42f877690b321c442c4f8390fa1ff2411c88d10453e063b988388f77220c3dd4827911a21fa3aac755104d3dfe2f2840b04753df640088350f4d3ce62f28f389ef7001c000864108c23de63428f778ffa21f44264f7586621102442c7d310f222127b9c2bd06253dc679a88889edf030434b8f649edb069c23a85649ed710242204f6981de08ea7b3c26104c60fba7b2c2bd05dd3d4620b8f508f6f3d5421c47898fde1dce44187888eaf1d5c3b942bb8e861edc15d4f6384de10341744f6182ea09327afc45908b617627aec1790dd2157a7adc3571eb30af420683ee845b086c1164f5782f2080a7aac8810fdd3d4e207819708793d461a883a29e9f067c10c4f4d8446071c1264f4b90f61eaa3fbc7590fed21163a188450c411f0e43187c28f8322343e04f4982da00927a3c223049d3d1629c855e9103220c4404f438fda3d0644687928f3721043cd4f3f81820bba79ec40708813cee20682ea9e730884079841104753cde20c83f704360c7421d80cb0fea08bc79ac7570f1d3cce10d80cb045e3cc60a6843f8f12220c3b742398442066411c443d844208e21e1c43f078610f2797c21b07ee08b2796c21d0bd6106c1224f2b81560862794c3bd082e10f2793c69507d21762792c4dd0a35) (ReplayFast.packedGroup 6 0x1c82881c5f7049544061cb83991c6d43fe3a687b2a1fb13a46c950fb9b9204e46c9480f80d6203c008809f1fe543e67bb90ec9fe33fc487650f780ba043482a87af2182420c3338eeea1eb43b4320803921e721347c190c2a167017485950f18cce0a2a877c81f10a543b63208682a1d719d424850e99bda127c6f450d190961a02866cded0956379a407c80f1c9542ae72a84b51ca542862748fd4a13b1c9436f8722a0d7194c23b480f901e41ac84dcdc91caa393c83fc05f20af199482b506b80d642947b48dc91df339547238ef91cb9419e0b68ff2a0c3171c2e7851c901f3944407806b041602b41a582ab20bb3da477b4f6d89be0092433c6630db61a0443386ee9def395424f8e4e901f01ac7288ef705563da44074ef780d60a9440790a51dee12d472a4ef381aa009239fc73f0891203e7b68eed093e3bca3dacffd0ce20bec40787b50515416602f8665093e415e835847ea0871cf4224502f8c7a1a023bbc77700153be602e8f269def37ac7798ed11df2017477b808c9fe7077c0f18fc388563d462fb8f469def199c02e87b3101a3bdc776849f08fd3bde7a5884b0f5e217433384910cea3d4477b4f6d896a12747774f698cfa12427a8c3030c29148e26085229e6701c482c4f278cce415a446c4a720b9220e12e902e90fb1ce47e1487b88023cca43cc6671fe521ce33390d090e3088c86648638cd241fa42fc05721392126201904290831ca4793483f894642aa41ac053216520ce02b90a090630554833482f88aa4182416c065213501fe12a807e905717847b64241843a0902123c21d048d20762f28f6884d30954134426d84aa09b2117c21b045d08a610d82288457086c115445f889a117a232c44d08c91fe61dc8f50848b08741224243843a090a147c257051d0a1e12b82868903113c240428b84ae0a2a144c2570511118e257846281671fe4059479d8ff21e723c8c7f90f211dd63fc87748fa321043e84819908220fa3f5c84110311d463f587508ec71fac3b1474d906a1d32406c83510191dfe41a877e8edb20d43b6481790c6205a408c86310211dc643187708fa721e43e947cf91061f3a3b2c8830ec9205644188148fc722343f14067911a019a3eac88d0fa91d2e42f874a9027217c43947e790e220721aac87d06a9135643d84d48eb721ec3ad474190f61d02310c8490c4116ee41985ba8fcb20bc2dd47e3905616ea3e8c8310b751f3e41685ba89ab204c26a43cf8fce0f3a3e6c7e5079d1d963f183ce86ab1f3c1aa475b8f9a0d523a5c7d106a902ce3b280b280cf1d6c033400b8e96002a3a4c74900151d063a0800a8e9b1d3400547518ea2002a849c221212521de02f8876a107019484143b788ae0eda1d5c4a507550a7e12f829ea073097481c50078e4e401a135c64904d53ff60328ffc9f1b10947c64177844a05da373c7270dcd0b1e13082c6846b088411a4237844208da11ec221047909fe12e827e8d2b1ca434a449188ae12421b1c26306c5092e111824a84a3088c128424984460922873c4050e6111de22a8476a14b19e48524f8b80f63e2a7d2c4551f4943963338846a0d7203441a88530d0d11f6332844f20d611f2871c1bf0049211e257884685e7199c02e885501190a363338257219e0a32176c2ed07aa0bca2a3c5c10a41148e02184570cae11dc2a985470a45438636286d4a1bf05e410946158d6e185434050dd8e1e162286dc6c50dad118e01c8462a1b304840af50d78cc6433c82f50718986115c2be83b69f5b16f42e0851c8f5719943d58fad20793d6e3299070900b10a47ad478f8f1e0f3c42087e68f6b1fac3da47ab84ae113c3d58805051a12041c8856703c51dae438876b0219435626b85068f031b6c2ba839d0f013fce12b82fd1fe5434e3329020908f00e47e68f7708c51e060de8705108e1e02868c08d219f3fc434250cd84be0a7c12450cb89ae146a864c63f0d01118e226864108c5431e12f82aea18b1e2421a50b5889e42d281ac5552069430e2268462a183095c146508d84ae199c846507f84ae21dc181907ea003199480050bf826a021a809c07704be0eb480950bd8cca11fa85dc6150d0542e601581f9011142de0938024a16b15c4240506584ae4192859c667210142c605c85d8a15f1904856c6610d0542ae31f903ca0531d8c8148682a15340a43b150a78a2a1762852c45700f2160c248504f80c2413a851c5e10abd42860fb83772139148e26b85d88a3f147c2e48522a13f192c377509d87321f6c046485d90e221723e3c7c7064921863da87eb10c121b63da86ef0fd621b23f0c88d0fc20f3a840c2572101426e1cb9082841b083484cc03f015941ee032907b2105159638783b48ac315842df85648cdb0194336509780ca023483dd07b0f694256387858aa127178c11b47c78f8e1eaa3bcc87b0ef142361cb828ca0e31154024908c8cdb19b4838808ca0fb41f4044509189ae1482046c25701190936126901aa11f18bc0125071a0e22032846c4fd08ed13e627d84f90bb121de334847e8757016433643a7874e0eac1f748478fd621da400c87d108e18823a7c74f1001400e12b8057011b19bc801408b81160004046508b889a00bc23150898ce23fba843c7730f293fd616283ee8ffb3fd43fe5085805e1632841c2570ce20a32840c2fb051541fe40690710515)) (q (ReplayFast.packedGroup 6 0xeca3eec7dd07813b6624f86829daf082c7ec4ed589c211fc83984609da73de42304ed180d2054c10580ac9d9f00cc1668fda9d9b00e41b9826c9d9701841cb90c09cb3019433386410932408a72bcfa70d0d38be01d84991c5e09b2727cde9109938de2de85889c6b070c0bb4e31884a3cf2717cf87109a40f2716c539203138ae2f090d49c4f00ec32790c306e6200c3a9826c8d13128c3444e1b90d601fa0d6c1ad0e81384e3338e119f9e383e321886a9bfb17cc8484dfb8c8637be7e78deb9f0e21343404de99f0e09b26f3c5f70da537961cb909a9bc7065c6e3c40f1b7f179421e4dbd8076190c341884d1f063e1c2308fdb09c20b2482d4dbb8c861a126dcc66721d936de01d90c285c7199c171450b80ae42e2282c5050b82142a6dac6ad0da936c618786778cee3e726d7d0f91c6536b621583b29017202c7f14dab80c642d2119c2331b9102de34980b69b23108c22147cd8f7a1f326c6c6050f9e20e2438c2c50c711ade2e385cf0a4119fe426867e851f17342eb851c84673954119805f051e124c82b45338cc21ada119c2330a66393a05bc0b7058d14ce14784c31ca508ce72a8e4f1ca23634119828f098219f46c8813f00da124c0548533027e17fc7268e4b1cbe1a1c426884f1f061f9c231852f1bfa139c8338e5710e2386c0fa893f0d920a4472c82ff12853646055828e9b1b363411946b790361f9c42d884f0d6d209e71984e9104d36361528e489297109c22348918df2156a447c4e71fa9209e888852e9017209c40548638ee63cba407c3d504751d36030908c8a271f8c3c3423384660aaa171cff1216508ce72a82e3051e124c1198de31bca0184333908d072e1ecc406828d092618fc3208def1bce15342608deb216a37a2119c2e3051e394472388630e9a3b743208c6918ce199c02d80ab0152028c2498685051a435c426884b07223b9c7c18f4b1fbe38cc1458ffd1b5a0c0c76f8ee50986203c33c850d0a2608ca3a6c05b09261d32431c4930982218c3448ede90c7016c3a6c74d21190b8e1718dc88aaf212c172cfdf1ff90b8e14784931ca20b947188e2705c638b47fe8fdf1096124c34342e39c62389c333805d17fe300405580a90146124c26184c11c5e38dc71586792136211c7e683911bf621347c18dc71c6614342898d910467218c17185d904661b9438942e38dc61c4a119c2330352155c2f0838705c603ea431c01d02e2176411985e101ed13167fe8fdf109643b2172c2e5098a0a3c04c80ab0152028c24988631dde3b4c83d839103c6078400e85f720920cfc07c48638926218c83f8ece90c7124c72786899ffa3f7c34442e5898a0a3c04c80ab0152028c24984c309820b92407cee30cce3842172ce511caa0b9472348099f061dae426868685cb095c02e86670ed63bac226864121360e440f1801d02ca05b470a803905ca11843fd87ff1e961d043f3852f020a0a2a172c4e109ce03e41728ef48ed7199c02e8e4d2136211c1c881e302da37f23a6cf4b0d11131614780990156124c728880f10c62244262876b0e9a3b3c8378ecc8e9b095c82a874d089a3ba23b5cdb11b5636bc7fe86411fbe212c81e474d815e017471a90551dd200d482e44c5892602ac431809901521314447874d03f61dac6d88dab1b1a05b4828907a8ed704e4057894b1d9e383c02f866508fe40ac404823f0ed5252e82a8e4e91233b7c76590551b59223e7768ed120aa36d2431ceef1da641546db474d8e9a36c46d5805f0cda19947fe886320f636fc7ef8dbb072219cc42581e3107e41b40118dbd1b721a44417474d827222444a6888f1296017482a874d02da078c1c8828d0c7e1564778494b9d9e017c2b7866508fe252c76b8fdf1db2212c38a883f1da91d36057805d20aa384c01890a10722078c0b2874d2157214c34350a1806238d402e80af027243043d6874502ca077c11f90f6a0ab017405781391ffa41ec404839120aa078411f810c901f0a3c04c80ab0152394426184c1101d426e320828ca0bb38cc3fd8f4b0e8243040b290518722078a77cc4d71f91252e2ff85338a6643bc343480f901e419c6fe8e4b03f6394a407d0fb1fe605b40ba8e4d0aba178487e894a851f0a3c407806d1ed2426a77bc19302ed3b8631f86849c6700d4850480f901e37226f8c84b1e964302407cdf1051e203c77c4df1851e0edc7704ded885609426e3ce311c4e38cc02e830305161ebc7a5885d10961ade85d86b6851f39441478dc71bc601b47b490e89b8f203c1478dc71ca242ac8748ded219a0edc333854d1be237bc1ce863f10aa4142147c28f00da41747284e358cce19c4777428f9ca23bdc728880f051e42aa714c85505150a3e88b806f076e43ac248865f051e15342a78e4b223607b46fe428f9c5244547188e271c6644042a6805d06060a3c71a8f4b0c7e4342855d0ab1ca13be67278e1b1c963be47235121881610f288fc42b04913be61cb907a9dc33be47254e119dba384477188471dc144761ac8176a237392c72a8e471bfa41dc72d51198bca08da88bce4d0956395288ace31095638aa889c55d0b9e140a837c66500be00d483790a0a2231f9c3ff4e379c6238a47158e371c4e190402e8872a21f1e742dd510d88ee195c2af468990961a1e34486130d0d442e32990d4a213136c05f510798da31bc2ec51058ab2) (ReplayFast.packedGroup 6 0x33dc5b68b5d16ee2dec02e87b509322e1a67bc2d11a4a237a3a1c3df07ae0fa417788970c6e0c4445a85d7044a17141138cf705a21d0c46f802508aa1424692c8eb09da344664582fb176133de5b68b5d16d20bec16788de8e8722d416883d707d20bbc45a8637112e18a42eb85cd0b8a141c28e88eb1a7a23a231bc8b507ae0fa417788970bae17142838517044a089c31b82d111d623a427584551f56324c68380251ca219c4032862904d611dc3cf84930e8518de1128227044633dc5b482cf11d623a422a80250c6e18a4317863508ee1b148f580a9026133de28b8b7b16fe0894113822304ba3eac0128b7711d2125449086c5026202a42654c9f9ff2021a5a9c41b087123ae112822711d623b401248e991d213ac2738b7691d32dfc2768cec916b0f5c1f482ef112e08941138c9f11d2009412e86291a4a33dc69e8d110ce22e2c12e8c77059a088445a80330c5237ac4758477019a124c4498fef01522d4a6f5c5d70b8a141a69ec5d70b8a34f428384769a7b13041564d2587ae0fa4177825d18ee2e2c16685d70b8a11742848d2511d523a61eb83e905de225c4744d2589d23492474cd3d193e115c68880650ce2115467b84990c8223a4406847e91d319c44298ed91a49225e2eb82250b8a089c12f802508aa115c2848deb171633dc6888035112e31dc1518b531a7a050425988b78cca3fba44bc45519ee00d411082cd11da22dc0668d3d112e115c688845519ee126403f88e90f4e02a43b08b531c3701640434deb8b8a175c22a850908ae47d4167864911da37ac5bb8b7b00762e1c33284991c3537ae22a803309da33cc167845708aa33a432486651bd601fa8fac45708aa47d416888ed09da13ac67651f596ee2dec5b4864705462c945c3802f09661994879868291bf089411388df11ba00928f9c2cf16d147c60d88242a3df034411751ed833e08528f5c2ad04ba009413c8638a3d31a8c3548638a3cf194c328855aa3cb1ce43db8732a3c717d438781db0b11478620b839f0872477e3ec87f0a3bb178c05e80b50bb20f6411d51db88d613428ecc1d303b200928ebc383063147561618316a3a710ac2fa81db0da547462f48b14a39f10ac0e38248a39b17d40e4824aa39717d40e486d2a39310ac0eb8248a38f46d47c08604a38b46d48e1cf810c0d4706304814d0eeb1dd442144898912131a8dfc0ef047946f62e785c90b1146ee12391b99f2a18128d8c335236146de2d09196a36b1004065822ea36717ac53051b185220c528d7c297076946b634f89c0a357188c31586b10da946a62a78502a34f123c01251a5814a0d2c15951a387ea0c748cd51a1814a0d2c0b143198cb209fa18ac31907ba0c528cfc199212545fe207917ea33b04843628339062d18063008fc4a3370ad416c519985220ed28cbc1990ab946560748236a327099416b5191856a0c7c424518f831246362a08176a3171cf488b51898692410a7bac4251ee9461e2038444a30b42947b483b0a307137c05f518181820b528bfc197046944ee0bc913a82df1b940b747d7878a0e7a3e2c7650fae0e7a3cdc79b0f8945f639e8d6ea2f70a44189517985020aaa7bfc0e91efd45de2128337088d45d634f8734a2cf177c8b3517389ae14028afc4df22bd45c614d902ca2df1aac3528638a2db16c4822516b884611028b4c5db22cf169c7e8516584de0d641c250df8356437a8b0c0e322c1458e1378384a2c3035c012515f822a02fa154c33d04de0aa28aec0a50431456e1ab8388a2b3172428351579eaa1cc28aac297075d454e7aa8732a2a3157c2e78506a29f067c2af488587fe2214398514d8fb21e5a8a5c65708ed45263628312a28f14f40bb5145880a1a5c3995143832e0e228a0c26f070d4496204832b224944fe29c8586a27b123431c513b8dd20e2289cc343208544de0cf8388a26b05e41c4513380e60092898c0950565180644488190c0144be35680eb05dd44b60c1822c910b22141bd512b87c60baa894c5390ab5449e0d2843ca24b1094223512386a21f8288dc36f05b5444688884f0a22f0d1c2245115823a0c5a7e5cfcb03fd444640b878ca203221c40b84f2a1fb039c11d4fcb8ee61e0a71cc291062135be21184449ab7033c083831f048e3f2c3b887989ab338e46ad806500c635626adce391ade01846ad4e3980aa015c02c8e389fdb015c252867101123fb424050fb8c9e3b3a87cc207205543de35c83750fb93b36029813b01091e860fb8ecd0f42022a877c03b0d723df42c64f4980e23d22874c671051505be0b783629b6301cc6d84ff7805a05047fb9064a1af0224002808aa19b199c6dd50bf805e223285dc76110a642d63338684a15b1f843dc82d8a15700ac25890c2a14f12e434350a18c9e36da846c04702b941fe0b080fa8dc31b841b150738fbe0f02837c02b03ee2232833c02920b941963218ecea0bb408c043505788463cf282ac665094e00b4777c6431ddd0b1e16383eea0a300bc04450238ec242aa7f8c643215921ae321866110d63b3a7f1c02900a642fa77ac57f097e3da2778c0290cc2050c777d029010d3bb618190f09107220c07a4eeb83d60222774c66120453b8e28790a68d7719ac83246b986ea3b8a30cc6b90c321aea773c64f08c13b9644587349dc7193413646698cd200a40a18fee9dbf136434a4edd86ae))) (q (q (ReplayFast.packedGroup 6 0xba40d685d7044a08842e282270a06209c592802490d3131461f81ad185608941138b7b16da2d7422b8895004a010c5bb886905c62e1a44acc3f07be0fa41888c2b16da2d7409f82fb02be2262434cb7709562e1a262c5d70b9a11e428e84c508f20f5c1f4889b05d230fc0d68c2b0bae17144348c31112a140c473849f092a33ca473c1450442239c592c0a3013626764ce895701a225da473c225044e239c0124895844a089c0218025112a239e4738227044602a4362813091cf239c475c2cd184522561eb83e5093e127463a8d2f0a9a153c1668d4317e20e341bc88e090d32db45b48b87093e155c86646718c6a1ac2262cc3f08aa21a45bb8b6d092a19c42628b8690d321a41f485d70b8a11542818c3f035a0f7c8a48894916b0b34635489588aa089c1118131186e13a424a889490d3175c23c8868913730fc11382251f56175c2e2850304ba06b40208025104e30ac5b28227044a097402080251f5630dc0a284e9092a226c44ac0a91241209e22b8c3a8f6b097402080248ecf0fa41ef8227044604c428b83128c6f04840ae41ad835a311a069cfd301a5095602591d6835b18dc45a8691104e30ac1f4822507ae089c46086531f560ba40d68b25166e2d2c166803320ca127c3d18b470ece145c59487b509c21ac20d6c3d707d2089c112882711823eac17488b5092630ac11184bb0972129c59f8d1d16fe36cc7288d0704aa0b34832851721d61e7c3d3815d177215fc3b0889512be02bc0298c11035a3b3245ac827044a089c45a8fab118323ac25988c091d72d2c2558b42916b209c6158227044622d45928b57166e2d2c1669065028a1e8c3e588eb064a2ca417a8163026122d61128227097612cc25c84a7167e33b468e8b7f1b6634a47288d0708aa0b3483287a30f4e1f2c3b0832505fa324c12f8ef5004a304402688e917d5209e6158b33165a18dc5af8827116a0aca570cce920aa31aa45ac029167e175c11285c5044e3eac28184cb116a22dc67448b580522b84683866511692b8612e8029044a08841138e3309d236bc4018921144619943b1802504ea435c0258ae103062f9a413cb330c6e30ac5968b5f044a17142e9822708ae209c5b18c7104ba3eac012804b0ab92d8e7fb886b00a634d428b8bbc904f18dc6158b2d16662d7c5c78c230c6e30ac5998b2d16be2d8c59f8b8f08ae0894113825d1f560094025882719f62f8c5c98fb88c6318c43584b93805221344298f830ec2435c47481e91a7a2e4a413c4570052209c42688531f061d845cb8e3321ae23a40f48d3d1821209e85788271a512d8e59f902316c52e5e112822704ba3eac012804b17d638cc5f14b93844a089c5ff8c111f5638cc6054b638052435c7f1808703d2015469e8b62971f00a48328ff710d61e9c02980550ec2435c0f48d3d18362d8e28b8b9a96bf2cfc5c190c316be2da4016902323d6021c0f4805516c52d7e8618457044a089c12e86551f5600945bb802700962d7c5c791eb11d207a45b1cd3d16c52e3e3af87611f06214c2c690af21da2e4c5c786630cce1a445cb8b6d0dbe3fea861c225044e2dec861866500b23eac5bb802f112d430e5b48b7b20ab016482a4c67810e016461d4c318bae173428d4b2d985608941138b2d18ce2c945a18fab18622cda633cc6716ee1a1c01488530ec2435c0fe8cd098cf30ac1128221044e3eac6338b690c8600b4343884d10a63e1c3b0826d23d60d940f481f303f22d8c5af8e57809a411a633cc31044e08947d590230052435c0fe8c669863395c8324b2d965a30aa59dc05909012cb66188641165a1a1442688531f061d848f98b25006a430a596c76b0cce199411282271f063e1c231868710a61d848f98b25168e2cec59690fb04be2cdc0258457004947ce01781fd23d7022c86b814716fd386e3488ffa9bd7097412f82aa899b115422b84cc9a7b0894111857f03bd349632086431966013c6314cf78cc61a12663c4ab1b5d330e02c8c7783fa02225e3c62b0d6118de31b8c2a9717051427489788c6f18dc62548e980aa07ac04247b5815e04dc069463787ae0fa4177863711d22ccc3da8043186e17142eb80430a120b442768b71813625e40a28c3e8f6b009c592804300822ddc3da8b69170e01fc3d38fa1111e2dfa474cb6502820b4403e86d50c6e009c1eb83e905de175c2e2850717162f1c27588e91a42341c0278e5104aa41943cf87a70ec2145c0ae8bb900a62dc47664bc78bae1714283814105a201f41eb83e905de2f1a5c5c5d70b8a141c0a082d100fa18dc1eb83e905de2e2c5e3c16312f12e2e02c814109d623a4690804f20aa39425b8c027044225e44a9889509d623a4064804d0e8205ec5f547fd88c21ff404347c99f0e1f2259fc14702822dfa476c5eb237523ae17f81370649230625c8cec916b016444bc087215243b231bc6370da91ed63da91f317151ed616682d118ed1d0e3a182ff05f6328a3a1c5d70b9a17142e98ba705fa2f1a31bc3d707d20bbc2eb85c50c6e331c5b887430a0e318c16988eb09d632ea3a1cb71198e0f5c1f482ef0bae089411085c5044e09747d580250a1232cc22b84ed0c8e00d465b88ed1182032c44d8743124211840548803167e1d8c70d47438932330a31bc3d707d20bbc2eb822507be17141138897116a18dc188874304ba3eac012850908ae) (ReplayFast.packedGroup 6 0x3d2c42990f1166d1d4e5d38d290dbf015c43c447f80fa1d9c69481330cc2324c02b8896855b07e418783d7055a1b7c099845712de011c625822108fe21347c18f87100e03ec164807f1ca11b7e28b8cbb02762ee2156c30f08ae25bc1eb80470c8243cc0fc807d18960884156875f1f063e1c403847f0a2e394403f82c920fd0ab632090f3010e0ab428b847fa15e34a2156c053177107e618783d708fe0ab40248045008e07e436f85170ea6190487986868ea731ac5f1864319f61984341884d1f0e3f3c66846df80921d4c023804508ae312c3d08c6b17c62ec43218053010e1d7c3b08f8710a609b434183790cc6198467f8d030dbe33ea3d0c0490ea6011c22b807d189608844018fd509c2058407d82c911361d7c3b08f8710a601fc85790ed0cc616343d0489b810e014c5cf48038446200c7c18763109a021c04590ed00a601540f4866317362f341d690528f4331ec6418c7f0dbf1a4436f86511ff51d4e62582210266051c09e8cb31756145c665866121da21347c18f8716ba2d5c07d41f9855a003418781f90266051c09e8767175507e61eb82ad008a003423f830f0ea6021c045805700aa07a45ed8c031a7a07e464b475387ae0ab40238049002611fc187876110a61d4c3d0805711351e863b088530ebe3e0c22b8c4b19162cdc34886750b1a43b465386630ca232ac36f86388ea731ac6dc8c60855b11fc187845707ae312c112822712de1d4c27084fd0f420ab445b80870ebe1d747c18f4b16ba3f546358c8b04ba20d40128075165922de112822700a2015c012825d18c10ab6187845712de01f413282ac8f43312c11082270266051c07a8b571efa2d723a9c30f08ae25bc1eb807d1896088411380fd05ce0ab223fc30f08ae01f4013896f05610c3e1eb807d189630c423f830f004e00bc016802b0ea613f461b47538442089c07e82e718d62f5c7ad854f099d0c3e6258221044e0c3c3d088b7026603dc07a880705920b9c40187531ca122de3d088b71a0d201e2708b4716851e8618781470f421d7c63347a1828e312c2eb82210b9a17142e982271f063e1c3d08c371faa138407e82c905ce01fc45b91068f43051c03e8c4b0bae08842e685c50ba6089c27e8f5b01fa133c2a682c905ce01fc8838c7f00b2199431f808721523b62187cc4b001a012402388070f421384072830f1f062d1c6748b4318d6051c82a4807808e003416480e3061e3e1c03f8c22861f0c3c40390bd18750c3e113822300b2015c0298c8f176a0c3c09847a1808e0114024822101f604cc5708641116e2f9c63687a119a911fe6258221044e32dc02c847f167e021c3af87611f063e1c4298b5716ba03f4692903c96bb138427e8cbb1faa32ca5abcc4b05920b9c03f8c62967f08841138b3e88ff01646258221044e04cc23f8027005e03dc27e8cb288ff04cc6258221044e11fc07b80f509c213f465d82c905ce32cc7ea8c6310061d4e3a9807e88ff04cc3328221008e318c23f8049196634943328ed488ff03ec164807f1fc211fa5a5c0fd05ce39425a1c4fd19d92cb6110822717622cb45d14b3f804e00bc0168cb318c62cb627e82e701f90f5e1eb802916c90f5e1eb810f00a22cb45a1807316ae2d2c59f908919352d5e6868b7b1a0e00a425c905c9697199425383d71fdd2d1e320846096872cb41474b3f8942348259bcc9b194642bc6454b2d80fa043c03d82b08e9f1d3c84f4b29839e084a592c15302ae043a4fdc069051d25be112822704be01ec01249138bae08842e2822701f603d4024850091d707c404548df8b52133a45cc057010d22d63358cc68f6b089411387b4913712e43338eee912f230444b8cec912b101439948699e8610e23e4c7bd0fe51f1e39c8c5c8eef41943e483248cd3128433444c585fa1f1c35d43e58c7e40920c3c777030d0f7e0f985711fd90f5e0878c2b16ca04dc0a08b9f00d22cca0d6c4331225043e1ef8d21035a043c12f88e707be33b43208b7f0bae17142818c2b07d208941eb822705460ba42628e511d9e3e1c42683e5004a115c68388278932199487643e59ca233641eb822107ca00fc04d8beb070a2dc41b989fb019a25c21efc5d70b8a06b4087825f11ce140c61583e9044a0f5c11083e5044e2d940a282a305d2209c22b8025007e026c051809f070a267443484ab07be2f8c4a98941030625c2434ccf318ea0b345c54827904e33cc63a8d0d09d200d4166864f1fb612547be8460904f175c2e685c50ba6209c4348e331b5e200c332875320ca441a434cce918d619947079064904f127c2558ce88edb115c28d44c596fe0b3472843df916a2dda087c1ad18560fa41eb83df044e088c44d82e9021e209c2628313026204cc3b688eb16c91db64b788de898b043c262876c904f043c2628c2b0eda309c17e8c4e8edb145c61d410f87ae0fa444d82e9187e06b46158869021e1db4166882720ca1e9c7d088951c66344244ac8f111cd209e5e082fb19351db663082fb1745043e61f8c2b10d205141ef83e906220f5c44d82e90442209c46e88b9059a031c6308ba300ba043c3b687b318c242cc63a4827987e30ac434814507be0fa418884c507ae226c17481ad044a089c4738895104e00944b782cd18d612ac63a496f813625ba473c225044e11540218024912b30fc6158869028a0fa426283d71136)) (q (ReplayFast.packedGroup 6 0x3f4e0d582129f43106420b8ad3100a2c0a618c40f18613df60dc8f698bda091277ac5cf0a0134d60cf856081472c5c1fc8d3501461a5c7678733110e222c3de87f71de23ebc21d8ad30792105c19a8b0306ae0a4464182ab23262aaa778c697127a24e418d8321064607e45698aab0d4a1aac69e4ecf927a24e43798ecf06360c841918ad3155609bc8b78db3852a0aaa051cb1707f224f449c8ee71a0e2d2c55580a30b6636cc0558b03082e10ec3f78773110246d47e28a311642103c64b819723b60d6411e8215099e037403c802481472c5c6838b4b15563b9c4f780a316063ca43f78773110246d47e28a31164216a40d28ed49ddf09dc15940a3962e341c5a58aab1dce3bbc51880cb1e6e2b4c19a82910562365c05180f520660b0c5b84eef86ae2c5c6838b4b1dce24f449c840f070e099413b8eef0fde3ebc7768ad29ddf2aac58b83f9127a24e43dd8eed15a60ad416a80c104753bb619a842905221b541d8870919a92d2e19f8b4a9b67341c2d987211dce0fe449e893906ae1c2464b8a311b662aac06591b51e6e1e343b9879115a61ef43f7888b08763f141e48b2105aa09941c38ed907aa36b466a8ede9b670d5c64b8a3107f210345ed83870fde09f421d8db30836088c5374ee9866a2b4a683cee707f21bdc3798daf11161fdc7d7843b15a6105420b8d0716061c541ab829107613b9e18d832106462b4c555826f057a3cea76cc4690cb93b5623385609b67103449e893906ae36b46d987290fde20147d78ad29d9f0fe449e89390dee1bcc6d7888911163cd43fb8faf08762b4c20a841b082e29bc581822306ae38bc3948693100a0fbc555840f1c7346d45184e2f8c7236b414e83b09c1f16cc3924db3992e2f6c5184daf8dd21cc269ac5a91a69356e21a87ed0faa356a6d6c7090e1a18e26adc1b307460d3c6414d43927a24e419781f91a7b0cbc64183db174d34d639b8cf29a5f033c16c4d258e6e3494694c5a90e49349637b86f3127a24e4690c6d11a3b1af436086389a230d5c6d64d0d867e1b62683c93d127233543684d038dd21cd267dc33f19f533fe207843c99f702ac67bc26f056533ce37c872499db17cc2904ce9881a0cbc13e82bd05d53366241858a99ab1afc361863899a310846ad4ccb89723bc2441c04f110520d624c88348ecf127c3b34cc38442477265dc3f923c931de02b8c76996f12946614cb3893e3ba2327c64f1c5d32ae3328ed885c712ac1714ca7895e426a5f1c6f917c52ec62f18bb09757135c5d54ba3865e2e8a1a0c4270681328e31f8cf6993f14e48db4c9b8bda47c2474c02b11d1325e207914299270ff48964c8f8052435a645c345225d320e20691408a1712ec2854c7f80ae3bb23adc05d2101087e12d875a8167087c059474b84b61d2a1aac25b06a90aee12c82ba89ab114426a4c7b83da41da63ac40123dd2db62d68b6c98e300ec7734c6d80ca43a2635c4b12109319e01c858c98c701ac87c4c61880645d261dc41121f930c62f19126985701e477a4831808a20c240ec2211039306e2058238976b17dc5da489b8caa226a4b7c45712dd304603d8f689817013c81c4c03884e472a5ffd0c523dd2fc621c878923dd2fae21e823b016a3e4a5f3c1a304792f8e1ab901c97b710143b98881045a44ec8734bd7880a08b25e6c29120592f0628085050b9e03042b1817904512ef6384870d23d12ee61fa832308692ed6216812f04a12ec60d286f90abd2eae8858502974f2e8c31c872706b63d625abc35916ad2e8e14a86c31ee52e6e074919e91830d144604b97835e3cb25c2c5e90c092e0e5c28b830bb12e4e0ed911e971f103c11c4187815e00c40c34b8b8bda06c41224b87823e056a223c5950c110d061a0844696ff04041234b7b8bee2dde08f8f4696e310a471c4b6d8b7a171c5b4c6f9229d2d8e0e3842b075d2d7e1f183d316bb09bc1754b5786260c5c05a9132968710345a14b4b881a09bc5a1d12b22812cfe039901493f727ec2904b378bca08ea596c405045d2c962028ae1819a08ba4fdd01b00ea146a460c0e7082209bc7b182b307c6024404d8385031e401245bc417063a0ad421a83cf07260c1244dc04705ce09fa44bc6511c3520d6320903d005e43ca403c29f0da5200e7c190a08f6b178426b8e2c8ef301ac0b6820703c50ab6112822705591d9e0328ee88ea7190c81e474388ce1342145d0cf05151b7e1cb828c88ff01c40f341f988fe07e403784570dbe25bc3da82aa8b9b011c15941f983f22ccc4fd87430bae1734362851a8e87088c2eb85cd044e147459281308dbf003401e810e88ff07e459943d78076193c7ed401b80363ffa187c79f0ef206f20fcc07d18960f5c0fc84931eb623040fc83d71896124c7ad8cf3095a3482156c25d008e00920fccc4707ae312c110822703f20ab4013802f005a2d0c5a542ad83f20c3c1eb82ad08fe201c22b86de88ff0f5c18781f9055a115c23f86df92de0124676447f861e07e41568753044a089c23f8fab1ca234a465d8c930c861b7a23fcc8b08fe015c6598bb10276021c65987430ecd1d4e028807b10050ab60fc830f055a1d4c028880380ea32ec4018c928ea70ab40fc830f0ea6201e64980571976145c401cbb90276327c41a4753855a190422e81f9061e32ec23f87430ea6014c3b387a18276021a3b3c75d0ec2) (q (ReplayFast.packedGroup 6 0x105c1de8438a47b48ec1908ad2a2a317848a8523b881a0c141b2813313de028c91a826f067e39dc6af91ff077a01b458180ad06ae00fc1c252398f4a1bba91bc35902da0e1291ac13313de028c0418b1ca4670fe43984f998d8a3e62918c3db06b248be8188f46a45b0d5c40284290e5238ba915c5a50392084a914c429062d489e2f98c10a44b1acc36852238df2067c1c55221867e0bb290fc1bf2061487637b8277071548462d68218a3af0b148a445d78bae161a71cd1d715c136be13a83849a7b09d41c54b5787ee2b8249ec5e120ed21260348071042118663798c96860b18640cb840f060a21241ab838504ba1b1449e85e3047a011c5e691b1038242da424c305109228f639b8a0090930c1469e8619049e44bc0cb840f07f224e449e8aab0646212421d8b210fde1794440823d01de1b1419a8daf07b60f8c5ab46198c321cdc1828a01866a436a430c5f70d8a484230ccd3d060a0d9409980a31c720d5c2148291179a2d8c0e581cf230a1b141ab8bcd03560a442148391066a0bd48d8831302020f5430c8323140228f45ed841b0f2a090230cce791d023984032861910c20a1a71ccd3d07f22c0c71c8aab082e486e3b98323242948660cf83592405485e132838aa42b1fbc21d5211825e4242906c263228534f6182832f057a103413782eb0d2e1a9435581f9127224f437c8d3ca2b30a747b94b5f9ee22cb23abc5bd22b11cbe4448f3515c10c161fc872f06ae2d7c53b920d0e6e2b4c5558419056a0c143c387b91c7234bc20781970eae2c82182cad31e821f049088a6f08562d8c0e38281060a484e0808248a41b0d5c9064daf9b5e325a906ca7707f22b4c5558faf10920ad43f78b210ee61eec71c840f032e1d5a5afc72f06ae10345af9201832e458a5afcad3081a1cbc1ab83f924021cdc49c893d146209f49068a6f24221e543b98881045a05e45af52119b662c8c907c70f0b4a1c8a906c2230856071c1d98dad24131ca416083ee84fb103413e86f7070d480620c832107f210ec3f7888106ae4604398472fa1f61cbc53b8ad3160630c445bcaab056a0fe471c8a310f0e1dcc79a821b23de1f043f783cf116e1a7c21a8101020e2c841c98a6f09ae0c1c2fb86b30a4138e671c8aaa8e5f480439749139226053a900c737240216b43914b5f881a0cfc137838b070a340c34b8b5e8e5f2b4c1fc83211f5e1fbc4409209032e1cba904c3211f5e1fbc3b983f9241a4822871c1c521c548360bc822d1461482e34b8b4aa4130c847d787ef11020fe4397c40d067e09bc39748b787f21e1c3b98f350f821fbc45b513b81e644ea903d1d70459481613e86f7071546063748c828eaf0e142f28265230208f20a6c14d0eae1efa901c1bf228d40c60959030968709bc34b86e916851cbe1c2838b16be1ba434b872ea4030cfc13791ff226240528ffc33f23fb09bc15551fb8b4214e443751f981823ed28fbc421048d42de09690b69eb308941ac8f58a3eb10148f8822c95ff04a457f51f384f6066c1c551bf834246fa6d9c107084236ca8f8cf7121cd47be06591b52347468c8f5c7bd0f19479650a8ae115f547762348504a3b7063c0d08024a3af1e2421d51b7838e2ed2842c5e12109465e7a1843aa03b0cd480e519388ce141266ccf43048d27ae2d18cd890e309bc1c543e987c60f541f48870937727ac0dc89baa2eb0f8c1ea838695ff048c0124a5593b62bfc0d88a54a29f0d6c373474f8e9e319a8a4c4dd0d292d762068b5ca2870d640124ef58bc2119c77a855aa283100c8da8f710e6544ee2f2823ca267067c83f49138eae1fd22ebc5cf0a3517162e285d71226141a895c43d225608ea438cf6710e20fba897c41b082e295253bc321064629da896c047206543ee20c90faa257011407c5127847610f40229016a23f1e241e1510b8646212287ec0ff20363d8a87dc417157543e60a18d96a1e702d47b150f186b60fba874c45508ae131a3b6c46d0df6197222cc4590ed9216e13e82ec8d6b21a47e3468b8d16212c42d86b4a1af3d0c21a50c3803a078a371c6e30c71422608081ab049142162338500a10309ec176507f88ce16ac2b050778182435282ec1ab03fd414e0d2823ca0731be4776502586423eba5f5c5e317d5407614880ab05613ffe681871e9a5f1a7c6974fef85823b7a7d0c1791de31ba4776c5a91da93ba620b87b69db31fdc21c4ecf8b56465a6d9c5ed048d350e20d82469a4b1dcc5704d07882203cc17740a395de028c69285c50b862c5c1fc8d070d2e1ccc443888b0f7a1fdc7678ef11f5e10ec56983c9082e3e8419a8b0315560a4416b82650555341e0518d25162e0fe449e89391dce341c6a18aab10922c842f28a31236a032c79b878d0ee62b4c3de87ef08760f2416a8265082e3b6458183571dd921261fc8fc51092222c1e487f70875350e58b8d07169534960518b170e6e34946a18d289ab710ac1f74d438b8617146a18aab0d2e0fe437b8d03110e22243de8f35236a28c42f28b210d62033c34891a31dd21b5a6a1c69707f224f449c86a50d563e846d987250e3e16cc2d186fd1b5a27bc5918b031a860ef456983211ab536ce34b83f9127a24e43798d0322de222c3fb8db3086a3fbc67d89ee9fdf0ef4581833f04de0a641554db386360c84569826f1b653fb63de91a29fc30cfc1378b5f0709) (ReplayFast.packedGroup 6 0x4ad636291b0a27b44f43c552b387722c0a951c40525454ac60609234a55f0d745e652ad8abe14f429d8362879b1e1c3c687e10f7a0d9a18cc04106310d9e1e6836705a945e61329178a557086c3c791b4874b0e9418852a986be4a9e37890069f97060c7e552a59f1e173c7e452a38ee62204116837721cd4a863fc91df08694a7e37a8724a53b1fbc94dc41708713dbe202877311023dba7bec41f1ef93dbe5968f6f0e654a663b9822ca29b06e42f683a3229a091294bc6f50c713b962028ee51659116e6d6871908b611542ad5295808e01141c2526b9d5635a409e8dd6a4a304f46af513587ea0b5a7ecc72f24a203e279ec38900960e1a397c015001a03e21a7c5b309a10c1637c913481470c1479e872f069e0a4419a8357179a0d9409982ab0562028c13a8fd88e5f1cbc1828f3d069e0cd45818aab13de2c5c191926a9e7b0d3c212c4071ee90c161828425069e0cc479e4425869e109418252938d8a4242948c2c301ba4422947c4831dcf17cc7734a6b836606bc535528d8b3a14e47c7c4671f1d4a2e0eb9170a5130b0c8c1528784c2097c1895231a16e48c2942c4dd1c59410682082da852b0a5418a52838b66133a940c3570dee1bcc7174ff58e523fd2917d22f206549fe29c859d0bc2119c2ad526f83ae07440125231862a475414d8024a1e31c9c878522f808a011c1c551bf8bca103c8df51ef8a8217626d7c40f034236ba8f5c5f71ebe48ba8abc3f5087545563cb913d8f0a080a856c5210a3e137489e41db8856076a7a8c0ad055d069637c85e30349356e1c28659071134f621583b09a4317dc9184ac1881e06841c58047046929de1fc91571f5d245e215915490630d5c6ad4305860a2c5a3f5ca7710622b021a7cc31069d1efe7a08c9a834b06947a245b985560acc0368f9c85b30b6485687bf0b721fac279483186420c7c54a47b9a3d60b621a7c34f146110fe0cd8d3c869f245c56984190e5e29dc1fb821b087e49bc06582b5236a47bc79b87b90fc21e34395834f0f7a3a0c6d28d2105aa0f44132838b1062377c0838f5114dd49be3978aaaa46b1a5c71541dd80e207723dcc4010f0e1ee448cc22912320b52690c401070e0e2413281791a41485e0c98388a3e30ad416a4f458b3e3d12690d26f045124660bc9216922f462458b443f887e28c245bcf55087510fe8c489170e5e2aac56988b7063e032c1b29235087d22de8c4872f15562b4c0838a6f02020c7c2fb8f47082a10ac58b88b71605245e374872f060a2b0454a840323e246d418f82b501961e343de82d90d2e1cdc48b89190dee1bcc690527d884e3d1a93dc5e10a0149e637b86f31a3949de2018c61208234ba93ac5f7212149ce20e8b02a4e317dc7a647478e8e02228f8d1f1236949be8f582d49dcb1e4477242c7819610fa05ec5d5017a1374163526d8432083c2d281e6a4d70ef473b52698f1210e2933c1c522054996034806d0621494e00d8f9ca487103413d924296bb103413d92529613109c222472f96121cbc2128b5d162d498e2e4924d81b602fa397c33f249a103458483db04de0e141ee8f63008a0bac64186e923fe2d7489c891712321cbc50f818f01b600940399262a49b103458483db04de0e141ee8f63008a0bac64186e923fe2d7489c8917123210bc14b872f143e063c926526380ee440a930d0312205497e3748386a4b314fc38386f3229d2e9e8b791490c712c26584925f16ba496448b8919174d497e1948b08974f0af4206826f05d61a5c0fc8ba6a4bb16942c552599f1a2c22922c357075d48de0609258a3fb1b4c0388f46a1fb10340d080ed046939867308dcd06063a02879d031049137162418b9f8be6146a584cb5d067e103458491fd052e11045608917123204cc6e28a5f21fa041c5cf92449b8b10345ae8441122e24641119244961309bc159840d08822bcc13791fd1582245c48c813300da2c244f090f314be43f408381af1b8a48dc0ee50f39bce4974137840d246e49542fa90f31e8d4976137923b881a00fc01e923aa1e7476480290f2961347f403690151f1610342208af3158204cc04f80ab1612497452f90fd020e374c6f08dd91b9e0e6c2518dc50416375a92ec9171232487a2ebc5f30bad10fe596843f02913f2e2028fcb0459496e1be83ee9edb17dc81882510a4207147b6472f880a1a5c35687350e5e2c3a90fc5f70da6487c7a352599e6a2cb292bc40d04f606841c2525580d6078a929c03d05d1494600881e2a49f0a74189524d81b60092925c4271e7949262498684a48b0d5c641840d04fa1bcc9224ba799d21a945d3524785660aac80ac06d202919de0368676a48b482431c8dad05320ec28aac1d722a92d762188b5c9f330cbc15e8f9899d31aac6744f99885a3e62921c0ed05d1076e38781db076549060d783a2a47b06ac3694b5d867e09bc5ae840d060a0d9409980a323fe0acc03680ad01da00fc91dcf6307c60e12829c5e320a548b62758732a3cb179486a4ee7a0c2161a5aed23b06362d747eb8ee6900b0d5c13e88050e4e48b27ebc26f05220aaa773c35706421034505826f07f20e1c1c286e902f208b43c8888b0e6a1a5c7734b5d860a48ec18d923d13de0af4099836501462d748f28433246a09bc7b18d61007a3f5a5aec2bd06362d728f2c3f90d2e1ab4399888911163cd43fb91e5247f))))) (q (q (q (ReplayFast.packedGroup 6 0x4d9636a8671100e0ac205ec5f70da604ac097822306ae474c05e91850a35414e2079052a6c714f4748534d8106081278bc4b31e2d20c6111883097e310045f85337a3b610f2999c3f7045d47068528720934b26945118956934b182442187f7266625644d2936112b9256630488430fee25648e05333a66e3aee21d841914f1256606589589d733e2c1584e3586ca3aac6b48eb709723ae413a82a120664cca582c4570cfa304492c86388a673aac6b48ebb1d6e051c25c85330a5d286e9ae8a1a958b26a429389a2943726a42938969264e26524a6c5931299281e15886d5178e3e724c1ceb11ace367c74d8ead1d5e00a427684b30cc243b47bb8b4692f3150471a4959819e281c50d841922ad255e4ab897926a625624bcc9790a4e25da4acc9a90a4e26549a6898292af25642938956944714b42958ac514462c129b0cc7526bf1e444458fc4a6bb14b42958b18a6b704c405d8694930b26144cb4e6b9d5639f46b48ebb1cd63af475b8057097218fc43c53379622266c99b935594422c44066899a9d733adc6b48eb91ca61a1c31e9354a6b33e2c157535781f636829aac02d1c9d201e28a845700e604bc818880703a23e2a9a9c97d13120c744cd534788422af294ac96d264e266a87cc9ab0b2a253a318d34721f118963128630a287103c9068389070e09748ed50c786960582847c3f916a53c7680985849cff09748634e7b833e3e124d2c9a51322265c2f484171f7d25464a8895e9abf404c40349f19f4a0e2a4a8c95118ea25aa4cec0cd13e1226607d8e7f1b2e39ec6af84b902862672449cf1d11320c744494f1d86460c8446e4ef7a52a03f24e3c5eb11da4c9c2108605157e271c3dfc7bf106d299e51d869f14cd039607280249d230d6477b4e818bc21ed47cf8ee3092211d429e908e8ce318a43384e3586b238d25e3c623178d0e0e7d283829cf3494409d813f1acd19a673d8e811abe19a473c43838aba0e0c2ad4ccb8a562c12627c0a902c1311e07e8162987f3c7479184a71b05309e72582d31d212cce6258c4f187e311c6138b3319962d9216ec25d0caa1ac420682dd04f6450a9a8cdcf1d1604e46cc534d88324c6209ad34d1a9e367c09a8d669a9f04e409e8d4ea69f3e54122534d9baa36240a18d50a4a337349288e7aa37317ac8dc8244a697033c06589f4927f078470e8e8b1ac236640a1893ea693066c0c59030a667368475b8eab1d7639ac75c8d69199718f402b8cca94834ccc5205347a68e367c0a08d66a68f05140a38d4ea1f339ec87c8d5e9447288c79b8a98a48b01c40399244a68b131c32986b0930b261418e8978a6870c7c55f5341881e088499fcf672287450c1f74e6f85fe0bec737533d827604fc6c14a41946e290418f8966a6770fe421c53398dd222de1fc88b724652ad647693270842107c55a53378a56470259bc0e9166d4cd64408fc4a6674ccc519832112bd4cce18e832312c14cc62f5841b265f181c7ca8246a65b1084476532ba32228da562c52d0a562b12994c52b16194c9e2f5841b237514962e78524a64b206430453238bd23efa861c31d1e0112f62cc80830a5a12f2489c913078515de2f4857693bf005486149bf937e271c4a3919113bd4c862f18c3aa63f047c8e6530f8842087498752978de24a5a98ec4d701d63ed298dc5210bb214ec66a531998ea1e248ab531788562dea98ac41b14dd4c4e2108b8aa62316b47c88218a5bb10143b98881165a1ccc06092dc96ef17dc2138b76a61f3d043ea87e104820c041cf530d86a24baa985c1990479295614c82b0937726ec52a5241883e490264fc5e3193d4c262f1823a80434b7c0108638a60f195413f4a6b981609fc32a850088ff3d7c23f41dd9ebe07724ddca6b13754c16076819504694a8620b92a09ebf007400b81308dc73d7c37185d88043006c01081308dcb145c26343638dca0d8a981c351229b107c8a65301825a0c5297dc5e5032a4bea97fc1c1255d10de7aa8436a47b17dc91e51378df244da1e6c1cd00d2085a1b4c21b079a0da4114513b882244ea5f3c5e3082203b45f352fd8bea418a0b9c1730dc14bee0778236a5f30fe439952f18e0e4bc297bc53f0bb14bd6383853f0b094bce383870b22dd4bc638591e885ef0bdc1cf5267a062499c0124fe78cf23f9a977c52902a149063cb87d924814bb620f8b02a5d70ad41fd87649297102c4a54d078d5a341a920c35107764902974c3ff0e694b9e31186550b710b5e3dd876506de0b5a8efc35105b10e861a884172536477c1d052e58772435a971c27305d94a861dc92a0a5c309cc15552df803e006409843a387760e8a96ec69705d94b6e20e9122a5b301140d452d78d8a4b4a96ac35f0761151e2de8546a5a70ca414884291ee54b462a186e6a3c30d441dc91e081ef007400880f68e8716a43a152cf8d2e340a19dc409067645aa71cc3f71c714ae611690e702f24ae283bc5e120ee2cb2966c6ad0db14b2e1df9269192509c6138809f05654b269518ed8a58f09c407882ec9ed70cec2138f6aa58b0d741d94c6d889e31b2961c41716054b066058560a57f16b410a52bd803e004c07a431985560c6415850ff8bda2c8a3e6c5ad04250da61b983690f9a0b521e6c3fb07990db61b682d498db019487f8c6ca5770d2439b8448a56f4adc5b852b98dd23d1295bc3e31799) (ReplayFast.packedGroup 6 0x412a115c60510721dcc1f78389082a05e48dd822b116513360b08004831716cc2d28490826b49a41174073831625e200dc5eb0bd229b2002c737000a01cc2c8801b06361b3436785470e7a1c6c09a84d7212243542f380c1186227c41c5826505be0cd430288390ee6133442187f710721eec1fc8ebb05aa0f2421d44cd965a288209acc31000a006c36686b700e61b3c39e871b0a8e1cdc19a85a9099a153c5a580fb026a255c4c1401b9862006a22dc69f1351006e44c86c50d9201cc2c8801b000a1cdc34a873d0e3226944e1845a93e3153c93d49c392b21b242c887370c0a27c441c445b8b221a544d2845b0be63ae482449a592b2181441c8773138626944ae49f192ba0d5c3b98b2d17b603041e890d50a0a0ecc7d88c2b1f59116e4ac86051072257420289a513364d4c22d49cb8a9a0e224e3c1072659270e4ae89a918ea25f24acc5eb12d9226661880730e321c6c002851f0a8e1adc36a914f12b2135c67688990d5a135c22b8485097e47a495e850292b301cc002801b0e7a1a5436a85910e6e1a5c67b895912be25ac9af895092b317ac302883911024be44ac49bf88362e2a4d2c773165a030420682ef07c62f6a4cfcbdb165a0f8c79f4959932e3f144ba494d9822147a4a4c10723ed24fe5928a0280e701cc19f8cf700e5201e2e585d50a411db62f9858680e73d3c03945258b8e1492287c0790921003600a800d01e90e0e9a7860683bb19f431c41a78bd61e1c3b98f411072091c09f860680e700140d386c90d9a1a546188fb30eda077403992590e1e3bbc28782b083bb13442368e7f03b9069e7d98c310df2001428f85470d6e1db433c855f034e201c1c184d719da1244039801501ea04d21c1c55f0326069c2ad845718620e0c07d847722ea04d43149183234e01ca403c6f9000a1adc2a3855b0a3e30c43b6848308ce201a453c9c50b322a7a44ccc1105611db66b48eab1d6e12e43b6480781f604d487c476da4d635a46eb8eab1d6e1a1c42788530fce1d842978fe309c24d5a3a3c04908ed0b1e1638f0680e701cc4a48595133d1a569288e791aa2051c6ea45338c720b045d342c7a67a37da00dc5f7000a1a5416387470d821af436686f90b3e1c643b690491f5a41848a784cd0a663bbc00d476d8b3e17dc875807904951d1e002851f058e167c37c80050bee424434a87470a42173c2e084cc8e8f14cc03c9102899b27c42b142c78d2a17dc00286f91f6613348248fad20c20b1a266c5f709990b1e1c182c68d2b17dc00286f90b521344267846d0906121c29986690a421b24366838b04ba07760ee82b08cd3173c2e0855e8a67067c0c98ff322051336852824a83bb133c26686d521c249e435e8ffb03ba3e2a287c6d521c21b0435e925288b726244d584192645116618f8a9687e30c841918a7885bb137c28e42c79e8e03161ed83d1070d007600e801101f1001600286cd19ee001436685170d8a1b2461880c50e7a30c407d863111be4d4c44c41dd8e121c820b2cdb10561031628885e124f611d481990d4817715bc23e4005800a02ec3678cf681771be45a5800480e716644a640218b96175428d400580420cd437c8005004204b40938c31245e18c4087807309ae17842818bab0a0e115423a86a3241a02ec06285ad0b3e153c2a281e107163a447d540c589c20bd47a78fb3018a43e497887b507c24a1a062c5331cf902f612f8b04817710a4943845b200e38ba039c0050e7a008437c8c31245e18c40808737252a16447a790e11f6619c487c85f30a721164159827504ee42dc3588e910b063c92010c6f90e7a001439b8c31245e01cc3678e2b063630c437c8101018a3d3c7d98e35017a077459f82af04ee02ec87c92590e16175c010850f00ea4d6a05dd22f167e2ccc0ee842f02020594267848301760dfc1638df90a5624fc7568eb31c3e39a463d8e0482cb288c7d289828177133c24280750e2604c405d90f0818b16442d6859f0b524a5450d89c712b228fa05ec3910df230c49178f4f1f6638d438687090e1e43e405e83d52292008413b876d14463a2c6b38eb31b3e394401481fd21ed02f61ab838704ee008439484dd0d2a0f7405e40738df2001439e8c31245e4b7c08087370c6201cc26b85e10a062eac7e4850708aa1a8c06285910e3215148a791e905622c1414c8165156a29020b2c6691b2d031696f86f91e9e3ecc9788bbd21f22cfc73540738e7a1be4618922f0c62040439b92950b223d3c7d990f90e1e0ac40398a06817b0d5c9228131044e02ec1f740058bee1be40028459081a02f41c3838b04c6069c69040bd881a04ac092825d04f640c49069216800b1be4618922f0256049409785f70446116400284d70bc23f2486a851b0d9e3a041f083d9017a3ae2002c5f708b21be4618922f0e7a04ac092812f02021cdc00280c5063639fc1c7920d206214f40c98e9107160e2493791d91f4a0fc42b085911349031661885f708b21cf411187370c6203142cf86d512ae2f1c620849105620acc792829f05b9031636a8fb3178e357c15840058bee116437c8c31245e1cf409781010e6e124c2d484cf09a2120c2428f4f08de4d9418d86cf1cfe38d4818880702ca064c87c82c70a56359c6cf8e6903ca001401480cf018a095c4538746858f0b1c4df89cb13863cdc4da42c78b2a079455082c71451)) (q (ReplayFast.packedGroup 6 0x1044278ed70a9e211a193c49300820f841f3832707621de42c38ed7108e213e427849f095633aa427cd09093233ba423c49300820fac1ec83e70cb611dc2a68389191609fa3adc49f1a3d0c9e19385868cd719ac24c84a319e119ae68584af19d5161e2628d0b096a3422262c4a318890c9e1f583e1064e32e464884c50ce60c4c68a82fd1972335c1ec83e107ce1c6438b870d0886346c68b877908662fa41c48586898b357c67584ab1a110c9e67f84930e4e126424f83271abe1c4c64683910e2e420c2c68854864f1c34339862300823b5c09983d907ce1de438c8717071209fc164858d197a33fc340884f0f960c9c262843318bd13166448ce3156e13122c6c63f1a59161e1bb8aae88bf117c2c685871a1d163622f8d6705460b9464e458788be359c7a58cdf054632741538cc50b0e305c393858d17860bec02e875b050e023432f83911796351a2c6c2a3054e117c66284571ace3d2c66f8c9d0e5217541f685cb0b86097428b8d410cd60bf4144858d07323f9c6a3458d8caa1b522c3c061105a0e5c35d8d0f050e35446a0445f9ace3f7c7a582a705460f841f38bad0d0e21347c1858d075e2ecc33390b3108e117c0308ecb0d762ebc6718cdd1b56145c66b445f8e4e172c2e88c09173a2f14610845f181e161c03287130d7619cc60e445f8e5217541f685cb0b86097422b86791fce357c32a8659181a306460f845f18252f1660a83990cda2f22423d0b30cce211c6048b9d178a30841cc908317930a2460782fd0a2e30725e2d0711ffa303a423c6671d96417c67390711ffa335a2c6c2a30d0e21347c1858d0cbe199c4238cfe8b1b0a8c1538d67175a3d2c393858d176642cc8608391178a2f2467ec6791797160c3894bc99fbe3d2c35d90c107221c9c5e487130ce63ff468a4bc98ace120461e4bc59ace3d2c35d8bc5175e338c28b82e519ad2f166b38f4b0d763f7c0468bcf1a96145c7fe8d1897670a8c614484787ce0f8415188470762115c39487270b86174412e8d5f0c72323432c8ca918ce2f743bc857f0ab5211e22b87290baa0fb42e585c304ba19e47f38d5f0caa19646468c951942117c654458d85460a9c6b38bad0d0e21347c18f4b0e52175439383ed0b96170c12e8001108e2f1422b867920e2160c8528fe71abe1c4c32c8391176632342c68ca8976742cc14482fd17922ecc2c68bca97931b946284bc585462ea2423c2a3108e2ea661e806518512ade66b80651911211e1518847185230cc1cc8c58908f115c1f383e105460ec41538d67175a3d2c39483eb0e4e09744238311156e2ea485982fd179219d46af8639176619547bd8bc509ce2eea5d4c4570e521c9c12e8ba905fe329433a8d5f0c72323432a8f7b1942139c64a4ab785122adc5d480a9192a04fc4c048478546359c7a58847051230a2423c2a318520a8c1538d67175a0bf41f383e1076237e42e88d790982413428b87791a6e33f44238bf69af30a8c17a83e707c20ec46fc845700821ca4393825d0e42196431c8457091a3ccc052921f08fd2eb67a583e107ce321c65886670e9a301c6bc83b1199e0e64046908300ba32e45d68dd71bf3130c2bf820b1e65375e0208829196a196c260851708ee36c67d98db504fd35e6343884d1f063f7c39485d507da172c2e1825d1ffa32e422b86791fce357c32a8659196a32f4664845f1999359e42586871891357e394872704ba115432d863888bf1914273845e9aa30bec28b8bc29a0341b47708d4899ff19943338c9099db343c67a849b16a132de320863f1a01311e1678fda97ff017417d828a97c70ddc3a7428b8cce0a2a5d3c41b07e60d4421a930f0fd90e961f183a48c2310243084b3f814a431a599c41b0bd63f02582c4d71f511f6e3ed9082956b03a428247a58f4a09b2511caf90e1e2c6a50dc40b2611281e2e785c10ab527c62f0855a938706bc20f91b8934b1cf4707495797ae421c12248a39926421c5c54891865e3f5a3d5c5e31d9d1e060168cb68d8f0634901434188120d02351c127251118ce36391d68c4f01943d546158cc218522e6c0650f010ea62008bfe871b01e48c24275881e476c906838c826b234c2ca88a281fb0fdc09a40b7823e0582002c005016e0d1467b40b7816e1b3473f82b11dde0acc13a83a91b6203f4288c40f17c503f66d88511000a045408d86cd0d92058c07e85cd08aa49ea2e6c3570d7a49e46d68d1d25a200921d4c957016d08ae2bf850e816f00141a580b6817b106420b8abc816f00140b08115023604840b1862708ae08ac05e840f01c203a48a1920d0dee403436a84d1016e2f1c33889a50d62124401287290a8205dc1588a0707524d0205ec00502c204540b1862704561b542e680fd0d461aa427e84d1017a0ac2313c00502c6147c08a811b202208ac26786d51eb6189c26b851b0b8e2242313d0110ce2270c67f91db0c4e18cc35849c38b9a03f24d2c67123b63bda4c1cd790956361a266c55907090df6201873084570014266811b022a1b5473f82b1056609d411584570cfa4834012871b0e324b448a191e9188d08ae00284cd0daa0acc13a8e7f0d2e07e408a811b0242047c08087370e36058c05b80c1004240442c885a90b3e30c47ad801b01fa135c28d85c70ac60dfc1be8193045600924bcc401045d255e36684cc9167149c585489987f2) (ReplayFast.packedGroup 6 0x22c5fd845f17310f0631e8c3300ca0ac46af865f19220e7468c86731a2a0f0442588531e961d8463f8bb707be342c25d81fd0a16323c0458be916fa117e09982df016a220a1efc7170e32161a1e0cd5f0cbe40ba1cec85520050a265fa88331a9102160148143010d000e032872707c20f9c1d7845f00062d046448cdf1812015c333808519ce0a241ce8cd321da214c1e0876119ae0c4c33c81f30e2615f466e43c18cce015c42588531e963f7c3b09083090206cc189439d80ca2d0466f828900ae1ca42ea83ed0b96170c12e84550cb63f9c66b90d300ca2d0466f82890cce0f04672839d05c241b467043c18cce3b821cec5cb04ba11542e187290baa0fb432d8fe719ae09545f0802b07be1c5c66e42898966129c6698cd70cf2357a042c06500062d0464480571812337c1ec83e720be1ecc7a587611096021414484bb09663374669854f1396302a144cca319ca09545f0802b1dd5021622f800319be3224604905f1e96212c33382e1205e3382013c4ed08c1000e22f8003004e0a2464e8c1700ae400c0f887b30ec2021467a802f01120e5e2568d22810b327480187b30ec207c40428c0b06ca217a042cc9d00ae0b7c5c48029010a050c691428988be000c3318027067e0a2434386810972185c64a839920061ec440987028513212c42888531e961f7c3b09003180a01541cd81f107820c4c1b28c0b1919009e0328b51167a2cc482f8f4b10961ec440983990cce019434086170c8218fc3828b4516b215cc2a68b4e8007117c1f383e1075e01943938003004e2d4459e8b3116b6199c3a686791e96357c389884b168a15f47e68b4e804f115c39485d50e4e0fb42e585c304ba009c64e8c05195a01540f886791fce357c3898659191a15f4654831319320a243af402780ae009c32f86791a8e30843a681f10f663d2c3b0884b0626341426284bb1a76153c2a68574862712cc828402780ae115c394872704ba357c31c863b0cb2009c189839d0e2615f41cb439d8dbe30821cbc66700ae1b7c3428c0d183e3054144884c8627009c3938c171a8e33d46a281f10e2600bc044857d0ebe34c4144cf8318d5009e39380271a8e33d438984b10afa34c2013c727097612cc6828cf10afa1c4a001c3e707c20ebc0328727004e357c001839d062633b4144871319fe159c1cb84a7096633aa1cbc0650b1a2d22001cd59072e000c5a88b3d1bca2d12001c3970006211a1cbc727182e30846078c0d19fe1c4c2b3848120d2209a001c39703e2000c416874d1a1d000e39387b10f661df43b080030112159c01787131a09211e64e8c05192232340f88641217d009e0328d5908be197c0138c9d167a30146488cad094e19cc65288470eba1d847ef88531b563b8464c87171951211e0f884a7191e02245b7802b05be2f7412a8ca90c7e17366598c94804f197c0328d5908be009c3398d4716b6308468c84a70e9a07c43d98f4b0ec2212c262cc8f01123b845cc802b1a9a0b7c12a8bfa804f01946ac845f004e0e5c5988c17181e129c86984c48b1b01945a88b310932413c5a2854f165d009e32f90c11e96212c01380651a1e34547dc8feb1a11161e68d872b1a2d009e32f90c11e96212c3d987610f621f7c3118065098a0cfc013858716a2127c5a6458780ca07c425383c119da0d94605402780ca1a1c5a881f1078202241b2802704fd13165988c17183a129c7dc445f80ca0ac21cecb5b1a32126c6824313967a324424d8c8c85130a245a78d0b093633c2144c289168a12946754289892e12c45a4406585460a9c22f8c4905120c4c032839d0cf2357c219c84f19e212ac68f439d80ca161a193ccdd0946335a032d071064e357c2a6854f00ca335c6488ab9181d019683883270a9e153424f858d07b20f9c1c4867319fe0f8438c85ad08861a044258f4b00ca32c46448ce3156e1aea032c065190e30145ee8ca9195e07b41bb843313a10196032882d180e1aec60e432799fe0c9c24c8c0d191a334c3a68f4b10961c5c65b8680864f33fc19343138512312422f849305460c4c67f84c5073a1734193ccd71922303c67583270e99173624c8c38873b172c2e8858f00820f641f3865b08ee15342a7838904fe44ec1ce8ce7195a30842bacbfb18f635321cec3d907ce0e2467f83e1075e211c6448c0919ae2f84672839d0aea059c2e68ad50306284a423ccff108e30146488bdd19520e6c2ba837715a9211e1cc8847183e2f44607863f06ee1b6c4369082908f1d343d88813108e15d455ccd1718f62fa2423c399209e2b5438286eb17f1131667f866b098a342c66b8c91181e34642b9904f220a2fa2189c2a30512117c24982a70b96174403788470b1243ac1f583e10626172c2e8858907ce0ebc6228c2d186631645fe8c2918a20e642b982fd15712e7662284b51881211e1448c4908be0a8c6208c3318b22ff461484ab0cc61d3461c8f4b0a9a212c8648c54864f3d2c32090d08513117c24982a307c20f9c0358327214a0ec4144857f1bf243ac4034289908e117c2498327214a115c62482a705461ca4393825d0e42196431c865f0cea0a24427c4af18710a2664c8cbf19ba34ec69b8cf107320bf432088550511211e15383271abe19d422f84930082196c23b90a51b610c9e15382a308be3124193884f1abe172c2e88847155f1c2c2c248478926))) (q (q (ReplayFast.packedGroup 6 0x48b459645ff9ee222522e6c6e902f247d22c6c6970b0f03042c0cb5f112914be71984ab1ef11316326803b0f4a427a09ec053027a12e4043446180aa00b40f8808888bf102c5f540278c8e009a1cbc3971d6e3aac24f8ea487cb388470f85ff1c490eae3248c46873b16b42b04397872e3ab42518ea2872f12d424e8ea6851319e44174279880a1edc44a42098df20e220d6c667028e06b20aac64118ce1d3c7c1861b0cfd00d602f90bc804f00d4013406580b242f2014c059005607dc044400380ca000c014845f0cfa357c0aa8209072e2d42104c4b309562d320aacb45073a33d2014c45f02aa00a41d58003054209740ee865504e609e41448208873301540f88312851304cc2ea85c3197a050409d85011702405c5dd420984ba000c0ee82790cb201ec144815500520eac03282091a46336c609902311d508266918d2d04122fb43438f7718cd0b86811808a851330e40aac39900060974170402987560e6400182a104ba00a432c81dd19ae343c65c8147051233ac0aa86868513097400180290cb207741cc82891a26343c1d5872907ca138427486b105ce2df21f2c641005e2024230428980060e6412e80290cb2077415080650e52175439385c30d2e0a2428084cb19d6139c4908ffb0da90a261d5800305420e6412e80290cb2077465c81471a1e335c6af865f20da05564298761011607f42a68d0a80530eac00182a100ca0974014828908be19f40ee8d5f0c7609e40aa84c50d0621344298f830ec20f946698cb5181a051c47544c5998a33d460b8147005e139c02a87fc82ab077431d807b041213141ef815519be334c87a8be082ab16040a381550a5e161c273876120f233d20aac821103e1d8c429808b20da05522c0ccb5199e33342c08bde8b0f14bc04584e703ee2f922c0c6db17c515d68d689e48413115c0b680250412131626891c08413172c1f0857f041240ac0928f4688bf0e6461e43e5805e223a144c3990006097414482e18cb6077461e428987ca00a41d582890caa33e4680884d1f060b82144c3e500520eac1cc80030e5209740ee8d1719d63b840178cc7109a2df47c18fd509c20a2468941dd8e521c9c22b81dc87cb0e6400187290e4e09746878d3f08ae19f422f402987560e6400182a10e521c9c12e865f1abe0f940148d0f1a7e115c22fc6550c7100a600182a107320eac32f8d5f00ca09741f2845f0e521c9c1ec83e10cc6198426281470aea195431c845719ae132c68a86c9005115d66708ec51a921a1c42688531f061d8463588eb1a660f7c60c44c58732000c15087290baa0fb42e585c304ba32e46678cc908ae19547f343e587ca117e6698cf5196a33ac33181471a0a1a1c429876111d630342c183c087cb184c01784e708c21ffc7c187e7109a1a1c66281470a5d0e66032839916690f7e2c083c087330e6462443c18e4e19ec1d687128757019459a42df969a12d45a7428985ce1ac20d6c683215222e2001c003189105560fb8bf28053110c0d68d1a800730cc0018065056200a41448b3d168a199c32083ab0002017459586810cce21347c18065169a01946638fd5164e138402382df02aa405a1d5c0651cb22d2433387270756212c7a5808d21822d6c1c88cfc87571904333868085130a241ccc4a70d0e129c02c90d2851300a4619800304ba0e64646805705123c9c1cec4b919dd0a2667587271a0a0a242c18679214a18ec389849307220a321ccc4b310120b86259864121150a2639485d507da172c2e18d0519d6115c7f3402998660194158828907320e741e0800307be05b425382e1075600a41f2863f1a72408c63b43e58052129c85a888d10a607a40fe87610c4e3f8c0388bbe878315641ef43ab80ca0ac41d58d5f0c7a18fc5ca8d4905be13f45e343ab98660194158828907320e741ef82e1094e409a170c0591abe3264170802916de0b7c12a8ca90c7e20fc4258fdf075632b433985cd19490b8664c81fd07822234170863f04aa32a21efc4a700b20f7c64c8bdd204642e21efc3e5094e016423c8d5f00ca133c83e84a700560f7c5f78bed1eb619b45fa8bfb0c7a19cc3b38bf687cb07f40fb8bee8783326465081fd0c7a22321cec2890732129c02c839d0782153465443c19abe197c8108ee0873b019415883c10e2e0e721efc02900562d821e0c2890732129c6af865f18660f042a683e51a990f06253909687330a2403282b1167a0f041cc439d87b20f9c2a783de873301943448b4e8513196c22a8065056230cc39485d507da172c2e1825d05122cf45a48fe716b60e641ce83c1169e1c846af865f00ca0cfc3678c0b04aa2d541b28b2f205e07ec839885087830f641f3845e873b172c32d825d08aa170c39485d507da3f9c38f854d0e450a266af806505620e741448c911a26015c1708bc709fa34245be84b90286419a144c39d18660194158865b08aa1ca42ea83ed0b96170c12e8fe705120f043678722878332847628d3300ae12ec79342898b96196c12e84550b861ca42ea83ed1fce0f641f3854f0a9a0e2460582e119420a24762439d9866019415883d907ce0f041ce845f8a9e15341efc389067e302a1cecd5f0cea172c32d825d08aa170c39485d507da3f9c31e865f07be0e7461443df8c7a357c32f8cad1a9634ec02b84bb03fa41b4145885306061d845e7850b191e) (ReplayFast.packedGroup 6 0xc9c16f803f04be312400187290baa1c9c2e585c30ba201dc8838665017609ac156867b0c7220bc31d8bad207a01344258fdf1b562cec2408c011672014402f9013075a05b41038ba515fe3e6a156c5d10baa000c2e585c3220e02ec63487210ab22f640fd880b0b3509ae01f826900ee17442ea80030b96170c88380bb064e0b7c1ec83e704d61bf42c28ae3099a1c82135c455007e09a403b85d10baa000c2e585c3220e02ec62482df04be1ca43938c850cf618e431d847c8177000c2b3856f0ae232141e08c0080ef0c9c16f800307b20f9c03b8559070a2b9c22a8c490c8600fc16f87270e52097c19380770cae18e42ac867b04d209ac05d8cd706e62fa2135cb9919cd01de22a803f064e097c394872700ee194c31c867b0e4101de6248643007e09a416f807719c2344c6a48665207a0dd4426884b1f0e3f7c390826d1b56000460c84810ace0f0203bc00307ce0f641c38c490c8600fc134832705be0f5c5db8bad0cca40f4026884d1096214c7c38fdf0ec209ac6d58c3308aa097c1ba8781172a307c5ac807702da081c01282ad01590f5e00183e707b20e1c16f8ae684d30c9c16f803f1892000c2ea85cb0b8617446398cdd0c860f5c685903d109a3e1c7e78bef0ab234e45dd86b904d200b40198b4f17060a947ad8cbf059e34ca1ebc00318e60c9c16f803f04be0f641f381dd0cae0e1c5dd8ae6864f0b7c01f825f18920c9c678846103ba1dac0018c730076190c7c18f8718e20f5c1368501177511860018c730c86118468545018ca21a7c699432785be31241938b55187230f43218461a07a21347c18db6864f0c9c5aa443388aa0fb41f080b502a63d241264327807e0b7c6248c5f064e097c0ee84330d0e21344298f830ec20a9412f81dd00f6304433e80030baa170c367865d0a020cd419f8f9d21422d145a681fd08c215d40e78c0c886718ec669803b0d9e1b346708cdb19c6139c3308ed2864f0b7c6248c5f064e2e346588cd30cbe338c219886b16e9197e6588cd300060fac2ea83d90b861b2466d8ce105d6140416784e7153110ce67188070cc236f2193c2df007e097c193867d18aa11543949296864f43bc61c42df989210cc624803f064e1ba400183e707b20e1c12f865f18e62eec33581dd0ca634cc16f82a5197e2d6c1678a828cd71d6c685465f894612d468484b5064e1ba4608865f1a561c8438786c51f15197e16f86b304be077432982a50da90c9e12f865f19ba0c9c67284af03ba195c669465f84be197c25184b5095e19ac5b58d2d169a07746844b4d8cae194467c466b896a128c12f8b4d08aa1ca4393866b1a2e345432b8ffa96d7197c25180030cc22dac3358d1718de15645f4902f173b3e9c7e74b6b8cbe12d412f8b4d83ba34b432b84328cbf34e42198455000631cc321825f0e521c9c32b85590c722fbc32f8dee807f000c15785c30baa317c5a686cf067e0d2c5e38c49173a00fc5df850717922dac5e14bc980862f0a5dfc3d90b8600f421e9032807f00fc5df4bc798be31245a68b9d0d9a000c6128c2918a22e845e2c64305152f0e6228c2917aa439461c4bbf97fa30a4619907518990c0e1dc929a807f00fc1038302977733741ba8d3897672ecc6194bb79a2e0dd466b4bb386ea31525d7c003196231941ba8ccc975b000c5d68c6919020ddc5ec4bad9fd20dd41bc8be096a3000c5a88c6516e60b4c6644b99800632141b98bfa971b000c159430380d60d2c056428b860601741454b8986de2e0697587ee96fb000c321863f19010b7e16f84b90976347a5b7d3350fdd2dae2e185d122192d7e28b86d496a3000c5af8b5118f12d7e16782cd17192d6e00183eb07b20ba47ad884e96ab000c6124b5185a22daa3bbc1370eed2d3600182aa82e305c47b083d108792d2620d83f7045e1dcc0d39214967b0efc4164b31a06a3e7a595c3e307aa0e123bbc2cd0eed039622a80d901c92c9e22a80e11de50ab606a81a8821f1154156810e95ab0c8c8ab4ab7857a2ada431c86310712ae61f983bf08712ade2169114942717d422b49d1820227424f2ce731d8e0c0c6f049d19cde39824e5c4270c21249e07382e89243048418a48eb8e7a0d2436b484f87d6213a45cc73d0c2122362058885884e11061a484409107435c4df486d880e3642344c6891925115e08e845690bf03040af485581820572428c4190875213e00182ea908f029c0b0483f88020b44117483388163dd2416c9bf1e862d4a413c4190bd216547df482187ee2cca40fc3f91665204e2ca87df137d202639c92328fff3ef421c47fd9e823df23f3c6031f02324a3efcf950c051ede21088a28f631c5c2d181df07691e9637c85ad1a691df6073815e878f221444583c71db1110e07490528413110c1ed8208868f0d1c9254763880e456a3a7c5e523291c1674c8d63094e3a7a24dc49b1ad51b7e05382188db70fe491f46899f021822121c101048519fe75e8e8d06ea394a2eec5dd1fa119b633286808cb316f421e46498cc240ba30bc5a51c0d0e0e2f5841f0705115e2168f4688ab115c22a86491d35115e30b864908ae1264756445788ae3a8c324c61708ae11543248e99093e3a7a324c49509563a9a2ffc5ff17ad186e30d8b248c8f0cf413782ec8c7b040464d46278b6a181a30dc0cd2221185e49385a921d1184e20287731102)) (q (ReplayFast.packedGroup 6 0x17476086430cce37c4340479f9196041c47a467191260bec47c463584422e42198c331026619c411f92df0c6a03049a8467191b2088c2fb879f019618d406086710c1a230a338c25d0ce2309a306c4d70bca446411d83d916610cc63cf80cb019e18d4060824f06622364496891d07ea230c11085e504760f64306919f0f6a22b441689328c1b1cdc39c860d12711e7e31a8133115223743cf842b118e4b7c0838dce8f3f097c31a8e6304ba392c131839107620ebc45f879f1f0e3d2c42690831d12429424990cd1d1d22fe019807f1d1d22a619a8dea86630cc46f5476781560aba31ac8f101820984131825d019e032c5ca87670c6a22fc483891505a630944544915818209841318c4d11530fbc8c988a8920f04cc0098019015a39fa168c2d305a2392245fcc2305a6312a454c8bf1152103c2058907077e245231acb951cfe18d431486b10266004c00c80ad01823be22a4c5491dc51d9e09987670272097472882d304be004c00c825d1ea2097c2498deb1d5e1b2c7348ead178a3ac23b3c42b08524b7c12f8013003209746e48dcb05a60b346ed8dcd0d9639fc6ec8dd51bba02b432188b50ece37442608dd2972b2e5406588c2972b03048cf4b918846102c7b343a386a20e8a5c6c3b926052e0e06780cd14052df603880791f59093618b824d0621268605189a096f30c5c94382e096eb17cc241904896e744f45eb486990d209125b5c7a51f4a488a5b0c35722e12d6e20c831d26312d6620d8321232e25225aac59316a314b43044b4f8a562cca5a6c1b10b2a46e22b1c5350ac52d1608f9102968310b408e82489677106c59cc739166b1a7c4604b2fa66a20e257fc5f715c73d1c8fe826a8b1315040e98588953316545c242d785ae4ba24e9c0cb0f7246d2460c3f922a610ea44bc3f70196486c4bc4877857a036c093918290e71dcc44092b890d705e43b98bd6905f157c72b855a90173d047964807a2aa0912050c77311022f5c7ae8730812f028404b8024900b1c3c0e7925c8c773094611863b0c82013472643138c82015c85d8312808b02d402284548f433d1c3c0c3d10475188e31583570c5a188c0c5477b8646447c8da46bb80ba1aea3adc6910d610e5602987a086ab42cc7fc8ecc837b1a4433a805e82d705ac1ca83550ef606f20c3cbd7030e2cb235cc73b0dad19ae2f5934f0c05115622a8f4888bf115422f465f88aa4cda32ec455228509d622a82748a671154299465788aa4832328c4552691193e22a93108c73115499f45cb88aa476a2cdc455263515f622a92968aeb1154937457188aa499a2b7c45521c5140622a92f0899b1154979448188aa498223ec4552461118622a9280886711547b643e988aa42b21efc4551a390f5e22a90f28783115490f43ad88aa3482193c455216d0bce22a903085c3115457f42df88aa0fa2156c455100909ae22a8bea84d311545de424d88aa386a107c455112d083622a88c083bb11548b7418b88aa38ba0b6c45519a9055e22a8dac82ab11548ec40bb88aa3e4203bc45523d101a622a8f9280cb11548b0406388aa401202fc4550c71009622a8024805b199c02b8643005a017c860806301120eec72790b480c7190c814405f8cce190c867404d808601bc26084910f6a11da01fc14705c1008601f8c5f0e32018c0268c49004200fc62f8003055630a438d83e707c20ec46198c5500be310403a84b9166a055c6fc820d17fa31ec5ea40639892008401f8c5f0e362df438c8c2918662e841798c58809b008401f8c4918be01340018c29184a30cc5d0864300ba21cc031404d8042000c02682ae80c71c6462c404d8042000c1558069007e000c1ec83e702ae08341c28c2518662f541b98ae68043000c03282b300ca01dc0108c5f189200fc02680bb02aa000c61e8c2518a231045fe864300c632ca0aac3e10b9601b40108c5f189200fc02685d507da14740aa81530499055622a800307d601941ec8c5f0e521b2417587271ff601dc624803f009a170c86a8b51153205540c58b668177013400183eb0baa0f642e580bb0d920bac28e816d16a22a7a0c5c003031639446848d2720ca19947d3906c8317000c1ec83e709d213ac5a68ce118f20e1c6a4837514f905566648cbd09d62dca05dc06d009a097c00180bb02da05545b98c65197200cc321903d109a3e1c136871b175d055605d81550d0e21345aa8f8702da21ac5ba8fcf16c2200c2a78b7882db00f476841558006345463e8ce30c8640f44268f8720ca3f3c5c88bf7007a10ca05dcc510d0e30f44258fdf10ee2e82032c2a5017601dc62f8c49007e013438d8bad02aa0f7c032415580060f9c1ec8385041e2ff44e98b3503d62f52032c00300ca335c6378d171a322fa45ce8ca280cb2df4001903d109a212c7c38fdf00ca2ce45a08fcf165d02ee62f8c49007e153c38d804d000630f46128c391766193a03bcc5f189200fc026805f987a127c62040218d8a317c624803f004201361f083e70cfa3044115857d07663e2c362871b07ce30442be83e10cfa08ac1d98f8b00f6097c0ee804d0ca6000c1f583e1066a0acc18b8121041a2eb45ea8c4118aa30e42558154809b000c1f583e10cba062c19a82b3062e010c09080ac807f0c9c01f825f009a077432b800307ce0f641c382df15ce097c0ee865717662d52026c45504d2) (q (ReplayFast.packedGroup 6 0x2174406884b120e3b0c32d8c5718b2013433a86151d8d00fe7618e0d007e0d560fb8e94807f0d54249803f1d690d56766875d1fbe0d547398c5718b23e9448289079d5200d475a49058f6a304247fc5451dc523f628b8ec691f704fc75a48f99d6a0b8c76141ad835a3ad2478c5171bc1239624f8eb48aaf155c65548e3863645e235dc2a705460b9c7428e7320b61aec6f048dd8cc212ac876884d1f06190409a8c71000200bc72e8d6d054e0a8c74288791ce523660228e0c91af1c241af83b291a714ec58248d1865e3d923c0c24b049216f43c044238846324a466c5751769232e1fb8fbe91931ba443f9232918f1be47078b6a83df0fdc3f687ef1e821dcc79681ef04590e861f983a088fb10a423e48bf87e62cf2232c407161100e601c8464874b0f6c1d248bb8bd633422c4c5f50b1100d624f803485bf0f7416f484f87b2213a456c6a71fdd0da62008368914b17845e04893844647aa0c5c42903150e861dc83a088fb4a1c23e486b93be3f62230c42908c10fa62f983e88cbf103c32f453387be14ca414c3f3254120861f991e086cf0f141b347ff880634ba1f5c5ad16d10eb613183ac85bf0fac16f428f8f6a0a3c1138225091e039401284751fb91b9e1af86e68fb717cc94947b188362b523d6c2bd1a0d1e7e3ff86048e2f0f445bd467f8a560e0a069c411124d00ce01980d31fb50bf64e88e611bba0bf46e5464d88364b947be463b87ee106c2f58821087604e466c463587ee481a314c8bb0196238a310c3fd15c117761fb843b0fde1dcc1174379880a481c1bc88b68ba3060c5b945598dda1bac31044238ee620e454c43af8b262e121cbc3f7087622dc37487ef10d60e2a1c0c3870b9a0e12198c70f20990abe1dc828d87f23ba439842878d2e4be2133c5eb1f8d094e18e8434840f239445283bd11c5078e2f5894883bf3e04596413589563b4a011c25f0032008c13181df1a7a078a081d2dd253903e67aa8ab8815b0ff4965408d8266097c009801904c6097400f8391066202343748e7f01f2040c1d781350cba0e2c07a82071b26365405684930c9a368c343828d109a00046f4413581f2242a081c0f9011a1ba412e80c5121503e604686e9066204cc009825d003e040c12980f501f2179409a859d08ce44a209ac13304ba0cc404682531cfe040c3748013003e03d407c85e50156097c00c802304c6135c2d48135047e119c2ad81df22e6171c81689fb0d921c9209ac013003e03d407c85e50442097433f85dd04ce08c4233855b0ba23d9c215813484cf007c0098ed501f1094e6c983751b31040e099801904be098c73f8013015a2d8c04681031dae081c0e788a904ba1ba433f81330c52004c96f828704ce041c46888d30b26094c46b42678c52004c47d88fd0b2623fc129c5610bba11da081c25f04c639fc0998013003202b45b1808d0c5e094c12e902d25be0a1c1578107020623742b2849111fa0e041ba82671cc6387474481b518d90e0612e8232855f0974046813304be098c81692df075e108c20a8e7f118e23344648565055e0dd411942af9c9630bc5c48bb8850f373c1ba8dc8811b097c12e82af011a0e441988635070204cc1e88013003202b41438397042615643cf4397811a04cc0098019015a07a41c88331070210ac21483d10c5e098c12e8207039e0e1424883970b5e36646c58d9d1b260dcc3ed45af8026007c07a8dbf01f10e5e09992df04be09747318e471b960e5c6ff428784be004c38b8ed70769023631a83810856097c00c80231cfe02ac3d88133070210a41c8842b1cfe124c96f825f011a39b46e58687109618ec7ef84c1006a399a046c133070210a41c8842b1cfe124c96f808d09820a1c83d8ea6850f199c343884b1e96420c860805d1ba502361c88331070210ac21481330b5e39fc055849325be004c00f808d0cce1a1c4258f4b218201746c48dd101f213847bd408d84ba0e447478eb71caa376474f805d10061eb404682871d86041c3878135826a235a31dc4931052017431d84c69053097c12e8e471cda39943eec8030ed518ee317825d0cce43047a5884b0d0636ec31d479f84be004c00c801f015a08e410380f51b1e36546d08d9b00c2329c6d1439786e61e7a1c0c635066204cc12f801304c2098c00f839107620ebc1cb80f516ce2d941c083ee8ce30c8c6cb43819b3209746c980130e2e368473f8da3076e362c1c08207208d0ede1b98fcf03f61f721cbc25f04c60ebc1d883310266004c130801f0722088438787171cfe19c41f785e3112608dc07c839704be09742498467076e20a47318e471bfe389c73243b79d1e395474f8e271c110e5e12f826307620edc1cb89229053199c2498467115a20a484d48ad9d0e39347088e029127097c00980190462081c2ac8d951b42368c0568d9b0cce124c4148ca68ce3097c009801904ba007c2e183d9184a30a4624843d2256190c333820709c202b4249828d1ef62ea42608c388c6b0cc4099801304c20064131825d003e36946298e9318aa396c07a86350cba224c741867107de08c4705837311c20c8c482467184be39c4215842925be19c46ef4893803e004c00c81330662369407a8c5504be39c412e8e5b1d26314c130826307220cd4449842b16c639fc76083ef015a199c11884931c22382a449c25f1ce2097472d92df1bbe) (ReplayFast.packedGroup 6 0xcd487086c5066a00cc6f5802f0e0e167c29c854723ce0fa2019c3350d8a1b5c0968127066a37ac017870b0e0e167c38a80350066137450390e10ca6017a01ac5e300d23d12019c33521c200bc38a873d0e6e04b40938121066a37ac387870b0e0e1b142cf85f30d2e077428081f91b8a146c0108583006a017c01d841300660c34155802704fd00ee1c79363064d00d66f586530caa158415980bb213100ce1628ff500660e3c31c403386c605bc008906b0ac100be19a86c50a72167c2f99063005e1ca431986a509ba0b1434b81f90bb2178c39187211f661cf418c84130a420a44186817307dd00be45485390be6167c2c2848d0afa1c82015c6d70d221b62014c129024600942ba92ae804f0cd4011c2b100820aaa000cec300523a8400084ab1d69000676190231d2a00a4000802709963ad40158e851d4235b40178ec30c8204f41cc8de11c46008c02b8e7304be00cc1508ec71cba198446e84e90d06369c42680451f0e3f3c7064023804e00a400084cb09a235b474a8ea11d860e64711857f005e3ad409e8de1011202140f481f71b4e008c46c402b800235b40148ea1005e00d44298761072a37844268f83005639cc12f8ec31d6a051c71980870116369c02a8e231d2a011401f40378cb21b4a019c05311e100ae0148ea1000235b40178ec30c8206b2000ceb500023b140198e85006e39cc4718e5d00820974761866700523a84663802b05c6369c7548de102a602d444d82e700de416c81984ff0cbd000676180371ce6199c0198e8500523a84320868317fe21344258de11f060b947548eb5111e000443c88fc806700a47508ec30c82010c7628eb509ce00cc09a803b054e3972019cec30cce00ca021c0430d963b1a021c0291d420a9c72e8ec30c82198475a8cc71b4e36f46f0828b0065009e0138d6d1d8600a47508059008620d47544059a0463b0a021ceb51d2a00a475080271ada00bc7618641027a0e646f08e230a2e3b1c33086850a5e21346d38f8300863afc8558c771c1a39cc12f80448087009c6b68ec300523a842bf822b182218bc7398045062600fe0fb8e0c806f3b0c1518e5d0ed600a44018ea0804f00a475080271ce60a8c72e87dd1d8500d63438ec2805b0d748c64027804e3aa475a802b9d8600a475086410aad009e0158e5d054e3a1401680271bc100b601488f91d41009e0158e5d004e3b141538e851d86199c0148ea10c82145c7638879215e00044258ed31e96138435d8da7198e3ad2013c02b1cba010412e8ec30cce00a475086410d0621344258f831e96009c6d382a71d0a3a54859874d1bc2388c0a980451dae38342318ebe80573b0c016884d005500b676180291d4200ec7c3807f1f062d1c016869f1d8900b64718e851d86199c0148ea10c821b2c7638eb5116a0a2c6d38dbd1bc100ae0148db91d4100a6014854f220a00a601580291d8618fc016402b805200ac016c54d1d9100ae74a8ec31c1a00ac72e8fcf1f0e213401a8ea9005a2394770402b806a3aa474a802b1d0a3b0c706906f054e35b201ac02d1d2a00a40158e851d86383462b8c59097e00d472e82a11ce615342a585451d9218fc63d8e23045619d477189e51bc201747144035805a3a547618dfb1c1900ce1528e72805b3a54014802b1d0a3b0c70686650cce19847548e731d8e12fc1508c2b18220a941858e5d1c46159c6b68f8b1f9e01540f5816707220c3a014ce9500523aa47618ebf006635b425d802b1d0a383401a8e5d005a38441db8e730cc20e44763830b1f1500d67618ebf006635b425d802b1d0a38341508e732046142a014ce0d1d7e00cc6b68ec30976016474a9001005100ce75f80331cba00d40158e851d8638341528e731c263a5201acec3096a3ad2019c02b054e3a12015c02b1d523b0c75a849f1d8600fc2a68ec90c7e00ac75486650d06212c01a80331cba00ac01b8ea8807f00d40158ea9006639747618ebf09461a1c425803785460b94739402b806a00cc72e802b1bc2315c62c80370a2a148c390403798b2315c2608fa50bc223fa01acd6d1d8600d43b08853214e3ad201acec31c1a3ad425c814706aa022a019c02b1bc23b0c7068037006600d44268f871f9e3a5201acd6d1d8600fc01a8ea8807f35b4761803f0a2e02ba01fc4b91d6900d6253875280673b0c0198f87109a00d401f82cd1d5100fe7628ec30a2e00fa01ac8e31ce6190c62b8c590ca63ad46558ea90cfa0132019d06500fe0eac6d382c91d8a13f482d402b9d8600ac72e86430066010c6b684c11d523ad401a90691955010e0198493005639747618e0d006e014c09d83951fee010c3af87611b4e3b147c388530ca613f403f82c90eb602be7f88ec6806700ac72e88e31ce63b0c7068037064a0bd417f8ec700663b141d58f87109a02bc6b6813b008502be70680371d86315c62c86771d2a0e441668ea9244e02bc2918e231d9207b487b42cd8c8619b2057ce951d86383461583b71d7d010e761802b1cba383401b83ab0f4e1d844718e73072a23a482a84bb1c463aa46158ebe806700ac72e8ec30c860c6c3298f5b1b4e04dc05782cd0066138423b804305650c963bb8da71eb63b141d582cf0f461f2c47d8324807f1924763402b9d86383401f802b1ada0a8c30a403f807e35b4151803f1ada3b0c30ace7305f642cc3d787b31e96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1674233848887972ddc450400988a6114410e85eb1b19001e00388c5126a13e4497916912760024450852b089a114427780c109e2205441c85cf0796247a2e7c7390c1113be8b4893b00122284295844d08a2173c2778817110e0f2c48f861d8e724be22e7c69f11e6178c13644f58e7a0d0c4a54009a2d224ec22984510012247c5bb88db043a17ac3f288171436113422880c101ce13d428ac69f11e500268b4893b0012145446d4579868a1df22bbc1c90b4a065c1094515a3a62444509890107f245a449d8739034a4c8448688f3077210de7e2831d086d13e6003893522d224ec46284f911423dfc48f8009010a236a27cc1a5121a167c29c85e522d224ec11083cb123e1ce400488db0bea478c488841707720a3465d86e90d2e49fc2ad8e2b004213e21e5c40b0796236c2fa8312879745a449d845308a208742f585bb1b1a1e7439b81e322ee24021cdc54103a6063c88e430b8bd6443c0f141bb8f6a0a3c1138225186e046c28a40098bd6173a003c8c50616306c2cd81e9123e17a430f8009000e114c30e844f0b9e1ce42d783cb106e208c2bb8579073606ec3bf88750e05139e226845109ce4be2326c1c103960c3a324c7810c87045c08880248b9f1ce42e74639833208e497d86388c83109c1154639a33e0f4c06e86c7054a00941e885ad10920922319c42d035a0922317c32301110c2e18588ae8c53188c21585e304923d1c0e885c9061e0e542c34623822e472230dc45308a236322e7c45308a208746c644e9881645f2185c4e903620c2c45881b3117a10ac91e43cb87f20f2a185c59b0bd213a40d881b30616173c226845308a21ce41fc8d8d079630d462181ed0a9e2f4a2e7c1ab119e243c2158de68b97172c58243cb88a611443cf83cb1b190c2e0d581b1089a113c46d842704921b4c2de9121061601d474c854f1d4913a62cd85cf118a13a444688da8c2b102c22045cf8b36113c22985e90af21d5441d85af123d172e29e81dc8b5f1ce430244e98bd20874274459ba2d224ea2c3c0692125160e21583548a5f045c29743138816109c189457f8bee047c6f6457d8e7a11922bac34d1f1115c62268451019a13c22b7c44d08a2186a2abc4d900bd144e2898bd68a97177c30545459806236a274c453089e13a2299c74f01d246a2297c11100d21d3a291c4d71c5a14e411382250a460734247913e8a4702ec01284750ab9145623a80248a171c3c009450183120ab227fc3f7077e431464944fd889a113c24184df08aa3c54237813483b70d5c0ed439988ce0e643748ef5140e1a5c2c38fc888e3120c3b685d71dce14fc2a086e504be11c40ee44e9876e20942bc44e7910e205c27a44dd8dd21ccc266c6971de9129e10e845308a216ec3ce8244892702a43a14481864238e2231c0a704211186053815a88bf136c05d44558bea44fa139c273056510ce1ab8d5b02a63b721f4c6e911022022023c2bd07a60d7417588d1008e00921efcf810c410f5e19f826f248d0f0692c86f902da2d2a009c03b0be6178c110859f0a721614826848f004238b426e84df00250ede22884530f9d0eae23385ab0bc206643d591130a7a037404b84d0873317848fa90e702f2222491b9112872f104407388d0872b0c3c40780be86530ca45b8430d8e7247d200fc739003d05c62fb84d70bca07740b883e107b21b4c186843c82e308840b885d887270c847e0414d819e0ad418f814d0ffd0e3e4d08ae486f300940d480db261109b6208823a806b48e41364013802600d2014c01300510d560098afe864f004c466428f80260a3a022c0130089025e0098096837b004c0de43258026188a189c01315c50c3e0098b2681cb004c072428980260a22186c01308a90c2e009845e85ff004c32f4275802609d217ac0130a650bce00986e285cf004c32842e58026193a171c0130b950b86009859a859b004c2be42c5802615d2156c0130ae10a96009856e8517004c280427f80261332135c013090109a6009846084c7004c219426180260fa212fc01307bd097600983d68457004c1e042078026224a0f5c013064d077600982f2835b004c170418b80260ab20b9c01304d505be009826882db004c0ee41578026062a0aac01302d9054e0098156827b004c47341358026055205dc013017501de009807680d3004c03440658026019202fc01300bd0096009802481eb067c2d580afa10a173c7c7408d846a08dc1e8808b8b7a1b4a009c0131bd502261f9864c80270d2c009408781a2468c63a408581d217942fb811f0f4101fe07491e480ab1ce440f401f8bd62d62009c349002500661a887648027247419f889f011a01fc12e80850e72397c18d8013003e006446180f51b5218a420b8379072e242a00cc335113e023403f80850e72097c73a8c5f18b61f1c1fc831b010e015474b801911ea240c20c82b51f5e0e4c7f240198026098400c826304ba007c2078639070e105499c405591c201541038e96810f0cd444f808d00fe097404287391cbe0c6c74b83b906ea29dc47b4085a2d224e203fd16912721b3c366825f04ba01fc7568eaf1d6239a472886670c861a2c340407f913e1b3c295852d124624b402cc4d72109015620781970b5e45fa029c69721a9010e39c88c0807f07d40f88d68806b15f401a403b8a72167c2f9848d155d00ce1499300805f) (ReplayFast.packedGroup 6 0xdbe7988b2c86ab1adc29e81ea806b00d4591432988220d5201ac9ed0e060ca44d586cd006a14ac1b786628d230cbc3d64663935614b439c86630d3a1fbc440873925f21a5c348469da04a2b42331c9ab0b0714ac58f40358e7226ac2c1910b006a0dbe4308b1e806b0c8c39c910b07f22b4458f8419204a0ad42f288b71f82010c3f687ef0fe616dc34b869d0f761dc43f090d50dba03040a882d501020dbc01a45838b063e645544583955226ac3718f3908221ce41fc89ab15a22c7c20c9025116e3f0402187ed0fea16dc3228699103218246188aed0dd6160c0038aed083224c458083510fc21d6c3808663067e3c223adc3bf10520e840f9830112251d3620c8ad08c4f1a7c06788871112205c40c862709e51b363668b1482470cbc15e8411085a088c67490f12486055418b8b790252048c3a68f588eab06b4948475389be49323a6c5c305fd1c0e36689ab0e060ca238ac41901591c0e517824f0b362c543718ad1083212048128043163e1fbc34b87730dcb24f499946e386422b42366c6cd049e0ca2366c3291ed6109c30a89ab0e7a2b445178aa9063e101415a89d30d2e0d2436c46b58e7a1ad235dc40708810c6618c867b05221c4a35ac3431f450ca61948b228d0b0ef435a432993da26ac8c4868514da166c345801b0d760cbc36283290a5636d458f4329857a181c998883702023d041948b9716011aee20d8aa90646442c4608055163e1a5c296869189ae421458d468ba3122c5226ec4dd0e611a164d5801b0b3619b4536468387f2007a336cb150c230fe4308463b969218ec30dc137028a4cc2308cad116b22c522fec323268517ee50e801f1411166e39c8b148ae33dbc41c456f86ae2f6a266c16d008d022e87e8f5322fe065c2df80db054a022c1ed817705590bde3ca87970eca1f6417b40878d3e021a229d2411f8d0e06206826f06ae0e02228c26f25b9113e0aa8316889b1ba426643cb863a3eba1dbc78710fe20fc44a430b83223e3a004c32b1c61001e1db8935089a0c2c003859b0436114c2288009115e16546c64009876e24d4226830b000e166c10d845308a2002449285931b19002622783b7089a001c1e5891f07ee0024185859b0436114c22887e30f0e20dc11786070182051445080a7170d113e1db8935089a001c1e5891f07ee0024185859b0436114c228856f0b2a22bc3f187ed0876106420b8901236e24421dbc0070796247c1fb80090616093c2cf89010832113c9038179076d113e1e5891f0012093c480841900760c2c0038321063a2284479931f078222bc056890c876f14e400383cb123e0fdc185844f0876230445b87ef0dd21dcc2b090a3045e24bc9b083b709d623cc450834525ba3c142418fa48adf001c185859b0436186a2a2c787106e21fc596922d0c0d144e13791a48013002446d43cb8012236c28983cb125d144e2a2800911b6300c49a844d0616001c2cd821b08a611442898d8d0fa205e42c98889124a3bc487345458616166c00385450b2222bc2ca8599126a249429c856f125e49fc2e68f8e8adf002446d83cb876e0f2a2a2c59b000e114c228830b0436363400488db089a088c5bb88a1076e24bc3da802109fb16741cc43b7800e166c295856e8013166c2f5830b000e086c2298451080a144c2dd87d1076e00240bc8791111220e42c8822f21ce1ccc30380c1245a1ba434b9151125d13be37c927e889b166c2f48934861719b439b830b115e13bc213844d0c2223ca277c0070b36236c2f5851309de05e40c1890d0df21d8a226c66d0e6e113488b88a0889b1cdc336859b061622bc003821b089a114c2278451236a1e1c3c687e31022205c2f485fb0bfa12f449a8571124a14e42cf84fd209a24bc14590848617001c2cd821b08a611448c588a1061623cc8da87870fc617a42f5854512690c2e003859b0436114c22889cb224a236c18589008cdb19b448f4681859a1c7a336c7390b35199e2d68cf28ccb1c2c383805e8cc30b0c162465f8df2320a131c25f04c5144e003821b08a61144289465987ee06e42f688688ca71684291448188321202291c5e10a45194624184d7173d193e0c4826a800f45a4003893a8c3f027c97f8095004908c611881a307c201140b9807508a911f6362847c84a317d409a825081f303e497c4007800e23122e7c48f0a2b03740778024894f123c3b64007800e129c2e787370e7217ec48f840b1ade22bc2c885990b2a1454277c45308a2236c488821d09dd173e2c888af0b32165428a88db126a08742f583b70f2a3f1c28589108a2b249405c8934878f1ce41fc83c71011139e2f583f90e72106c303843b027e091a253c007094e3e5c60d919f0182247c39c851509cd129e60d891f033216442e785eb08363f4c25345cf84720f442e791cb11b5173e11c83d10b9e17a449488d525f608aa2e7c739033216442e7892f08ce24d42c989248b9f11342298451186a15843f188c8846f121403b408f816a0844424803d004901ce0cb807322fe0c3c0e6808f042102e62fa85390bc608842e78f45087a157411b83d107b211bc7dd86d3017204d22e7c5f50a7206440d183e1198604d4012848b08a90f862fa85390bc608841258f470f4204d41f090b088d34bd4263846904bd05c6092817089f30a6402f44efa21e3f1a244c7b509ae1c9c010908500ee)) (q (ReplayFast.packedGroup 6 0x131c236825e86631c1431d8a690902291a00fc01f12da106c407401f805e167c29c86890e0a007c056846f066202f2237c75b26ba11ba00fc01f13791c16506868313f11a263828a1088e3088c16e80210f6a0b7429c859f23c600ec01785f309161a240e48e07227e1c1c7c584708e0b2bac2408ab28d1314e42cf91e30e0a20544c58995128e265c4aa85990a4e1a2240ac0bd101f253c4ae80ad131d1c1629c859f23c61c143ac880d9616278c56f8a2108df166434442dd8b3e120c16e846f098d1c1605e875b26ba1f1c99d87ef0fea1dcc40c86090b3227a44ec8621137111a62f9848308d21942238c43305e90b7624185f308e204d409282dc81bf076406f449b8e0a203424c849a901b3a9c2598d6481bf077406f4805844a47ba3adcb0b15962c642408a2681bf1d6c06f80249007104401280ed032a08f2400c26f0b711ffe17782ed0096018a336c5eb265d0976336825c8baf120c2eb47e584de0cfc79d44f18772264a245cf3909e2122c0d2899b1352268c4c783f90a4e14e45f3859f0d5e253c2cc83bf0c12210c3fb8b53253625b48f189928fbb1ba45a5448b882208e424547d189062012245c5a309e210442f18be7034a266c4a7898f07f20efc3e8895912da402c21e841b06f221a424581ab035e42544c947d18b4602e2357c6af193d16fe2df8e368d5f452c8fd46a78d5e1a9c02f475b8eb6009222ac59f08a9142626d806889b3136428447cf8006496a3e3c7b313ba0ee44ec47b3877a0efc56c47758c121dd40a847af8f6a3be401047ab80060bc23c0c539059a19943bfc47313e11d6e03191088eb314b466545c18b8202fa39fc483099d1496292876c89cf21fc444888b1e8220643fb84e68ce71c3c0e7919887270fcc1c9430387e60c0a0e1c1cd038503b606d80ec89e313c479c8f970ce630c400f859f0a7217ac2f980130e7e1bf438786070a562bac2298afc803f0fe400f802f139d1cfe20d85eb106e210c7a087f71e5a3f1c55c81ab21ba2b62339c5eb1e72278c588852b0c0e20dc7a08fc70a162bd2278c73f1f2e19cc79c8411137a29a429c85e31862167c136843d14a603040bc83bf078e1ba42ad845d09e200bc52344f187f214ac1908419204a3f043f785b509e11cfe3398a608dc714e42f083ea8b17123c2c541c383860092264c48b09911ae60e1818904251a7603183ee8baf40fc0e685d68d17036c01281cd0b4a084a339c4110bc6167c1368231087919b60ee81d9026a018c3a9464f8e72266a2c4c5a50f9647340e4925d0b12381c03a85bf004a02d4136461b8392193c915445f88224802135d1cb07b60724363826a815f17ac3ac81e2801b464c84280af001a117a2d8c8ad00bd0db63dd83f308320ad41b692ea81db03b40124583849e29b2185c53d06150c66161928b0cb9069e137835710622cac48b9257057e063c01240338bf60c6c37989ab0066069c39f831b0b0616c439d8319213a1c9437b81550dad17f6214917a8633427439283190e45160e2fe875a85270a4c04a82b0834f17ec379831b006616c439d8723213a1ae4339816d0f0100ce2fd8033026f0c6c82140338bf626ac3458033026e2c5419189ff1476160c553414587f24a8c5a941378bf61a2c019861b13562c5459186c50ab229b439c81a7063604dc29581451b6a2cb451441378e72069c9988137165a28ba30dc9ab0c362c4c52e801b0b3619b230dc32114122b3c52285838e72186c5a440338bf626ac01987ab162900ce59185fb13562c5434e868b0de60c6c43b86c500361ce4208869100664b4c13880250312459437185830c0d1b8e2ac873907f2210c3fb843915da0ee4580469d8bf626ac2fe875b0bf626ac371868b13562c4c55f8a5d03c63d0441b859b162629742f589ab1e724ca4303468b8bf626ac345869d1f321dfc3d5c32315511dfe5898a93143a166c9b087ae8eb729d41908a928d3b1b8c58a468b849e1a2a0d6c42d057a10443e580370c6606b415292631e8d00de0df8189006d1a2e2fd89ab0dc626ac2fd85fd0de63e5c549461187fa08ba2fdc5fb22da1bca2efc5df0b623f422fdd18916461a2c1fc89ab0e7217ec00d85591f823efc02188b70a5614b42c886970c222c7a2fdc24f0bf518463748ef5163517ee591868b07f21bcc4d587390d3a1d6c45b804308761ba434b87f5103217ec00d8fc10c0a1844296859114c63bd453345fb87f21ce43ad843b0fda3d0400d8fc10a5a160c79c877f048e17ec09c8b488eff1eac4fb469d93561a743a687c70e7218e43bf469d8e721a743f787731f2e1d345178b570f662c7a3e5c4112609184639c86108f8f28bc39c889715511ece1fc873908761fbc3b98b2d018248d4021471b8e360862156c0db0b7e0ab415281768f5f218458647ad965e181a3d5c79d14c51e9e3b9899e8f471ba44d2479d8b5a0e62219c33f25c10b9e206822306ae071c21591cf24120b9c21947818e761b62278c81509e11dfe58f910b15511dde20b8b008ed71c9c7db4559883629b2003c0070ab1061e00381868e93001c3a4400b800e002a3a8c0070ea11d0600387408ec7001c4004761800e21123a2c0070e891d7e15f82c48ebb1ba4905475b8836106452247038db21a5c0b78ffe8e030d0c96646f3a2d200d2366c31f056a1ffa35bc6f30dee097a331c08325dd) (ReplayFast.packedGroup 6 0xd4c12e801f1506263c56c92f9067e039c2b2869702ba0a8c176401fa4b2007c546897d0e1e0d2c97c92331dba1a5c37486d50fa6031200fc579003d09765018a17142248cc1378357081a497a03cc41914d2040c51f801f068a0f0411080e70822083452985390b3e178c1df8ab901f208f43fa869702f2064440c82ef05da0f1c3ff860707ba1ba42f3855b00f2196c387825c878329a40818a3f083227e405683c114a50d4e1fb8f2f03da2d4a16dc04b2366181c41c88371e82042c5308b1108423f1c1228af503561c3c4f587ad152e0b6c009880c85b71c3c206835717b6004c510416b84be0982085c04b13c6159c4de841b0bd6181c41b8f41048a210c3fb883911024cc4085821d00aa0fe4398908f05f21fa436e836b02d5040e20c8850817327cc6498a4a8097012c39c8ac300962c44081864f01722e4c08084f3029a2a5a081c04b0e722b0c588811f1726040c16d83e114410b6e57a841d152e1a7c20182b5043631d406887870f1a3b9443a87e10f7a205c1b2835305b6131427b42f183a6076418741038096047c5c98737068a162c4f18b0b0b3214e42cf86e71e0e37dc17d8efa8097212402584f302062624143cacd221629e2081d1d3009613cc42480b902061fbc44092f908b625f2081c3cb10a5012e424811f1726040c05e8acd009629e49b0869f141a32ec2db87c68097212408f8b930206273c05e804b141a212408f8b930206273c1a28abd023e2e4c05e83bd10be03f2025c11f172617d420880e70b6e170411a882516f62d1409a804b0fde0f741788881050d040e08f8849020613b41f0811f17261dbc5018a2d142e0ef421b476f8ede0f2c5ad87f510320b74304859916311dbe54686db05ba1fd443c8a9e89db040c42486490edd040e4248419023e2e4c08183f926420b741e087c708721fd440c86090b322b9c0568a268207212420c811f17260fe41a289e913ba4c844dc821b05ba0f043e389d9197610e408180fd06a21fb47d284ed0fc237d417c8f0290f3166499245b58f5a3f1434f85b52201212643c84f3109121e608f887907c2223e54b8a2126c22c4243cc11f068a1df408f8b930a72167c37382dd23fe2032424c84913351dbe3b789e890eb086c57a8a9715be107415a8401224521761fa923e90a30c7459c482595721b6c556481f86361a723b7c9c516b626e2324c11f07c110de1fc843687c3178c2fa83e101c21e822dbc5f5073616dc07080d50c8604d412545b78bea0e6c0d08649026a190c2e041a1881e068411a40b9817213cc22c80b90b6e2b0c58889e3019e207c3b787bb0d99207e0a8866300fa209458545b789e62a5a05cc73909e60fc42db80bd1c72442c2798a0310a2271402a87f5147e206430485910b3202e454f45b7817a13cc40f80bd154a2bf44f48acd07f21b6c15a8fc10fda16dc3f08351034a2baa429c9410db625ca22cc459158521464e28f29151917067a383dd0b821e82424cac3108b2a5c8c88b10903f2a9451689a9112e2c423efcf8b1f3a1b0428f47d384ee097a3d4c3ff1c011db61fc879e821f0af408746e78be63e2c373876c8f4f253c4b6898f08a6264a3c0c94f0ea716644d1469d91021a72388c94f12da270c4c9406d84de33dc91d82ab00da197406d86168d3b45143d3436386c61a72373cf8b1e390d7e394928485371ea49a64099813201a2087c29b06be043c1f744cd9f8e2be21afc35f053a13320f8c1f11c8904ee6f98eff027635ca035c06b00de44fa329c5f30ca51a9e29f86a683ab130c75c402d83aa00b2353c7110dcd1956353908483cb07946aa8d6103f635a230bc26f22ea3d8a2c5c5f30b46120c36b86d925ea1b040b644f3a272007a237c5eb0fbe078a038d01b00e2162a174c2ef0caa0ba2234c5d51b8a008222ac02501da02fa1bdc2bf0ea5097633283632411007e12e864f003d097600f825d06c31ab439b8d0c84bb207c12e8361034a205453087871e8200bc0f18ac286c3207c12e801f0e6e0d842348a610f0e3d040f18ac306f30cbc86d436184ba0d845f3846f0d5d0d8640f825d14c2104456f85f32366278c805859f0bc62f9c21e837900f21bf4387845315e9097640f8b110a560f0400f881f04ba167c29c91e315be3e64588846926aa288457a878d0f161dcc40b87d310720d844f181c90c2e11543838f8b08661e021b0c35107fe167c0c183bb06f61cac27984f70b6a117430185991616120c263425d97ce21143c08707254e0d841ed825c908b178c2cf85390d561bd42af855b046211b47d29220906b12ec2578d769053166433548258906168c267481f8e72007a40aca2126aa2cb200fc3c1003d203e40281ea8def1bdc39246fb81561bea3bfc697081a3f8237dc679099d161637d877e80f314e42c2807920c51f7662f8c5d0f691e0601d82f4878300ec1e0475b882e295a385c7dd24651c1612f89fa8d131fbc291c32110a1122e20b80ac88e3167c97e859f0e161e02078c47501e21412234cb1115be188451041a98b4611a200fc5f3091614e42cf803b08e2007c26b85e10d5a11a493d802108ea11cc291880503520bd437890a2803f00bc00f899b14c22c4456183318a5602ba00fc01f08de0cc44ac896d135225744c789a30a4e181c2ebc83910861fdc0a24331805e0cc2237c02f0b3e17cc24185d725ea))) (q (q (ReplayFast.packedGroup 6 0x10ac208822111a20bac42780db021e0fbc1888129008d0ca6215832883bf10342b74079803e077c20588850026077c01985950bd21c4429586031072220489c840b0b2a17a4429807913860cdc8b588a090c706c41024711a272004c01985950bd2218c30241df80261c442959139018a077c5178a030bd21eb20efc03303be2a62414c73d1b511c46009895d13562a6441c877318ea25f44ae8a9910721dcc649898f0b2a0d0c38887ff884e1ad2388d0570e211da619b904280f301e442947458e8a1da2228c32d1edd092e125877902b10e5e36086d6803f007c009918b23a22c542ca860510722204990839686832f9c11e8191068201a4031915e8683046c049815c80f32324428401f8026007c03c88a9144101e68c5834108a22a6441c877300f111469b08a9286830ce458a8a9910e620e200fc013003e0d045bb8a2086832334517401f8026007c3ff8a9910721dcc649834100f2114456f43418e7a11941a088248fff2c54467873d068102e65308ac311922c5200fc0b910522a642ca8839003e1dcc44088c91926214c5308a53068a1ffa414c01b1602234c53640b990522a6441c8773110202e46498b4d119210545618ab30d6a2142414cb150676233a05cc77318ea20a451b8451017120a61a6873d067621b441444c18982147a228c34508a1236656188d591922982469cfc71e821512467d3611551233650689f9119310845a643b78fda0edc8ab47cf882e2bf20f7c3f70bd6106c0f786050f3e1f3c8dc48c587ea0fdc4fe48c3877a2fc245ec03b059922d615181589167040495b48b18e72278a457c32307ea2d3a456c52b0f5922a639e889a8d871ce451043a58e722a5a14ac3350d860a52121c29123320ec40d58243074922863d68a8c913f1cdc44dc33921b5224e440885281a70af406942e9867210a41108411057a039c7b282e90ed605b40aa915890f30ccc14880a9056121d6001810e872f3f1454b424d88520ce41108411057a039c1cb876b05d209320fdc73914c107be1fb81fb03de2d4c3c381f51015004e017801283f73cbc1fb81ef03f62d4a439c7731442324c7b7840d15bd01e603c8a2090d3048495a4829992631d451a4545880a1512412cc9318ea2a0a406cc9315b11ee67e28a028f0302a40b140af856a1a7c22d401380264aec057420999262f5c57581790411189e63a80d10f711826201869f18ea03443c3878d1dca1f843de911a860b0c145eb45a38e6e445a1c4c40512ae2cb40bc80c107124b3c17744cd8dfa1c8a241c52710510c4e293852b12ed02be0578acd015e27a42f9880d015e004c26689a90906271c1898a68899b004c40680af0e7a13cc07d89a9154a28b424191b501961dcc6e188390b464d7430444838b32012c58c40af890602bc29589890906189c16480af0a56217c380887f11123d0440c878105ba25b2241c013069a189c16480af0a4e2ddc39e848314ca279c2f593611f8a289c43f888908163d0440c916b099a18123c0c5eb0842091c1228605020206ac41244838906168c36c802b2689189e057852b101a13cc4be40af901a13cc057898910a2189c53c40af901a13cc057878100964644453478180961e02057c013101a13cc30488390ee602bc21388690c2a464449f40af8c1220e4440880d09e621cc057885290e72034434c4f30c12218e41c888110bf3f144be485b819e2672429cfc5147d21467e28a789093226c36a48258b224a3a409c599159520368c580128fff101c34e44cd8bd6166426647d3937a1664532477d8d56216a3b7ca17138626e23adc09102c11a1650b8c751519192651f8c7513f103165c1895d01a225f200fcabd1386291a009c0c50e72007c062801302161dbc3ad8a6907f217ac342850b15f9007e00f876f05ba1924380476f818a1ce4062801307f21d6c085876f0efa012c5168b1914d216642f591b90c0a1f3e0f688628efb012c58c8a690b3217ac3cf476f818a004c3ad91d30ede0ef457e476f802628b400f82dd0ede047c380476f818a004c1fc810b08721fbc3b9822d02f21d6c056801315d6159492c8547243a097a3adc01313d11c069ae8ac48cab135c32a445580c611520d3c411034d196620f86588a03065428046e78e7222da009c4e100250dfe1bf87ce85270cd41494271867e09c2325c73d0e01184e39388d28b17106c3ad457989e600ca192c429064900e632580388acb101443944ed87722e9a262c41b10d1116e20089d285b717b44094013818a1ce400f80c50096131422d83c70a4e17cc2b38a650bd60fe43428a230b3e004c8318a2703560b6c8dc44c58096007c062845b0a56149c5628acb0206047c54f8b93068a2be436d87ef0c261df4513445b8a4e279a1e3c4190836291a1e0c3f50f3d0d4e20c898885b70fe430981ef16a61e540fa8f2c8217106456640c59622007c459804b8b46042a00fc01f0e722b0c00f87390096278c53080c50b221664585810b8a7217cc241904d25ea131c236866504be3c92062c4210cd606ac0d785f30b3e418c3878af480f331d454b401f8096007c03c89cf148e106c2f5860710861fdc55c88371e823f1c41c8881159a2af455983570f5a48cc8c08a7880f32b0c00fc2db0832042c02580790bd64cc40578607020220dc41c88431e821dcc44087f71f8e09141e58ab90356) (ReplayFast.packedGroup 6 0xa0e1dd85d083db149c19d8343036206043ca8773110207b451386d70db21a5c14186b71a510a0e50892e904bb1ba469441ed8a4e0d0c20481ed0d6a0f6c1ee8415071107b66498ae70b520f920d3c33b081220dc41c8f410ee606044fc82830d6a0f6c18241819f8e4d1c5c540c980362c545178a6d06762c0420f81af0906255c58d818315da01e637c8d28808f040429587bf0c05001e0098007008e04cc2958033088e17a442187f700f203240c083bd114106061e183230db62a320bdc7b303020f0c94d83231519032603c8007008e004c09980330a56111c41c888105b603240148852819301e40038013008e04cc019852b088e210c3fb8839110240944284079800e011c0098133006614ac22388430fee0b6c03c80c902f607b409181a683db14ac22388430fee0b6c7cc858b1572294a0bdc133006614ac22388430fee05ec1de9025157905ee05e817a81934b5c03c8c31000e004c0238133006614ac16d844710861fdc064832900f1032652980b9878e2ae2023c079000e004c02380c9017217a42ca8605106e210c7a087f7137e07b41278a3f10ba295a0f6c5e90b2a181442187f7017a07b454683cb157902e65808aa9077a0fd405c8777160210e43f68f41172e160a126c5950f3d06061fa83f3150503260648181041a00cc4c981ed8bd216541de876c834f1b6c52b40c983021ecc0644181882a105c05e858b13260af4196811d01ce0c4445a80d2819303240bdc5e90b2a1db2064d3211355011e03c80070026011c064817b030217a42ca8605106e20e47a08881137e217c0d3885283030d5c4d58181034f047422b8623168216f42e481d1072a0bfa0c0c55914da2f3443c81ab09062c6a0bdc04702f617a42ca8605106e20e44218f4111021fdc4df810f030225f41e589888303188c1ab88091b5e1ba432e81110c5105ee05c8aa88193004c0038079008e03242f485950c0a20dc41c88431e8222043fb89bf02f606044c4802912d906060c08853023a18a20c0d317021d05ee20c83cb15722a0a087ca3f0796291a064c04713562aa457680c9262e1562064cb6f157102e60818ad0808f30c402340b381ce104487e826d046a188c2e1818f00c620c2023c0b30bd2165430288371e8226fc41c888101720ba44b6898f07e6011c39940b9816617a42ca860510861fdc990898f06a62ae2059c9ab017203240598aed020b039c19e826f1ec62cac15f82e301220a5c15440c98e9a156408e824c81734c5c00d40b387e60efc3cf8599003e2c6a03cc007002601e4099852b0066111c41c88430ee61fdc5ab80b901661b6c50b40b98266031407d8a0306460f2c6cb8335141902ce1c88133006614ac22388390ee62d5c16d89f90b2a17a41278a0d04ba041203cc007002601e405980b9145e285c50185e90b2a0ef420b83c081730fdc05c8a991072210c3b987f7247e1a1205cc7771602230c55440b38026001c03c80b30bd21654302883911021ee4003801300f202cc00383f70bd2165430288390ee608bc0648f2f030205ec63a88ef1926086c41b8f41137e192444083910e661a6434d84e51b1a14dc05c802914f102e62f485950c0a20e4440880910861fdc40c883708323ebc21c81f703da02e2059c8cf145d01e608780b3034e17a42ca8605106e210c7a087d50fee26fc15b807912ba27e45068a17057a10b408e832d077a105c0d9831125360a043eb407987ee181441c840d00f2105c05e8451132501e603c8604856f17a42ca8605106e1f5420c82b7078a0fdc50b83bd03660e7c14091fe856f181420c807990723efc18d8078834f02cc5178b01077a0fdc94d87ef11020a343ae873281671ecc05985e90b2a181441c8773034e105c4068a16834f181442187f715721e7c1fb8a1081671ddc059410f834e043a12ec3570722181441c888106ca0b2412e860510721dcc2068f2f02f2458a0d3c3570cbd043e1c88105021e17a42ca860510721dcc0be81a7065a20dc7a089bf05061b1455b428393f2324c52941a7931e324c4ae417d9566324c506410f81662b447cc8558820b106405985e90b2a181441b8839108620643b988810fee2ae4508890904360fdc797822f087210ec0bd818103ee07b406488090e661a6434d84e51b1a14dc05cc6ef10ca1d8410f8741079e11ec14282f900cd02ce57680ad145d02063af8d1080f322041fc880916861cca036c6e91011011e34b8046803f178c0738411068a0d02003c013003e01e4019859523a2266c295860310761e1441c88810ee620543008221152e001c0368af50316015c05c406d83660cfc67b806d00fa1ba4100872d02f21dfa02bc41104420d5c215920904fa069c8ff872709f1001e8e885950a56180454b84110442180c41d87851072220441b8f4115be0ffc39987310bc61a5c3748007057a0cbc427805715ea270c0d983bb14c24d34101842d161605e41f785a92559015e20888d101b60cbc42782bd05d610a4023810f14c218f418840078b2a47442958603107222041ff87330d32178c3988601152e104441d8785106e1f54421891b158602e41948af503660eec1a8841d073e0814101828300ae02040bc817d000e08f43a880c109a60adc08280b280530cd4148802700522dc433092b68e230d9c9754129808e1dac355816d02aa493a023c32f057a)) (q (ReplayFast.packedGroup 6 0x1dcc1b6822885d309948d242db8696029415842d996f62d141ee81bf038a0a94032915e82b301940ac42c78b5a467c0cc864d04250ade0529210855316b436f4283849e29ba12ed2b315dd096e3c98f7c84b30afc8af425384b2096c3f0424b8e96002a121cb45023e2df42a390eb1f59082634f82091f8908ee1a5878084133fb444341ed82361d6a0efc2b50c11069e214829102a64b520c3c1870b1a1f920d0c6ab0db1028620280a0831f45a44f7418784de3d8c30b85cd165502ce2db80b2819310641dc8351170203220c0c0d106d20ea20bec3b90cb105ce08f815e82cf3c6479184b11b0904a608a8024824727149b089b880330ffc00c411782ce061a085c31d08322cd2023c00702161ce45888013163e1cdc0239117022e13d4274817c822f26a420585950bd229a40d8811715d61094566824b08dd045e08b8d6f15f9045e20f84530cd61bf438085a90e45042e0238221000e004c08b8b1f15320fe441b883910863d0444087f7137e202491f8a690dd22bf4215810b081e0d5c040915b1e7a0e1c552837f07960c64566410b800e0fe491f8afd008e2bac1df8ab901c20f0c08589a902520c8c5524117800e2c4402380130e7a045c21384f509d215d40be41178e7a011c2058013000e2c7c53488c922ee2b32023c0470e72011c0038013145a0fe40f78b1f153220e442187730fee324c91f8a6915d62bf40ef8aa5079600a4566404782e6045c003804716221cdc232404782e6011c0038b11000e28b439b85950bd22bac3f3918b0e0216a494f909d024505ce08b800702e615f45884173808e2a6441c8773000e28b46498aea822f001c5348173008e045c39b80130036001c5888407084a09740c087950ee628b41048343069a2a948da89a882e7001c5348047022e001c5888a2d03621cdc2ca8aeb19261edc1418787159a2bf47a08337193645dc08083d516e1045e0238007153228b441c877319262bac53488c916221094566404780262c7c003c0070e72011a088c3bf07e610d2064c3f50832094a062c2cd0b521c72023c0c51862004c02380c5019222348e88007022200cc2ca8737074a2b7c32783fb0a56033c30188390f761a7c500818e8223044402380c501922234003801315be0e942cd8af506a20eec0d985950bc6045c2938b0b0b52093c5bd8c4315860f4420a92eb087a1e0c7ab4117874a2bd41a883fb0e2e178c57a900b04760c3c060811702e6093c56141738d3e107415a82d906361d6a088c013000e011c06280c9111a166c2ca91d1074a2b7c1fd81110c9e14ac067860310721eec014869f031d044698b80c881c3188c314811102e6161c03483d301c20c3c162914682fb102c21385e31436449c4358248819303146188047018a0324009801b000e05f4019864f0b2a0e940fd852b036222ec301866b106e107c7a08ac315ea326c08092b482fb011c06280c90026001c2cd817d0e6e0e940fd8adf043a2bd420f8f7d06a21e54975889b158505f60098007008e0314064859b0b2a006c1d281fb0362178c1a581a10c0619ac0be8837107210542108f41104622045618c6104860a4437486fd206e0ac42bd8c0b18c6158a0d0c7370a4e1b640158b0b03421ac20bec1b10b2a180c335883708423d0456188b319350326009800702fa102c00d8737034e07b48c580c9049701e438041a78026001c0be840b00361cdc0f685a3019214ac38087a70b521332064c0c90b2a1cdc301883710723d043dd91770302069c3668a468193165451f897d01922a320f6c40b0e6e35ba0d3c96d262626220bec5a3006503160238007002607b406291d1074a28842cd80d10802165411787731072180c29380d10e6e092c58540c5884e001c0098b77006617a42ca817d0d76031407d81a712ba285c508852b077637020bec73702fa09762038d6e82fb031439b825d12ba280c295860310721dcc3dd80290d9a05f212ec8250ee620e4301852b0e0225f4125c69f04ba3b920f6c047000e004c0f6824a84fb054c38f424b8e6e0e94510859b03f6101463a87871e822e2c1e484210d3e189c561831b21b507b695d8006834316a494f418f958611648cd41238692015e12f86d6808f011c003873700264aec8e8859b031e068456f812300ae0cfc8ff8cf70cee1b5a0d0c5950e6e4c84327852b0c0620ec3c2832915ea06cc1dd934d040a2c2c03e833f0b521b5c2678517058d04a61978128831f004c00392bb0b364744510818f15be1be42ca81a10a4e2c2c2d487370e490686510860310721dcc5eb817910e1063e20285950e6e324c3f387910a4e14ac4458b0b0c9e0d1436c869704ba1cd2059c41101ce0d1405981a1046a30ec0c785bd0c86092a094c42b0822088c15e812881031034111842b06ae456c79e8387241209f41bf81530101069e2ca81a70a56264c4c781b30505069e2ca85e90c061f9c41c84051a4a263a064c1b1083e14ac33540478026001c00d87370bf203240d3859503da07ec154841508422b0c15e832f233a1b144cd8047062d0aa60d88595090619ac585852b003e193a0f6c0070e6e403a0d3cb15222e00d2064c73706f21cdc06481a7144207ec56181b108421edc2418adf00f22c2a0d3c59500361cdc1a1833b034e078430181ed13f2295c0d986d70db21b0435582f50506294c35b835b1905) (q (ReplayFast.packedGroup 6 0xafc16c41938b22064c4e683990b2627220c9c5910b2a16641cc8ac682eb4d8c0c9817521450b6616c811f24ea1af435b85f7209210ac1ab8379071a07440eb80e505de1c8438f84c300090bbe0b791dd02a50b664e78abd049a2b42160c6c109ae184c12f807708e649ea15fc0170446047c5ba873900421ed213dc09b02c5076e1fa831d23e104364f48b5b1389017639c805c816703ac356864680bb017400b80b3081a2dec16c83db033609ec1c240b380ba106400b82ef021a011c05989b8821b3ce44dc810d145e2a64126883907d2285a086cf3903b6285c1de8cbb0d2e4964075840d068a322c3be82c1057e199402f84610cea0432177c05d002e0d1413781870df245d2128c3f70bba23042758fc0821b17d420682ef021a0f7412881350b1e15043214461868a36d20e2d31f023e17dc5a281bf038a118202ec739002e0c1402e4461a0920394848846121d5017600b805d081e2cdc02389c5008e042c4f4405d802e01742548047136a042c4d744a9823e49d450186c107961fd440c89b9153228bc0ed9259062f097c1a582770b7108fe1cc89c080bb04cc1fc811f00ba08fc02389c4847f04cc1fc811f00ba1064111823f0636271408f927507f212a45548a99049a20e4546888108560d5c38185e106f2245c36481d1062d12a608f8b7500420a3a11fc43b0fde1fd43b98819266603044e28a990f5e2aa202ec419047e0c7415a8b5b079618d43f687ef0f821dcc9998031018e12a402e86b324ea12c602389e884af15a43f1405d860e0c2412b805c8953086c0b487e0875b20fc97c42e791963efc1fa895281eb325c56083ac817b0ad422d40178952005c5598739131203d4173808b0af2010e05e840d141a010c18d869d107233ec1d78aca80870fe42f48e391f7e22dc0218acd0b22164c37486971dea2b2a07ac739131212c401985e9050e29e46f18a0d238e45042c9869701ea2b2a258c1db0aee02f453c8897141912a62548579096214144c745078e124aa2282c739064217a420c83f910fa22dc0218fbf0a5a14ac37486970b222bac77a8ae68963005c25884a889f320e440f8fbe89a70e644d144b184de488a254c4a9131e12a4218864f002e2e3c218935312fa040c4d4841900861a5c1fc843b0fde1dcc372895c895312a439c84b1002e18e4575810b150512c62188e010a461fbc3b98a11236a2a0a254c0170e7212a45c7832108320fe429187ef0ee61eec2588a031c722a92258d1b50d9a28b2254c3210832378c1fc85230fde1fd43b988190dc600cc2418f371e5e0ebc0bc9039153d120e43e819f0df23bb42968a2687d30fa404041bd83ba12a484890490d5206f200bc0170906273c4a784190e720c8481287ef0fea220440c89d907f21ce42fc81db006a17a443e86050a5a14ac2c889e709ba27a2241c4831312120c00b8ab30e7217e40ed8035153220e43b9888110121ba40408a79236a14445064483802e120c4c784190e720fe42fc81db006a17a454c859510723efc440831d10121ba4040897c89071ce42fc90250fea206454c91d30069005e00b89dd017a005c2418abd07f21ce425885e91532165441c8fbf11020c8418e92f910121d744b944b1808e17e401a89930e720c8481280430fde1fd434b877310322a642bc8a8d0962264a126c5e9082e0fe439c83bd0499005e2418017139e105c39c85f9008e0ef436d8cbb0fde1fd434b877310322a6401a8a990af229e44c484b189a613e200bc417090612c439c894f0642409437380430fde1ba434b87730f762d2c4e291b51372253c1908017138a15e479c887d0a5627a200bc5f7129e0c841fc87390bf2464415a89e909ae46fc2f290d50182037416a826504ea005c09584a90a3a00d4243887d0a0714b44f344b18e7217e402386db0fea206454c80350af212c44be81a9153e229c5a844b18bf21ce436d87f510322a6401a87ef0ee6011c25884f912ba17842b244f9a36a13a60d48a2709cb16645a844d3a37e0e6c25444b18bf21ce436d87f510322a6401a839b008e46fc1de841719761a5c254c5e50bea135c0ee90d50b9e1472241cad90f8e105c1fc873919764a6c3f787f50ee6206425885790952120c538897f236a2812241c73907f24a6c3fa8819096215e4541873907f24a6c3fa8819096227642fc80350026105c65d85e1090512a639c84b10af212a455944b195322762254c7390bf227640238a990bca00d454184838d2e1ce418e898f0352435457380c10b32020c296877485f708740d782f704820bec17c87c488df1ab41bf446ba5823b6a229c41b110511461bf816f0e3d095610c82550e49111e34f80d120823f121f2c5a116510b5e1ff888105ad0f3e2828fb508e6155a04ec3c5013905de1e98176878b0f1441a8166878b12a425a84b71af50f066c28c3f094635f204ec9831b05024e04e809300490436071908080bb01743a2810c872b295402f438984be1b521c3c3390d8a24821bfc34b0db106361ae818d228d0c5e072831686a710ac311824906a6057a1bcc11f04910db60908c4e86d3029410b435383a203920d3c1a700bd0c9e08e8b930bee2ed426b852103ae074482480e521d61a8c7cf846b064d0d0623a850286332b4c0648b02862f1414283847509b60092188c79b20750c3e1b892ea860b0d2c05280b68453) (ReplayFast.packedGroup 6 0x27e44b691b5147d02fe161811309b6036405f40e5812605840b1811901c9111e2448032888b17cc26b880e88831ce45854035806a180a1a0d299107109a602389c5008e1eb44f4426189423c820fccff504d10106020908c837b0d94127810fa312043a08dc9e9071a26e208bc5e109ae046c08a80e506820092087c1bd0e7206f4087828703f21be413083570a22320c08b4261800e0a1c08781bd03f21a0c1308c3113ba0fae2068f7d129e26e43ca83450d390986143810f037a07e461881179156271408b89b883f3043c00b89bc837b278c087c007050e005c0878739008e043c130842117161e543b981f90d5a41dc0de41f98842011c39b8b8b0f2a1dcc0de8b2d01820e948da899b0bc2435434b834b0dae057c0fc8519058109860fd810f919223540238a991072210c44087f7021e1ab4385410f821e23520d2d2590dae097c35486d88253135c2f990cb13f61234039c07721a9001e8c4800680c70dfc1cb8076800f0a1c031807300662c5409480070a26040c5544007800e27b2094c06300e62c7a08bc73907ee17ac20c83cb076e1fbc7a08773022e3cb2039c063050e005c09487390252110403982610026069419882e992fa4d4c59d407380e6098622384f280e7004c0398a3f26c227e2039c07309e629047d788930fdd04a622080130b4a49648d981290e6e07ec37b82e900e6111c5108421074a31d43c3825f1e822dfc13042e989e6193c45d83a482531104094833105d20fac22284478a26004a222ca2126c22a5a174c331002601cc4cd4129802604a403989f305d2144c51b42e9880a0ad4174844688832c4439c8b11002629a40d284450bd6004c03983f9088106962d281a488b7029442a42e7884217ac9a982e6888b17ac27988c508832d644d443eb89e625549b0897482cb10142f588ed237218147c0805a825313cc995896680c70a1c03180b3162a1ce458a803309ae1be42f0844302ca1644415817508822db41f585d30582146c84880750251110651781ef13d906ee3b98881165a4ac444a4165884217ac44c831d145e110455440b389ae17cc92c85390b3e178401d858500ee017c12f884080d7059436b405d8be601741f6865280c7005c0fd8287002e018c0198a5d083202cc7d788c10fde1a5c3b9807f0dca27da031d2590df2167c415817500c617cc02e81bb007601dc2e24063881a15e43568c8b01d60d14031875700d6058a059c31d016628ea1cdcfd31e5906960d28b6a83771be427785390b3e17842ad802108ba06ea143c04315650696053873e808746240214193880e069489b404383260fa41438ac30736144c206844508b6010c1ab9136808715e4021898088b715e41c88043131111162888579032e44ec55e81b9131219fc566444187f2103427c85ae850f064c00b839b0b5a3ecc1168ac3087e00cc0cf86f90b5a19a43d292230cb62db420d89890c760a1c1f884830442414c3098704887f16b40cf86e31e562daa1cdc017148d0b6e7d9822d85b6029480991ec80e716940394117848e016e02d8117045909d6191904a83272acc0c992bb073506961ed84408327273c00b839b008e291c0d2843f04ea16540c98a08887f069452380470e7a101c7bf86f3169a105422241a5948e011c0d2843f0b32116a21fc1a504eb17ac302843f04e9116e50684fd159510fe41c84070ade28321cdc39b07d31ce4561439b939e005c6188a47158607bc506427593862af2131c69700fd09260dc8382806b3e048da4017806a005c2be8ab2802f00d400b8ac282b703842978191049249540ad40238562008c76b41718bee102c40e817124f900d600b803523122b7a11fc2ab00464c1a07ac3d51dbd02be06083ce8117184c32a4035806a0c1401a80af002e00d407a808a83371cdc333408b8116266c54b845908020ad48da80cb0f1a1ef416a8265244503d6206819f24321be489b920523e60f6c1ad82628117022c057c427230e19040cd843f013e1c6a045c0af1442378c045864f16220e9415a831f24ee1ba407a40af9442378c0458845133500d600b80af006a2ddc4f180470886288201ac0af002e00d439b8465002e02bc0decc31144100d62be803513c504ae0ee9274806b011c2be85f9144246fc095803524b20e6c2fa81bc8257266c79c8a991072220454b8459056a100c1be87330dd21a5c41e881110721eec2f291bf0bee135c8b990d508ba030406e82d504ca09d4095851d08f2121c25e8b0a815f02bc00b823f008e0b62177c6970fc90b665bb89e2847f0afc057c017047e0b64023894f0e6e011c4f489e3084e1ffc7d189c5063602ba05ec31f01790b6617782d8875b020c296815085df1cdc1b082ef056a0c7c22d869706f317dc11182c10da10bbe2be83a4847f005c11f80470026253c4f489e313da14ac21385e9238a1ad44e240818df2020211fc2ef075a00cc202823f170a20e43b98881165a4ac4399423f8b2216542c9823f0d5a17dc11182c1073203c41bc9090875b00cc029c4010bc20e345c288390ee622044bc87330182014a1c6c5910b2a164c1cc89e686f300842e542ef844617dc02e42d98afa266a02ec7b5058211a200bc017060a017416c804713b10b6600b82bf8bee047c8488223058107163b988810759017602e8017038a0c1402389ce838b005c0e2805d002e))))) (q (q (q (ReplayFast.packedGroup 6 0x4d8452d419f9616067c58a42078b8e174c17041cb8396085205dc20701750846053834f1816469208cc3b90231081e42491a48327030405dc0a506960572007c00f060a00cc04fc5a10a72072425391cd024a02ec108809f04d5055e2d681990bc621bc2ae86f50e8d003e0ab8193060a467c397823907a61b1c1ec83d10bc6081c007803d05c9064e31c8157860a055c0c9822d04ef25f42958aa4845b08b40c9830502ae03ec13b80cb0a560a544148b10852b3cdc44b8acd236e1f3a13bc30502ae08b402189a9131e46244cd8c7516b61dcc4c487ef236e0c0c4c9422d83260c140ab81bf92ba14ac5164193837e064c0ab85e9060a010c4be8aa51506079e1ef8606837f280c0c9c5e9032647140ab83050c0e20e43b98c751351064e0ab85e9032622b45164193860a25720abc193037e079c0ab852d03b646241fe879d151e21840dd868914e5055e0f381570bd2181c41c90430e7a0cdc74b92a3002d055e0f385e90326181c41c88810ee620dc10d81bf0bc2138402185ad0f522cb406188950e620284322853502ad079e50181bfa312064c0df81db0a5a0c140f3822d046f1e74585422da36a1e343de80cb07f6225c3bd832307920b541b983750619079e1118a270bee135c30982c10a3608dc00641db90c2005a0dfc1930bd2471451083230bd2471443e8417020600a450b4193a3120c140218192833f09dc1d7400d8b5600320c9c5e112ba263c2d68193033b0ebc26941938b5a20e40c980a11326171c7a6419390861fdc181899a830f171c7a34177833a11d41ce408f8832023a0baca1315d9023e18e88ca811b00440ca808f011900de97d8037037e1d541524037885a18cc3698189006e171c0bb41038832283206cd1d3006502fe0e3836880b70d6404b404381b24624081805b06ca00d405f8007002e010c0ba859105b505d62f481750c0903661b280bf002e016c8c48103006a001c2f48567008603640ba86050b22164c911851120a62ec413280c10a76076c7d98a590df61c4a0bac8430fee0f2c53040d986ca02fc00b805b000e00d406c8593033e3e1453240d98bd2181441c877301b1040e02d8365017e005c51f405b80b60d945c7803480b7061c1b280bf00861084003803503d2064c116805b0b22164c0ba81e7063a040c46088b7144e113451641e786ca00d414a8a1882eb0d9405f80070b26010c21085e9006a07a4202936102ea439c37481e706ca00d4588913316150a5637c80a7000a1c9202dc5e90c0a210c3fb83cb144217a430288390ee620dc210805b237108b60c9818706ca02fc0218421006a001c2f4822d0b22164c0cf82131f0a06ac1228f4116160edc513422d938e0b9c4cd41e787961e240f3418786ca02fc0218035000e17a416185910b26061c1fc8b59033e0b6c0de418786ca02fc00382c30b26061c116829500690b0e0c3822d06ca02fc0218421006a001c2f489c711da181408088390ee62a5c1fc8fbf05ce0c6c501845b165908b61ab8365006a101c89b418786ca02fc00385e9008600d40c98a9707f22d640cf85ad1f66061c2c9822d037b3e144bb418786ca02fc00385e90ace18140de818683270d940c9803480b7101402d41db87961f240ed4277837620e20bac87f11123d0479a817483cf106c2f583b700b6202a0bac24500b73d0410e824704a6016a05fc365006a488c13b85ad0df2067c127843f05263e141098b6b02ea428c0f3853b017d0a5673d8a8e84b7266c4568b1082270cd490e829505be0554089831507b60a8c1c241f9832e103c1108357085207e48ad41bd88360d9401a85eb106e20e47a08773048a437c79741878bd6181441b8a2f0ffa285a0abc7e30d1a1a8426a88568247216c9a58a38823306e42624113866a113a01ac10f006a039408980091161044e01a8365021e02cc1968fd7186202cc01a8365021e06f415e840d1916004c196813301ca26f408983eb030e26da089c0e513b902ce08980e50165044e01a8365021e2244618803506ca043c00480e5037a26f408c89b10226251208cc0e5006a0d9408781bd0af200244de83eb1372044e31d89e281cb011c01a8365021e0af4029c6ad0fc900d60298035008e02ce1b2810f084a22c2029c035008e014c288812313d1014e01a8047037a014c4de84b1138a277412d8fc480a7004c4f6403586ca043c01a84251162014c01a84e1186202cc08d89ec817f05541ab832502ae01dc16f8ede80f30404627405386ca043c212803511620d9408781bd084a00d461889bd13c622ac4dc841b02c900d61b2810f00a600d42ca8599084a11042778743015200ca01acc3100a61ce41b2810f084a014c39b80bf0bd602cc37c81bd0d860e940728079088200d4228864e806b14b401a40e58b3606c439b81e11c4216a42208af5083e19ac296889b0c9d02fe0de8365021e10940fd80539862044c02985990b2a16441b2810f01ca07bc37c8175016600cc05f8a2481cb16540de8a6d09de1f4a05fc0bf06720392089cc310226014c2ca859914422c5427e8b0a80a70d9408780530bd604640f7841b0b5e270c99391b9108604040d587f70586371c94882e316c22a343d8844313250b0e50b83571799046661880530bd6044c302883903762882029cc31037a0d9408789f9147e00bc0298a6c82270d94212810e81b3) (ReplayFast.packedGroup 6 0x3406a800d00da0174007804301623f143d6887f0a4e3d041088b0714b23df41638af0816317a42f58a5c80db0174008800f14b601b42f5825a80db0714006405d82ee048c2f5805d00220fe45528207016200cc2d281c100da181c29583130fa225ca036c177016200cc0068839110201b48fd41c1883617ac1dc8303098a1fb43fa81ab1e822064123860702024a3c18940b180ba048c0bb80110bd602c413b86068163010c1fc81230bd601740088aa5040e106c10e800d106e20e44218f4111021fdc1238b53087606642d6880925f21ba41b5837706ea1a642b087e9181602c417c82bb1c2a385c42585930d0d05de104800d02ee06641544177801a01740918177040e17ac0e08a9b0a4e181c42187f7058e0c0c54441c1801a0174091820707f2106c2f58119033216b416381c10b262a12103c043150505de02183f9024617ac02e8011001a29fc5508119058e2a1a091c22d00bb017410a8123115e17ac0bb405d842a048c02e800f040e2dbc1e58303046e073c38791992216258211bd10b12c9081e0078043040d048e006805d23f61ba410a8043001e0044534841b15d622dc1578323024619cc4c8421580ba0826008800d01ab06642d08c9f2126012406a86af0386118a103d10b12c507160cc82b682470c8c4c2405d80ba003c0068011026600cc09187b10fda3d0479681ab0fea20645aa83f506462d3c0cc8b1901564afa091d10b14d10176007801b00ba048c0bbc41b0022010c4d4898f05d21a7c3d68cbb061a1c0202ec00d033200442d6805d02ee071458f417780ba003c00682c70332006c00880430b5a05dc0e2cfc510fe3d041cd41c19fa646e20bbc3f515fa0464575405d801a004400781992126030411c83d507a229a4104919d148d004602e8a97001e0034008805d2366266c0bb83ab161614b430341779072220441b8f41133646cc2f28a6112920df456186e9033216b42af856102ee14ec239815506a901760e281c1001a066402e85e507f208b42f58b59075617ac2d684e71012181c374852d0abe05dc0de8a72838b210c3fb8839110220dc0e0805d001e28fc1fc873125f21a5c7a085eb0836091c02183f9087604fc18d8b5303c600342f29173181639441ba90e1050d070602e801112f9017602e85eb083607043d887ed1e82091c08083f516b20c8c00881c5006601542968b750be64a4c56541c580ba17ac20d81c10f621fb47a0824702021fbc44083f516b20c8c00685e5033216b443e86e70a5a1ba426e839d0abe19a40108acb08e6081a0e0c05d083617ac1fa8011001a0884021898f09120eac01989a30b26412c3cf91b9264e0c6c9a983b90356040495b899280bb0034110848903820714008800d001e00cc00d805d0a5a0eac53241c1801e07020e2c011024506f6362835480bb0c8c1fa800f0086181c7e0883910860f1c0cc83ab0b5a22043fb8a650e620f0c2c986e906ea0cd4235401197360036006888f001a004402e879d033d05162108ac280232884006c237042a05142f5800d0202106c1238f410fda1e543b98f2f02f220dc31d8011008625c4181897307ca07140de4237828a08542f5800d0202106c1238f41076d05160078011042a051407d82371472257c06682a4846f003c10a8011028a03ec14a87730fde09ac5208236852b46d44a8426b866a09ac0658670828b004410a83f7001e051414a895f14660b6c29142958022003c0a28a41042a0b6c11bc3c722ad05160078a3f0022085400781450fde1fd43b988191e5e4ccc8da8179018208dc3028591254a00844b48653038b0ebc0194145801e004410a800d0202010c0a281c5024e0a544b6858b0a5a4074532429586060fdc44b843b12ca0c6c148861f056107160e288390c0e08de02e801a838b1dcc8da896c828b258c56a8323082e21ec524852d203a2932008c215001a00442f581010836091c3ca93271e821fb40e28145008602942c891a518160d3c1e28a7c838b106c1fb81c508750046008822d801e28fa008c00f042a00440068121045a0f1c10d8237063a0f2c31a87ef061e1b9a11bd361148508b60218a35149e2d6c1434011801a135c02185e1022e004453591a48383010c529418d8382063210ac00d0202085414a85eb0836091c7a087ed14061ec44ae4215801a0a542f581010836091c7a087ed0242280c1e58a0c801b003c0218b3f001a08b411b8215146e25d45488a7b0bd6079e29581e6842b003c59f800d045a08dc07d82150bd60b0c06591c51b121d640558d4e85874d844cb4237801a2a5c007800d236608b416191c50a5a08da161cb3f001a266a116ca21001b0034116863b001e28fc44b83c7256a162a116cb3f12fa2cfc17082c30bd60034116860700860b8c20d82e713521c049a98bf1061b407427842e788364c644d442e3a6c22632170c2c3001a2cfc021898f05c24d4c36287db236226ac0be899285c3106c16fc3f708760b6e0dd87ee85872cfc091426ba6c225aa091c00f12d9003659f800f001a09ac07d812314060fd41918b4f1459048e4fa8123054b14ac6cf400d94060a5459f826b0f621fb47a08f2d0bd60fd45ac83230836010c5998fbf0a5a28445068a270fb600cc0448573142e00040b7800c852b003c4fc426b967e2572116c83710723d043b98f2d1e5e06ac0bc87cc842b)) (q (ReplayFast.packedGroup 6 0x1dc43c380cd04360dbc0a8810100fa473c267834f15ea12147c5845d08da4b6c17a84f706021bc43958efc817b4aec361803b0d5a001c2bc92bb02e638ac02c80c108820844308403ba5760fa495d83a5017a4aec0a688b102e60c7c0ab81fb008e0884003873702b6110429680830bee0b0430990910da201dc080803b029e00cc3b8883d041d056e3a184670b520c2c263806f0a2a3f2428492a482af0ad418f8156829b1ce40a6408da39a186c0e4808c829b0ad40b9831f07f64aec0ad8b110a56033c45d814d0d3e298408091cf056e477c57a415ba57602f40ad863914c1056e15a8173063e4aec0abc737043a05140f1815b0f2a1acc16b86970da102f695d817304b6055c05e8a971406271420c84fe817b4aec0ab817304b60ad405e804713d2278c4dc8419030102f695d86c302e64aec8da80bd0f0e3d040f186970e6e0de40fd415782e64aec12d8365074a1ea436182b5236a032c05e87870f1a1a5c7a087710f7a078c16a81fb04ca055c36687391621055e95d81730e6e1b4435e81570a5a11042d98e0f0156133c391828909a1055e2fb815702a2040403e91cf26b24122108cf81041f17a429685930c05081e15a92da83b7088c2f0835f007614e42cf8471059a20ba0e2c25f0da1064e0b7872282e7001c95d864e82c7178c985415b83c6041c210831082af3cc4308411d856a4aaa086c32f1ee5001e2d1800680d7070c8c78024800f227c003406382421f6a003c73902ae043408e873700c6001c0358013116203ac36183ff19261e44445834b0e05055e08e873700c6001c086806b002611bc11080e90bca0d2c228837f0dae08fc107872709ae17cc7dd8f9e823b2b0c031800701d601ac08e82b70e6e0434009846f11622bd41d286c307fe0d4415a821b0f1e324a08ec2b70e6e018c003810d00d6004c23788b101d62bd41d2815703f60874133811d0f29055e086806b010a004a035c737021a483c035410d80c6166a035c73700d502ee18e845280c7168c0318035017603ae39c8ade8177018c4588047092603ac36180631162011c2b382bf014e07ec0a288a2814f1b141c381211299018e39c80a70e6e16b41a5909d00c5029e39b8b11118e1cdc08683450176164c22080a70dae4a0c0158675059a383a05dc0eb0d860c140fd8adf021a0d141ff85e901760d140a281570a4e058c22041578c0620dc41c8f410ee6091c11781010325043607586c30bd20e9463a87731072055c2c9810c82af180c293810d84221102044cf7d037208741f9808907720d44103406b814a0d2c0358b3e81d71ce444f81c5021e04347bf8adf0e6e11bc1d288b10b2a17a42b380eb03f605140d88b8b0f2a01fc34b8881028a087456192e925d60dc41b58806823b2b0c9868af4821b0714023918b1161042e0ab919e82070164513403d807a040c08680e500f2042c7bf811d15bd042e01e8103021a16542f48605107222043b988371e82039403c8567023a2b7c5088a53069a1cf42028b2d21ce225464d846f01821ba434b8101150622940ae82d3021504762ca85e90c0a20dc7a080e5137e294a086c0790206076a085cc0b0465040e1ff803d0b2a01e42f4860510722204399869700fe040a05cc5950bd2181442187f701722362081c3ff007a16542f486051072220439986970206023c39e837e811f108c047410396ee00f42ca85e90c0a210c3fb842300f221845108103157103ae59b83d10e9e03a40ad408f944222fc4fc403da3160a5401a89d9052a278c01e8295006a17a403c83f3011e03ac4de811913ba1a4419c8291055608fc6058ab481d70a5403c83c7139e02c679c89c5063a098c460408f807a01e42f48295137a26e41c682a8807b043414a803500f2159c0478339023a115c0b0815f06a616f42e4803d018203ac4e289b914d608cc05885810fde0b3c4f187c70785023e1a580790bd20a54085817313c6273c4dc838d011d05ce14a89c48217042c03c410d810a01e2085c0eb02e501e68c58259052a00d4121804700f227a44e789e313b2042c13b89c50a4e007c4f3407984860a540a280350bd6004c02389e913da273c4f189b913b204342eb8545068a0ebc7a089e700f2091a121d18b05860aec1a5824285770aec161c295008e26f215dc34b052a00d4023811f16f64c5c0af84150182278c4dc87c701f9096614a801302420e1c362851f04b23042121c2950026047c5a28b7b016e4c5c1e88779087a313c12141658836164c1d785d702c902ee09086c501750ade561841d15e90abe1fe88392592210a0b1c0a7108e058c08080c1048e421c30842a98bae16ba05dd1a504de02ea152c6ad26390a5600680d7068a02940f682e484ef106c2f5821d07e64cc4599860705f220e4421876511021fdc919836b16a509ae19690d884b70fc422c41c18bee070212cc33306d908de2c883c4828b106c0a2422d8bd643fa069c32d01a508561438ab084130b2400640e583d20392087c365021d00d61b28034800f0d9400340d781ae0962023c1e9008d081e20e82f68383088c2e541778f46439a091c52b23862c9206aca2d06622832058c4010ee622044bc82d10e6501b68d08045167d017629591c2801b462400640118bd60d04302400d80ba2a5c02e800f00da0034008852b133500463d685b50bd6033c4b3400d8022) (ReplayFast.packedGroup 6 0x11c0f48223000e2ddc24486f308462572033c069000a005c01d8047057e019a034c0050076011c0b88005002e0ffc01d80470446001c04284891e72266c0199353104d019e003895d0e2a266a01dc0050446001c033803b016200ec0338069137202ac05c894f000e17a406a89c5071a471a06ac03b015600147b589e281730b6400240b1891227b2055c0670076001400b800700d226e42f08419055e02ac4f6838d170902ae002801707fe0d9400385390aca167c3f791e30f8e10e201dc005000e00347b58007052a00342bc85e900ce001400b83ff00d202ac20c80b10a460c8401d87ef118214b434b81028163001c14a800d0af2257415785ad033902ae0038295001a13cc033806914421ab40038059033d019e002801707fe01a400380790126022401982090bd202c402e84190156148c190803b0fda1fbc3fb88c10dce3efc29581bf0ee61bac376892b043618d4596818502fe0dc4061814302721f8415c86a110ae1d043b084d5050a11ec2dd856b00cd02ae002801700d2001c03c8093006617a404480b100ba106400689a912ba0abc12883af0636268c05588df056209cc2428487053e3e2c17a81c711ad02c600280071ed6003202ec00700f201744cd4089800e01e404989b913d2253c0a881e680bb001c03c8a2126aa2c4402e861080d3001400b8223000e0ffc0448069016202e401e852f07c227b205cc419000e253c29183210fea230440c869709120164019820f13cd02c60b889e280d300140448017000e01e404989e9129e0544295803b04d213d44f1403b800e10641c940058076001c0028295021e294c4de8079012e29b421180b91efe27e201dc0b1050e001c0028079052a273c1ff803b141a03540c18ad1002213f4409403b8162001c1438005052a273c2f580790076051456180b9077e1db4568859900d22b2a08bc097136d02c62108007000a0a54087803d0162045c00381ef007a01e40988aed15be1cf43ee4117800e01e414a89ed0bc213f401084d70be60a3c40281168163001c0028421052a043c0588007007a01e403f8177812e28ba03fc00700f2088401d807f09121a5c57680f9162902c62108007052a26e400382950076278c05880788263001c03c84050bd6324c0c187870f2200447a0888b0b22166412384dd020200841478b1a812f122411283ed022e0a3a034c0e900d100160028a472312025a08dc00712da26f452980471926108c3b98a6d107213f42728a64812f046c0028097021e001c4de8a5314c20f1c0564097812e00144fc411b800e00342bc85e9012e00144b689f9024629a408d864b14c1046e2f48007024629a41e383210dce21f431a86e90a5a05e483f8a64812f025c1108005000e046c08789bd14a6011c11a8a3f063e111c00383ff008e2a6441c883d11021dc40ad873314ca1a5c49e83ac8237025c0028007001a15e40758c1b14d2298429583c7064221f204bc00512d902260038186800b001404b808901aa00cc0498579000e122408d8c5d0d92171206ac287000e283421189ce81130224002809701a9046e24484d71bfa2e7c1138075026103560f18f41106e1e5400382110bc203540198539138e07ec2c880a081ab001c19889c71192046a044c989000a025c08780070422253c4ae8089131e0ffc0c18033002213f43a94097800a025c06a8007001a17ac506822f0246192c56640d5812e001c0068579000a001c0f18f41106e2d543ca800d01aa1ab4081c1bb020503560f187951102001c19880d5046605dc58c41658d5a016204bc989000a001c006857912ba16b404b89a90d5a001c0dd805910720ebc4d1409783d2001c00685790842257444e85eb0a8a3d041228f7d0356264c19d899b042e059405589a2800b001c1108005012e08ac1438007139e16540d888bf23722b0c20a8614846b3ce40234097800e00342bc89890b5a306c0a280eb000e00345f38199050e17ac5618acd09ce0ffc2958809023219b43748abd020219a40c6805b08a9001611080070456001c002800d012e078c7a0883716aa001c108815b1192279a04bc005000e0034044c0071192253a002c00518363ce410840059e720844119800480b702540e540058822058c06d899b0112263c89b8667000a016c5b540898822058c06d85ad0332001c13b80890e02264c0c680ed012e072a119c00706621a0c588422f800e283431d8ac2845700cc24480928253135c2f9846925ee04a2108c007008e27a44e78331129d07ee00389b909d228ba0e4c1a9144d066e20b82ae830f3e5c0064181800e005400640eb800e3ce400640699f92136c0344093800e004c279800c80d34a342ce84670616024c2648068816715e4006403b800e3dfc03c4007800e4aec01d80eb033602ca0b9c59510c500560c081890a0205cc00a80ec83031f2c11583db082208d4156843c82e717dc0ca81890a0207742e04157847216b40cc8639233e0f4410c8f2b20b6061c08541518bd227b20a6c5950536083a01dca3d007502f62cf87250e46427437a828b02aa112a01dd2bb07d202f495d88b100760d8402340bd8e7202f47cb803a817b4aec003803b0af217a40b986c307fe02f4588852b0c421e1c3b98f411072078c107860303f611042c88737029a0c6c055827305621c8c84e867b05e90536310878d102e))) (q (q (ReplayFast.packedGroup 6 0x15402ec02f00650156003838c8053004c01d89b90b2a16640e480328037001c00680051f1a0154014801b0022003c2c98005000e003402e8b0b0c763e64532405d800e1e7202ac029003600440078593000e1e744d140298036003c2f48007001a00ec002802900aa3e3402e4055801e17a40038123001a001431d8f9914d100a6007801b000e00340028f8d000e17a44d485451e8200ec02e8005065e17a415e80071f321b144b6817d1a86264c08092288037004400d800f0b26001c006803b02ca289a00dc011001e164c01d800f0bd2001c0028a27037e0ffc3038839108622043fb87310dd226945108303203a285a009c03b008e0222008c007002601e400280550022324c3b988390c0a179c22b8097003500460098011000e0a5400289bd007a284c4f640118bd6019c003801300f20a5401d806907fa00443028183107200a42f0856513d901a6003876e80cf001c0098079000a01542f08067000e01e414a802900d1019e64987731072181404b806680d3025c4f64067800e01e4193801a80ab001c0098079007605dc014c0070079004e01480690076001c02a806700b202ac01980130a72167c2f080a1107218142f581db0235019e034803b000a26e450b895d008e0eec1ff806700661cf405e4067808e00ec0038a99036620e441d814d11021e1451387311f42080a02ac02900d2001c1ff8067010a15e40198055002614e42cf87c701661784050877b0fde024c4e24085800e108c5c289dd0336278a033c03b07fe26e450b8a21049a15e4033406980d2003c2f48007001a00ec0028a170c0a210c3fb83031f1a288202cc005000e02142bc402980521da40024029800e016404780b1005215e4019805523a618ec08d4029800a001c2118b8513c6175c01489bc8163001c4a7899b0162108c06c408f80b201a6003800f170a20e42d6800725463a3202cc03b07fe257451080b91372023c50180590646474c03485fa811f00ec00280070af200a404740b9800a10a4003800d05224b4c5d184330d7e069a059c007129e122c4c940b1800e253c0f7896c8157001c2f48423129e471c4e24085865610242b88b8480cf00ec002824f00b3001c4ae8a0304ea27e202ac03b000e28844cd8a97238e001412791b2807700ec023806700aa016401d80e514a602ac002803b00b2039405880470d22001c54187b10fda3d044df80848163016401d80e5008e2b7c058859902b62b9a058c0590076039400283370816001c4e1916b15b102ae01d805901ca263a03fc4d720310166002803b008e218402c406987e600140038a9910861fdc014809280b300ec023800500b2001401d80470d2201fc03483bf000e28fc4b6832307861fd440c84e502b62992049c007247e0394003817b132501fe01d8093000e01a420d88bf01ca01fa049c069000e00ec0028047117e0216019801784421b1400b4069800a20cc002803b000e021402381e9044201a424486f280d3001401d8007010a266c02383ff153220e441d815b11021e145858731010601a44308a6080d316540d8806902e502160238007007a018c58a406986ee080201dc069007626f402ac24f000900ee034803b010a024c4f18f39138a0c8c02a815b0a05024e4198004810b17ac034803b02660014003809313d200cc2958607106e3d047be89dd015609a2039c2ef0c3901a60428005000e00340d680691e7229a2034c085001e17a40028007001a06b415e8411007614ac3038839108622043fb806914c2187491986970dd2234419780db05d601cc3f28a5280e70014003800d035a1044110830314ae01cc0cc865b07390216075803b000a001c00682bd001e04cc04280ab016202cc0dc83830a561c0467d8aea8167001c56c83f909ce0bbc39940b1800a001c00680850156003c2f483f302322bf427392330a561ba4998819917ce16b44378669020214f414984548157104411080aa80e70af4214876b02aa01ca042c007001a10441108005010a02ae43b86c500e502160078007001a00147c6800716222bd4295824880e70cbc15e84290ed6043414e887502da0baa034c0071f1a003201dc007007601e4033c00500b3179407481211f3e018c19c86c5014e13040ae403b929e0014003800d1f1a00ec00781ad057a08844c7896d1336062c20d8993037246e41978591248606f45d8403b801e17a40028007001a06b415e841112da0ffc2f18c1b0332058c2d6899b01b6046419789930852063440192650395005e2f98dfd025a01ca007c007001a0a542bc4005802e003c02380050446001c15f8446802f005c007c00f0bd2019c02c80050bee00ec1118007139e2834006812300d22b32033c007007a00ec4c4400f807600140038067026615e400789ce80cf00ec042806680b300142fb8223000e02ac02385e50582184c02c40ab800a060401d89ce810b001c14a89ce80cf00ec00380b31285016684890cb00b201dc2428021038203bc23a8f9e80b345cc02c847500cd01ce86585e509ae11a4402848d0bb2145429f807280d31ab4160805901e249d4033c021038101268e7818d04e2077201dc0670266001c002803b008e088c223803b002f011c26b80050bee005c1ff800704462a6441c88810e661a5c02c8021160a14f41608e2b24f60124095406780ce01a400280170076) (ReplayFast.packedGroup 6 0x23aa055d0cb0d961b2422440a3814604d4032805b084e00bc10a831f117202aa051c13500e6019404f80a1080a04cc0ed80a315c203343c6877105ba198c08c405b80ca04d404f824f23a6037c03980a1042a03ac04e805b080a10641de84350fde1dcc5ab81db0145037e04f800500f201941ff91d3049e04d464987730fde004408180db864201a2036c6d303a6037a02dc2150642027202cc05b00b2081c06d406580ca05540144065826a003c014834b023e2ddc008809f02b22e4c0328737113601a40ab859f028a015a032c09f000a00a45bb8011023e2e4c08680ad077e0d2c0ac824f168a057c03681d303b2019421b812682b3047c5a282f102bd04d60a8813502b20574430806882bb054408f834b02be05441a581590b6e047c034842d233a1b148ea83e307aa3bda0acc1510b6e2ddc008811f1726027c0abc10d00f2023c06a8035077a0c741d48155857e01aa0a8c01b005105360a680ec8207040c01b8434829b2d5c07240578342015a0a2c6f10e0e1c7209ac0d7023e0cf45bd8b4507ba074c0ec813516ba05620a1ce431ae607cc788413f8276127c6c3413b826204e425a849d1b0104e625c84b704c104c61e08c3f0976129478f412d883618d2095c2fb024504a616292c50049049e8b48034824706bc27641218676004208dc34b05610016002818e823300141c74117800a26ea089c0052629043e00292ec821b0014961410b800a49ca081c00521f50406002893681ff00144d340f5800a2aea076c005142903ae0028ad681cb001457d40db800a2bda06cc00515e503560028b02817b001459140b9800a297a059c00513c102c60028b0e8157001454040a3800a2ba2050c00513ad02760028adc812700144ed408f800a27ba046c005151502260028aa2810b001454a407f800a287a03cc005146101d60028a2a80e700145074071800a256a037c0050a6101b60028a0a80d700145904069800a2b4a033c0051639016e0028ac880b3001454e405580763d12029c6ab25c5012e19e827a80871c9c394805e801304cc004800708be065c019835922fe1f2c345403d920a3e92010c5ad22ba01b41b4401d802e001c01985a5003a004200bc017000e00cc2d2801c802f001c01985a5011a00240038033007a4bec00b8737006a00849078047000a087418c8aee804317943ed812d024e11141f3806a802f00f42f284d7000e00cc0d485f30b4a088400b8129004201fc402853f04be2eac28a848f079a418201ec007006614e4025810a80770d7c45e4037800a0972013c09d046e009c0b384ad1e35009e25c8f16802b005400287ea804704ec09f81471aa50056002899912f60c744c34009a272002400380330f96169443b80070066070c35c821703d6009403786c50a49002600a8008803b17bc2a54009800e00cc004870f085e09fc3e584110b4a088400e83cd1ebe03fc01b401d8f96001c019837b0386002438785a50426085c04a801c8013001c01985a5082208842c480091ebe01c4011826d01fe170c2df81cf085e009a004c00700661f2c2d2841106f6070c92e91bd0b7e10f42478008806f406c3d58362804f0fbc37087208047073403a925c803b10441108195031200242ea8362801306540c48454800f00241278007004645fc6f1801d0e5e009c00481f9032e103c936905b0225009e1ad8618800f008c8bf90fd01b6001a011c5df000a2bbc0048833000a002400880270052008c1418005160618bc5554023800a00dc39b8011004e00240d6832f225e29bc581825d03720d448a68f7d0dfa1e5c3ec839f0e460a042d980231c3900de002802700220024014803d006e29bc0028011004e00ea01ec03d0086093c023c00514dd010e00283ff0bda046457d910b151500f600281ad14de001401dc5ed07fe04645814035800a2aaa013c009066a4bfc148802708f900262ef8008803700140514009800a002400780a30051003e0028aee8013002400a81568013459c0028a6f0b5a4114002800915a500362668b8c801316b400d9045000a16b40cc85e3083617b410e83ff06ca00a40838b59064200346d987370f2a1e643dd87c304ba003c55587250e461b3481d80090dea2c8435980c102a6064c07a823c805300144d6401ba2ce004e8c48011800a2c5a007c41102c616b40cc818d00b603b2006c3210832435c6d940098f761c42003c26f08be0cfc8988656800b0014127800d000e001402182bd00a60024003800d008600d40028295001e17a4206832f1ede20e43038cfb0e0100260068035000e0a540028043057a002401d895d13f228842738072801b003400888a90009004600680050026001c01e801102e9004e0028007001a01e40088295005200f4031800714a227540f78ada801b004c006801100760014003898f142227645418047236a1dcc41c86c515321394576865115cd004e0148013001a004400d89d8801b0014003800d1f1a00a40028007001a00444c78adf0c763e64529402980760044508401b8af2165402c4013807600440028007131e284456f863b049e294a008c0110026006c0038079000a018c00380790b220e6405380048037004400980290b32165400380790076006c04b8a2480530044009803b000e0a5403c801b1366164c08b401b800e124c03c40138036004400280130052)) (q (ReplayFast.packedGroup 6 0xd7411e80ef0a2a03740eb8044808310ac48b83b107660a640e8805f00ee145426c402f800e141c040802f00520d2c0708079000a010434b86a502da1aac024809d030617fc39b83968093054c03c800f077e060c5eb839505321e2c03e83b50f0a4172020c02f00520d2c02480e305da047c0204049805e00a402480d705890126017857f005101168d78044805f10ac01786ad0bee3f0c369812501e20b12017c1210102001c0028133085617dc7cc832900da01e403780850da62f5c1df81ab0f161dcc3c287ef03fe04440a08147019d001e02491b70b5a02fc0a891d3000e01cc03c8029005e032c01a402f805e2cb43b987ef0f1a1ef4036800f002201a401a843506ce047204fc09f001d031e00283bf001d01be081807880cf0d2c5af4059836603fa028c34b01520aca027c051009e03cc0728d7480a33c346b980671e25013e6b8804d1e1d00e67208e3d009638fa018c05900623a7c0278ea68063039403d8e98805b0d2c073877d07f20d2c91987330dd21a5c3538388801701e4032810b00160544089836507ee0e4410d8101006a011c05e83b7045a3d046a18f69036e06d44348069063a0f2c15a8109116e04b43f787e10dd2034436e80f4801705441a5801b0216044c1b2807907ee00b41db800b0fde0f2c4348068805b019401a400b8436094c9b083910ee622045eb8b2d21ce1ccc0bc8031018e0b4c16586e9107e00b472487e10d4e05a436e821f0e961fec40d800b007201bc0288f031f56196c08a816a80cb0194083410ba62e0542032d31700f200a47e1812f00ca49c400280ad0109041e03c8113020e042c08c802900420014056800e8233044c08c831b064201a415e86c50bf9046616f8078820f041c96b806882170e0403c410780f2041c0148113004200140568381001d041e240806a8207060c04240ff816a0024102400380ea000c01340b3868e00a2011c023006e02ca02ccea31d36016475640cf9c0a033c6cf40d987f210d2055c0ab005100de01180d907760272017c137001b003406d8010801b0034008832325ae00d2006c011026600bc01980ff02a200742d6800d006e01e4023865901a9003639b8047001e003406a4007800e00ca07fd16d0636410c07f8321002103fe127806881ef00d49b0806a81eb00c41254093817a011c0349313011d014e0498ea71d6e014c74f409381ee024c07a8e9881ef3a9402c8e9c80cf12cc03340f5895e019a079c4ad00cd03962558066816b165c03340938946019a041c4a100cd01ee24f806680b312640334053892e019a027c49500cd013625c8066809712d40334045885604a2021c0a9023500fe071804a807b0cfc029401d82660072012c04305e5008e02c80928013020c033400380460024001804f12de196c33e804d054200940b08028804b000c027896f007a17c42ed84bf0c15008e001804f12de008c2a480030cb6013c4b7867d009a00f425f80f48047000c027896f007a12fc32d867d009a155407a40098006013c4b7865b0cfa01341508631004604cc027896f0cfa01ec32d8003007e02d4012800909f601148968ee30a86145c2d84045809e008c01f800909f601ec05a80f305fe302a004c133000a405c0049008807f013c4b782a10006196c33e804d0d29008e001804f12de00f425f865b0cfa013415080f7007e039402280231ced039601f8003009e25bc01e84bf0cb619f402682a1028603fc0a38f0103e638ea022c04503c900fe07b8003009e25bc01e84bf0cb619f402682a10206039434a803f008a07f40fb8e188207000c027896f0cb619f402682a10d2a000c027896f007a12fc150803f028e07f473e403f807e03de001804f12de196c33e804d054218c201fc04f000625bc01e84bf0cb619f402681e5007e03da07fc003009e25bc32d867d009a358207bc0451aad026e04d8091004903d610c81e50009039607281fd03e1009e01384d100cd03b67478e891b9e416474540e59b0607d46ae40a19ad60236151838a80ff01fc1de80ed011a4d84072409381260ee40504075899e01d403340eb8996126c03340df86a2106c1df83f3025503463dd87731231033e07b92d881630a9c12a4067a2d2019a02ec01b001e02c409983f3077e033c229805c819f0c6c05886c50266033c39b86d6819f22fc02e40b181b602140348133077e0fcc22980330be6106c08887f30ee21fb47a081070246090406a81ab09fe1c3c03c89eb0442019c0418149029e0304294860d00d5021600d800e80ff01fc0589361010903361fc8403010901ce066809d07ee01ca066c3f307fa01fa04fc069013e00d202dc13300b502ae07d8d9700b72e0c02d8088814702a405b409f84360fcc065822880eb04c409d8139027e35fa038c33521c1016e02d80ff01a201c202dc0cf019601d202cc3bd077e03aa02ac05b044601542f1805880db0044032c41900d1016e02c859f0bea068c0c881dd0bc608c43d04059a3a601e4036806b0146027c00280ab00ca324c3c3821b07760ffc02d8427019a0b7401788b900b103360668c930f1a1dc42948083029642247e540ab81da086c03680e50146016c213802f01ea042c0ef88b9011901b6055805b084e17d41a186ad258e01b2055c0ab00b60d2480f40ab80b604d443085f501563e2c06f8dfd0d9608fa06fc05b0a2e) (q (ReplayFast.packedGroup 6 0xac00280930e1e1a02002c00d00521cdc1a586d70d660dfc34b83f9002a1e543cc87bb11021f0c0028035063a0ad489a9179060d0026001808f000e01a4000804707f200340148009012602f47a0882d0fda031c1e5800b020a00d2004c003011e0fe400a800911161fdc21c80c70a22002a004c0150006002400780ad0a1601e2004c003001a00a40058443005a005a003c00d10d200a2002c00d0052000c1a587371a1a068434b86a51a0609f2001c00d00520d2c003800501ce000c0698387054618da001c00d0052001c0028011000608340118019001a00a420880d70012013a00cc34b015203ac0ea802680233ce400f802e8013402c04d40058006002400280190e6e009406a4009800e003400c80290e6e000c2f280e91f3e110c6058051003600740048010803b179426b85328037018c053400980020034014834b012e045c0f08035001200e2003c019003a00c400884d7000601e439b8007003609e407e869723f100c603c873701ed007603c8003001a00640148737000e0d2c00e80c10b021a5c03886d50d82200401180fd00210076001800d00520064152803f00f21cdc003834b007a09ac0af823b08ee00c47c5806723fe1a5c011827900210066006802900320a9400880330032000c00e80cd0002011c01a808f003601a405d80bc803b03540068029000600041a58047034a00740474033801a226c014401981aa004400c800d000200a41a58047006a226c1bf821d00d2032436b83970c4a0c5c0074025819a017c00b40198022000c002800d00520d2c44d83971002006406a801d801e037c03440198002011a00bc0351f8a01aa001c00d00520d2c00b82b1234a16b40014017801a029401440078092000600e8001002e003405940018032005c1b286f9004a1c6400080071d663ab431f8866800f001c00c8033011e005c37c85a9049e00dc01d8f8b00623a9c2a78083014100ee7478017001a00a4618800723fe0afc03f40378032005c37c85a90b3e00340148007049e0d2c026807b006e47fc15880910076124487582bf235500ee00680290696006415585a900620afc7d240379f1600c46b2854f011900ce39b8025801a00a41a5802b0db2005c37c8007049e1c7c97383d7057e1ac200ec00d005200641a580b704162d1200cc017000e093c00c8f8b00ea40547d94019801a00a400b8347000e0d2c15880a50032006e00880d5077a001200cc055017a00340148017068e0d2c155826f05620294021824f001a00a41a5801100d2001401a80b52185005e02a800d00520d2c0518017001a00a4003824f0696047c36081ed0fbe0bf40344017801a00a400391890042047c5a280230a1e03b2006d1890022003400ac113000e0432006c08507fe004400a8737002e01e410d80ad112e001400685ad087638e445b88c10fda1fbc37486ed0faa094c3b981bb0e422f5c59680890dfa061406180650032053200bc011003604cc00b800500ba00740038046803b004400d8133002e001402e80470022005439b8085003604cc00b800515721fc43c287ef11021fb43ea83bf00aa00cc06a81b300b2040441083a30b52056c33786ff00d63f1407c828d006a191434c833f1f321d8c034884d064249246608f091e16138c2b6825680331dcc5eb821b02fe00641d087f90d1e018435088590e91005600e803b000e001400d8037002200941278007021a04cc02a8033002a012c02087ef0fe21eec3c2805300b2056c0224053800e0352012c03b000e007400d8011000a04cc02a80330bee00dc1118f99004a06cc06a4025821a012c3f88785067e03fc0d08057004a18b4045806a804b012c3f8878501fe16a43fa8f350dae1af436082cd018a00945ab8078804b178c01284df0a1a19a404c80748097036c06c403b803a00140368046803b16b439286f9003a01e4039807700fa00ec09985ad0e4a1be400e80770e464a7c006815303261ca4352869301f6104c055805b16ca368c0378da1074e1d9c0258d9e807716b484e8723253e097c34b87250dd204cc39a88891e6a2f5c0bc82191f0a084c04a90a500a604f42a9803b140211fc28f407d80ee16b484e8723253e001c02a85f704be1c4c315867921961ac419f86d680ef16b484e929f038901be19f80b080db0174008405f91161fdc91f80108093043c08980b8805f039c5f3803d08ed001e8c4802f0022093c003803500130c740344007849e0024008802f000e00a40708079006a01a4043806a800f006c0078011000e0024002824f00da00bc08887ef0f76011601a80690d9a01aa020c07909fe0212004c861000e00bc00882bf005200541fc806d009210ec3f7805f00f2056c0208009011d010601782bf009200440148151002a0fe4036843b0fde017c03c8507085601bc020807703ae074428a8e2b0d9e011203bc507076a0ecc14c829706ba01dc28a83ce80df001c0178011057e00a40a8801507f201b4024843b0fde017c03c815b0fe21e143f9877123a600cc283842b0e1a05bc00280c701fe06ac90980af0291017e3b991b5006901260178035057e00a40368011000e05440638bb90fe21e143f687c10fde1cdc00a91d3006610ac0028069013e0ad403c815b008203fc0b781ab24264894184404580ee0a6411f40418bc6141c38f87230dea15342a8804107a6) (ReplayFast.packedGroup 1 0x8005000500062d38000800b1cec00040038c1e00060098431001a00a4010800100060034014834b000e01a40048737072e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33185 : (runProg 6 (evenMask 217) (s33185,get4 s33185 0) p33185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 51] [12] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h16 h46 h56 h62 h63 h80 h84 h92 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s33185 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z587 u16 16),Z5097,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1508 29),Z6240,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2456 u46 46),(R (R (R Z7191 u16 16) u80 80) u92 92),(R Z2456 u46 46),(R Z2456 u46 46)⟩⟩,⟨⟨Z152,Z3874,Z152,Z152⟩,⟨Z936,Z5438,Z936,Z936⟩,⟨Z1789,Z6392,Z1789,Z1789⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z7430 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z300,(R (R Z4419 u63 63) u127 127),Z300,Z300⟩,⟨Z1160,(R (R Z5697 u63 63) u127 127),Z1160,Z1160⟩,⟨(R Z1971 u104 104),Z6560,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z3020 u60 60) u63 63),(R Z7636 u92 92),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z470,Z4814,Z470,Z470⟩,⟨Z1352,(R Z6072 u104 104),Z1352,Z1352⟩,⟨Z2225,(R Z6850 u116 116),Z2225,Z2225⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z5147 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1567 29),Z6288,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z182,(R (R Z4047 u63 63) u127 127),Z182,Z182⟩,⟨(R u84 Z1016 84),Z5475,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1825,Z6432,Z1825,Z1825⟩,⟨(R Z2757 u56 56),(R (R Z7451 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u103 Z336 103),Z4556,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1209,(R (R Z5810 u63 63) u127 127),Z1209,Z1209⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6606 u104 104) u116 116),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u124 (R (R Z3102 u92 92) u116 116) 124),(R Z7776 u116 116),(R u124 (R (R Z3102 u92 92) u116 116) 124),(R u124 (R (R Z3102 u92 92) u116 116) 124)⟩⟩,⟨⟨Z502,Z4863,Z502,Z502⟩,⟨Z1382,(R (R Z6112 u16 16) u80 80),Z1382,Z1382⟩,⟨(R u106 Z2272 106),(R (R Z6939 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z745 u16 16),Z5224,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R (R Z6320 u16 16) u80 80) u104 104),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2525 49),(R Z7337 u116 116),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z247,Z4156,Z247,Z247⟩,⟨(R u93 Z1077 93),Z5537,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,(R Z6469 u116 116),Z1848,Z1848⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R (R Z7476 u16 16) u80 80) u116 116),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z365,Z4736,Z365,Z365⟩,⟨Z1241,(R Z5988 u92 92),Z1241,Z1241⟩,⟨(R u109 Z2122 109),(R Z6660 u116 116),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3317⟩,⟨⟨Z541,Z4956,Z541,Z541⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z6146 u116 116),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2315 109),(R (R Z6984 u92 92) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5267 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,Z6350,Z1735,Z1735⟩,⟨(R u49 Z2576 49),(R (R Z7411 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z284,Z4318,Z284,Z284⟩,⟨Z1134,Z5608,Z1134,Z1134⟩,⟨Z1924,(R Z6516 u92 92),Z1924,Z1924⟩,⟨(R u113 Z2928 113),(R Z7515 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4770,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u93 Z1299 93),Z6036,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2186 106),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3357⟩,⟨⟨Z561,Z5007,Z561,Z561⟩,⟨(R u93 Z1492 93),(R Z6192 u92 92),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z7080 u16 16) u80 80),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z595,Z5109,Z595,Z595⟩,⟨(R u93 Z1528 93),(R Z6252 u92 92),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2461 u16 16) u46 46),(R (R (R Z7196 u16 16) u80 80) u116 116),(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩⟩,⟨⟨(R Z165 u20 20),Z3878,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z958 u20 20),Z5448,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1799,(R Z6408 u92 92),Z1799,Z1799⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z7435 u16 16) u80 80) u92 92),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z314,(R (R Z4465 u63 63) u127 127),Z314,Z314⟩,⟨Z1172,Z5712,Z1172,Z1172⟩,⟨Z1975,(R Z6572 u104 104),Z1975,Z1975⟩,⟨(R u124 Z3029 124),(R (R Z7661 u104 104) u116 116),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z486,(R (R Z4825 u63 63) u127 127),Z486,Z486⟩,⟨(R Z1356 u92 92),(R Z6080 u116 116),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2238,(R (R Z6886 u16 16) u80 80),Z2238,Z2238⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z692 u16 16),Z5159,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),(R Z7309 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4086,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R Z5498 u63 63) u127 127),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1829,Z6440,Z1829,Z1829⟩,⟨(R u120 Z2772 120),(R (R Z7459 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z343,Z4599,Z343,Z343⟩,⟨(R u84 Z1228 84),Z5958,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2043,(R Z6614 u104 104),Z2043,Z2043⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z506,(R (R Z4875 u63 63) u127 127),Z506,Z506⟩,⟨Z1403,Z6120,Z1403,Z1403⟩,⟨(R u124 (R u106 Z2282 106) 124),(R (R Z6945 u16 16) u80 80),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z771 u80 80),Z5235,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R (R Z6328 u16 16) u80 80) u116 116),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2529 49),(R (R Z7399 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z256,Z4198,Z256,Z256⟩,⟨Z1095,Z5546,Z1095,Z1095⟩,⟨(R Z1866 u104 104),Z6476,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2868 120),(R (R Z7486 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4741,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5996,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u106 Z2171 106),Z6680,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3321⟩,⟨⟨Z545,Z4969,Z545,Z545⟩,⟨(R u29 Z1474 29),Z6156,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z905 u20 20),(R (R Z5284 u63 63) u127 127),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1750,(R Z6360 u92 92),Z1750,Z1750⟩,⟨(R u49 Z2587 49),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z288,Z4332,Z288,Z288⟩,⟨Z1142,Z5620,Z1142,Z1142⟩,⟨Z1937,Z6534,Z1937,Z1937⟩,⟨Z2946,Z7522,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z414 1),Z4774,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1310,Z6046,Z1310,Z1310⟩,⟨Z2192,(R (R Z6786 u16 16) u80 80),Z2192,Z2192⟩,Z3384⟩,⟨⟨Z565,(R (R Z5028 u63 63) u127 127),Z565,Z565⟩,⟨(R u93 Z1496 93),Z6200,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),Z7086,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z613 u80 80),(R (R Z5126 u63 63) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1534 93),(R Z6262 u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7204 u92 92),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R u84 Z173 84),Z3975,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z967 84),Z5455,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1815,Z6416,Z1815,Z1815⟩,⟨(R u113 Z2708 113),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z328,(R (R Z4511 u63 63) u127 127),Z328,Z328⟩,⟨Z1195,(R (R Z5724 u63 63) u127 127),Z1195,Z1195⟩,⟨(R u103 Z2019 103),Z6582,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z3041,(R (R Z7705 u92 92) u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u106 Z492 106),Z4840,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1360,Z6088,Z1360,Z1360⟩,⟨Z2242,Z6918,Z2242,Z2242⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z714,(R (R Z5186 u63 63) u127 127),Z714,Z714⟩,⟨Z1606,(R (R (R Z6306 u16 16) u80 80) u92 92),Z1606,Z1606⟩,⟨(R u113 Z2515 113),(R Z7314 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4123,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),Z5516,(R (R (R u84 Z1040 84) u92 92) u116 116),(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨Z1833,(R Z6452 u92 92),Z1833,Z1833⟩,⟨(R Z2785 u126 126),(R (R (R Z7464 u16 16) u80 80) u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z347,(R (R Z4689 u63 63) u127 127),Z347,Z347⟩,⟨(R u84 Z1232 84),Z5968,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R Z2054 u39 39) u56 56),(R Z6632 u116 116),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩,⟨⟨Z519,Z4909,Z519,Z519⟩,⟨(R Z1408 u92 92),Z6130,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u124 Z2287 124),Z6950,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3503⟩⟩,⟨⟨⟨Z88,Z3797,Z88,Z88⟩,⟨Z776,Z5241,Z776,Z776⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6336 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z267,Z4214,Z267,Z267⟩,⟨Z1111,(R (R Z5576 u63 63) u127 127),Z1111,Z1111⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6494 u92 92),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u120 (R (R Z2887 u104 104) u116 116) 120),Z7494,(R u120 (R (R Z2887 u104 104) u116 116) 120),(R u120 (R (R Z2887 u104 104) u116 116) 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4751,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1255 29),(R Z6008 u116 116),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2178 106),(R (R Z6733 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3327⟩,⟨⟨Z550,Z4980,Z550,Z550⟩,⟨(R u93 Z1484 93),Z6172,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z921 84),Z5418,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1754,Z6374,Z1754,Z1754⟩,⟨(R u49 Z2591 49),(R (R Z7420 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z292,(R (R Z4366 u63 63) u127 127),Z292,Z292⟩,⟨Z1146,Z5653,Z1146,Z1146⟩,⟨(R Z1946 u46 46),Z6544,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u124 (R u106 Z2975 106) 124),Z7536,(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4800,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1317,Z6054,Z1317,Z1317⟩,⟨Z2198,(R Z6829 u92 92),Z2198,Z2198⟩,Z3395⟩,⟨⟨Z573,Z5058,Z573,Z573⟩,⟨Z1500,(R Z6210 u116 116),Z1500,Z1500⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7093,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z617 u80 80) u92 92),Z5138,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u29 Z1555 29),Z6276,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2495 49),(R Z7265 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3994,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z971 84),Z5464,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1821,Z6424,Z1821,Z1821⟩,⟨(R u62 Z2742 62),(R (R Z7444 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z332,Z4536,Z332,Z332⟩,⟨Z1199,(R (R Z5760 u63 63) u127 127),Z1199,Z1199⟩,⟨(R u103 Z2023 103),Z6596,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u124 Z3084 124),(R (R Z7742 u104 104) u116 116),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u106 Z498 106),Z4854,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1369,Z6096,Z1369,Z1369⟩,⟨Z2260,(R (R (R Z6935 u16 16) u80 80) u92 92),Z2260,Z2260⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z720 u80 80),Z5213,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1629 u16 16),(R (R Z6312 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2521 113),Z7323,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4134,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1057 29),Z5526,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1837,Z6460,Z1837,Z1837⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R Z7469 u16 16) u80 80),(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z357,(R (R Z4706 u63 63) u127 127),Z357,Z357⟩,⟨(R u120 Z1237 120),Z5976,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6644,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u62 Z3280 62)⟩,⟨⟨Z531,(R (R Z4920 u63 63) u127 127),Z531,Z531⟩,⟨Z1414,(R Z6138 u104 104),Z1414,Z1414⟩,⟨(R u45 Z2310 45),Z6954,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5258,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6344 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z277,(R (R Z4250 u63 63) u127 127),Z277,Z277⟩,⟨Z1119,(R (R Z5597 u63 63) u127 127),Z1119,Z1119⟩,⟨(R u109 Z1905 109),(R (R Z6502 u92 92) u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 (R (R Z2892 u104 104) u116 116) 120),Z7500,(R u120 (R (R Z2892 u104 104) u116 116) 120),(R u120 (R (R Z2892 u104 104) u116 116) 120)⟩⟩,⟨⟨(R Z400 u80 80),Z4759,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1286 93),Z6020,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2182 106),Z6766,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3339⟩,⟨⟨Z556,(R (R Z4990 u63 63) u127 127),Z556,Z556⟩,⟨(R u93 Z1488 93),Z6180,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z925 84),(R (R Z5430 u63 63) u127 127),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1765,Z6384,Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z296,Z4378,Z296,Z296⟩,⟨Z1151,(R (R Z5671 u63 63) u127 127),Z1151,Z1151⟩,⟨Z1957,Z6552,Z1957,Z1957⟩,⟨(R u124 (R u106 Z2988 106) 124),Z7550,(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨Z459,Z4804,Z459,Z459⟩,⟨Z1327,Z6064,Z1327,Z1327⟩,⟨Z2211,Z6841,Z2211,Z2211⟩,Z3422⟩,⟨⟨Z580,(R (R Z5072 u63 63) u127 127),Z580,Z580⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6224,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2435,(R (R Z7173 u16 16) u80 80),Z2435,Z2435⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z588 u16 16),(R (R Z5101 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6242,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z7192 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z159,Z3875,Z159,Z159⟩,⟨Z954,(R (R Z5442 u63 63) u127 127),Z954,Z954⟩,⟨(R u103 Z1796 103),Z6394,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7431 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z302,Z4422,Z302,Z302⟩,⟨Z1167,(R (R Z5701 u63 63) u127 127),Z1167,Z1167⟩,⟨(R Z1972 u104 104),Z6562,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z3021 u60 60) u63 63),(R Z7644 u104 104),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨Z471,Z4816,Z471,Z471⟩,⟨Z1353,Z6074,Z1353,Z1353⟩,⟨Z2235,(R Z6856 u104 104),Z2235,Z2235⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z5148,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z183 84),Z4054,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1018 84),Z5476,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1826,Z6434,Z1826,Z1826⟩,⟨(R u120 Z2763 120),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z340,(R (R Z4586 u63 63) u127 127),Z340,Z340⟩,⟨Z1215,(R (R Z5856 u63 63) u127 127),Z1215,Z1215⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6608 u104 104) u116 116),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u124 (R (R Z3103 u92 92) u116 116) 124),(R (R Z7797 u104 104) u116 116),(R u124 (R (R Z3103 u92 92) u116 116) 124),(R u124 (R (R Z3103 u92 92) u116 116) 124)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4867 u63 63) u127 127),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1383,Z6114,Z1383,Z1383⟩,⟨(R u124 Z2276 124),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z746 u16 16),Z5226,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1654 u92 92),(R (R Z6321 u16 16) u80 80),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2526 49),(R (R Z7345 u92 92) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z249,(R (R Z4186 u63 63) u127 127),Z249,Z249⟩,⟨(R u93 Z1082 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,(R Z6470 u116 116),Z1853,Z1853⟩,⟨(R u120 Z2820 120),(R (R (R Z7477 u16 16) u80 80) u116 116),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z366,Z4737,Z366,Z366⟩,⟨(R u120 Z1242 120),Z5990,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u109 Z2128 109),(R Z6662 u116 116),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3318⟩,⟨⟨Z542,Z4957,Z542,Z542⟩,⟨(R u29 Z1468 29),(R Z6148 u116 116),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),Z7021,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5271,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1736 u42 42),Z6354,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2577 49),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z285,Z4322,Z285,Z285⟩,⟨Z1135,Z5611,Z1135,Z1135⟩,⟨Z1927,(R Z6520 u92 92),Z1927,Z1927⟩,⟨(R u113 Z2933 113),(R (R Z7516 u92 92) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4771,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1304,Z6038,Z1304,Z1304⟩,⟨(R u106 Z2187 106),(R (R Z6783 u16 16) u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3359⟩,⟨⟨Z562,(R (R Z5011 u63 63) u127 127),Z562,Z562⟩,⟨(R u93 Z1493 93),Z6194,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7082,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z600,Z5110,Z600,Z600⟩,⟨(R u93 Z1529 93),Z6254,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7199 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R Z166 u20 20),Z3879,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z959 u20 20),Z5449,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1800,Z6410,Z1800,Z1800⟩,⟨(R u49 Z2682 49),(R (R (R (R Z7436 u16 16) u80 80) u92 92) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z317,(R (R Z4466 u63 63) u127 127),Z317,Z317⟩,⟨Z1181,(R (R Z5716 u63 63) u127 127),Z1181,Z1181⟩,⟨(R Z1976 u104 104),Z6576,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u124 Z3033 124),(R Z7667 u116 116),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z488,Z4827,Z488,Z488⟩,⟨(R Z1357 u92 92),Z6082,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2239,(R (R Z6902 u16 16) u80 80),Z2239,Z2239⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z693 u16 16) u46 46),Z5160,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1591 93),(R (R Z6302 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),Z7310,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4117 u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R (R Z5502 u63 63) u127 127),(R (R (R u84 Z1037 84) u92 92) u116 116),(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨Z1830,Z6442,Z1830,Z1830⟩,⟨(R u120 Z2773 120),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4617 u63 63) u127 127),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1229,Z5960,Z1229,Z1229⟩,⟨Z2045,(R Z6616 u104 104),Z2045,Z2045⟩,(R u62 Z3169 62)⟩,⟨⟨Z512,(R (R Z4893 u63 63) u127 127),Z512,Z512⟩,⟨Z1404,Z6122,Z1404,Z1404⟩,⟨(R u106 Z2283 106),Z6946,(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z772 u80 80),Z5236,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z6330 u16 16) u80 80),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2530 49),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z261,Z4202,Z261,Z261⟩,⟨Z1105,(R (R Z5550 u63 63) u127 127),Z1105,Z1105⟩,⟨(R (R Z1867 u104 104) u116 116),Z6478,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u120 Z2870 120),(R Z7490 u92 92),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4742,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u120 (R u84 Z1246 84) 120),(R Z5998 u104 104),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R u106 Z2173 106),Z6696,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3323⟩,⟨⟨Z546,Z4970,Z546,Z546⟩,⟨(R u29 Z1475 29),Z6160,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2320 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z906 u20 20),Z5298,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1751,Z6362,Z1751,Z1751⟩,⟨(R u49 Z2588 49),(R (R Z7416 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z289,Z4334,Z289,Z289⟩,⟨Z1143,(R (R Z5624 u63 63) u127 127),Z1143,Z1143⟩,⟨Z1940,Z6536,Z1940,Z1940⟩,⟨(R u62 Z2953 62),Z7524,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u1 Z420 1),Z4775,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1311,Z6048,Z1311,Z1311⟩,⟨Z2193,(R (R (R Z6787 u16 16) u80 80) u116 116),Z2193,Z2193⟩,Z3385⟩,⟨⟨Z567,Z5042,Z567,Z567⟩,⟨(R u93 Z1497 93),(R Z6202 u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),Z7088,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z614 u80 80) u92 92),Z5132,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1552 u126 126),(R Z6264 u104 104),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2490 49),Z7206,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z174,Z3990,Z174,Z174⟩,⟨(R u84 Z968 84),Z5458,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1818,(R Z6418 u104 104),Z1818,Z1818⟩,⟨(R u113 Z2714 113),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z329,Z4516,Z329,Z329⟩,⟨Z1196,Z5738,Z1196,Z1196⟩,⟨(R u103 Z2020 103),Z6584,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z3051 u127 127),(R (R (R Z7706 u92 92) u104 104) u116 116),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4848 u63 63) u127 127),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1362,Z6090,Z1362,Z1362⟩,⟨Z2247,(R (R Z6932 u16 16) u80 80),Z2247,Z2247⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z715,Z5208,Z715,Z715⟩,⟨Z1624,(R (R (R Z6308 u16 16) u80 80) u92 92),Z1624,Z1624⟩,⟨(R u113 Z2516 113),Z7316,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z218,Z4124,Z218,Z218⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R (R Z5520 u63 63) u127 127),(R (R (R u84 Z1041 84) u92 92) u116 116),(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨Z1834,Z6454,Z1834,Z1834⟩,⟨Z2787,(R (R (R Z7465 u16 16) u80 80) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z353,(R (R Z4690 u63 63) u127 127),Z353,Z353⟩,⟨(R u84 Z1233 84),(R (R Z5970 u16 16) u80 80),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R (R Z2055 u39 39) u56 56),Z6636,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩,⟨⟨Z522,Z4911,Z522,Z522⟩,⟨(R Z1409 u92 92),Z6132,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u124 Z2288 124),(R Z6951 u104 104),(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z830,(R (R Z5246 u63 63) u127 127),Z830,Z830⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6338 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z270,Z4230,Z270,Z270⟩,⟨Z1114,(R (R Z5580 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u45 Z1880 45),(R Z6496 u92 92),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u120 (R Z2888 u116 116) 120),(R Z7495 u116 116),(R u120 (R Z2888 u116 116) 120),(R u120 (R Z2888 u116 116) 120)⟩⟩,⟨⟨Z380,Z4753,Z380,Z380⟩,⟨(R u29 Z1267 29),Z6010,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u106 Z2179 106),(R Z6737 u92 92),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3328⟩,⟨⟨Z551,Z4981,Z551,Z551⟩,⟨(R u93 Z1485 93),(R (R Z6173 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3855,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z922 84),Z5421,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u106 Z1755 106),Z6376,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2612 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z293,(R (R Z4367 u63 63) u127 127),Z293,Z293⟩,⟨Z1147,Z5658,Z1147,Z1147⟩,⟨(R Z1948 u46 46),(R Z6546 u116 116),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u124 Z2976 124),(R Z7546 u116 116),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4801,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,Z6056,Z1321,Z1321⟩,⟨Z2199,(R (R Z6831 u92 92) u104 104),Z2199,Z2199⟩,Z3397⟩,⟨⟨Z574,Z5062,Z574,Z574⟩,⟨(R u29 Z1501 29),(R Z6212 u116 116),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7120 u92 92) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z5139,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1556 29),Z6278,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2496 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u84 Z179 84),Z4016,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z979,Z5467,Z979,Z979⟩,⟨Z1822,(R Z6426 u116 116),Z1822,Z1822⟩,⟨(R u62 Z2751 62),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4549 u63 63) u127 127),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1201,(R (R Z5778 u63 63) u127 127),Z1201,Z1201⟩,⟨(R (R u103 Z2024 103) u104 104),Z6600,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u124 Z3090 124),(R Z7748 u116 116),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z499,(R (R Z4858 u63 63) u127 127),Z499,Z499⟩,⟨Z1370,Z6106,Z1370,Z1370⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z6936 u16 16) u80 80),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z721 u80 80),Z5216,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1630 u16 16),(R (R Z6314 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2522,(R Z7332 u92 92),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z4142,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1065,Z5527,Z1065,Z1065⟩,⟨Z1838,(R Z6462 u104 104),Z1838,Z1838⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R Z7470 u16 16) u80 80),(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z359,(R (R Z4707 u63 63) u127 127),Z359,Z359⟩,⟨(R u84 Z1238 84),Z5978,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6648,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z533,Z4932,Z533,Z533⟩,⟨Z1416,(R Z6140 u104 104),Z1416,Z1416⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6955,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3818,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5259,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6345 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z281,(R (R Z4251 u63 63) u127 127),Z281,Z281⟩,⟨Z1120,Z5602,Z1120,Z1120⟩,⟨(R u109 Z1906 109),(R (R Z6504 u92 92) u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2895 49),Z7505,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4763,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1287 93),Z6024,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2183 106),Z6770,(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3340⟩,⟨⟨Z557,Z4997,Z557,Z557⟩,⟨(R u93 Z1489 93),Z6182,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z7077 u16 16) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z926,Z5432,Z926,Z926⟩,⟨Z1785,Z6386,Z1785,Z1785⟩,⟨(R u113 Z2616 113),(R (R (R Z7426 u16 16) u80 80) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z297,Z4382,Z297,Z297⟩,⟨Z1154,Z5675,Z1154,Z1154⟩,⟨Z1968,Z6554,Z1968,Z1968⟩,⟨(R u106 Z2992 106),(R Z7605 u104 104),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z460,Z4808,Z460,Z460⟩,⟨Z1330,Z6066,Z1330,Z1330⟩,⟨Z2212,(R Z6842 u116 116),Z2212,Z2212⟩,Z3424⟩,⟨⟨Z581,Z5089,Z581,Z581⟩,⟨(R u29 Z1505 29),Z6228,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2441,Z7174,Z2441,Z2441⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3642,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z590 u16 16),Z5102,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6244,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2458 u16 16) u46 46),(R (R (R Z7194 u16 16) u80 80) u104 104),(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩⟩,⟨⟨(R Z162 u20 20),Z3876,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z955,Z5444,Z955,Z955⟩,⟨(R u103 Z1797 103),Z6396,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7432 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z303,Z4426,Z303,Z303⟩,⟨Z1169,Z5708,Z1169,Z1169⟩,⟨(R Z1973 u104 104),Z6564,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z3023 u60 60),(R Z7652 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z476,Z4817,Z476,Z476⟩,⟨(R Z1354 u92 92),Z6076,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2236,(R (R Z6857 u104 104) u116 116),Z2236,Z2236⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5151,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),(R (R Z7306 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z184 84),Z4062,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1021 84),(R (R Z5480 u63 63) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1827,Z6436,Z1827,Z1827⟩,⟨(R u120 Z2764 120),(R (R Z7454 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4587 u63 63) u127 127),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5954,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u103 Z2029 103),(R Z6610 u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u124 (R (R Z3104 u92 92) u116 116) 124)⟩,⟨⟨(R u106 Z504 106),Z4870,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1400,Z6116,Z1400,Z1400⟩,⟨(R u124 Z2278 124),(R (R Z6943 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z747 u16 16),Z5229,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z6324 u16 16) u80 80),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2527 49),(R Z7370 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z251,(R (R Z4187 u63 63) u127 127),Z251,Z251⟩,⟨(R u93 Z1083 93),Z5542,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1859,(R Z6472 u116 116),Z1859,Z1859⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z7481 u16 16) u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z369,Z4739,Z369,Z369⟩,⟨(R u120 Z1243 120),Z5992,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u106 Z2164 106),(R Z6664 u116 116),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3319⟩,⟨⟨Z543,(R (R Z4965 u63 63) u127 127),Z543,Z543⟩,⟨(R u29 Z1469 29),Z6152,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3842,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z883,(R (R Z5276 u63 63) u127 127),Z883,Z883⟩,⟨(R Z1737 u42 42),Z6356,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2578 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z286,Z4326,Z286,Z286⟩,⟨Z1137,Z5612,Z1137,Z1137⟩,⟨Z1934,(R Z6524 u92 92),Z1934,Z1934⟩,⟨(R u113 Z2934 113),(R Z7518 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z406,Z4772,Z406,Z406⟩,⟨Z1307,(R (R Z6042 u16 16) u80 80),Z1307,Z1307⟩,⟨(R u106 Z2188 106),(R (R Z6784 u16 16) u80 80),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3370⟩,⟨⟨Z563,Z5012,Z563,Z563⟩,⟨(R u93 Z1494 93),Z6196,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),(R Z7084 u92 92),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z606,(R (R Z5114 u63 63) u127 127),Z606,Z606⟩,⟨(R u93 Z1531 93),Z6256,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7200 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R Z167 u20 20),Z3881,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z960 u20 20),(R (R Z5453 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z1808 103),Z6412,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2687 49),(R (R (R Z7437 u16 16) u80 80) u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4467 u63 63) u127 127),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1191,Z5719,Z1191,Z1191⟩,⟨(R u103 Z2015 103),(R Z6578 u116 116),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u124 Z3034 124),(R (R Z7689 u92 92) u104 104),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u106 Z489 106),Z4829,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1358,Z6084,Z1358,Z1358⟩,⟨Z2240,Z6903,Z2240,Z2240⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z694 u16 16) u46 46),(R (R Z5164 u63 63) u127 127),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1593 93),(R (R Z6304 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),Z7311,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z189,(R (R Z4118 u63 63) u127 127),Z189,Z189⟩,⟨(R (R u84 Z1038 84) u116 116),Z5509,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1831,Z6444,Z1831,Z1831⟩,⟨(R u120 Z2776 120),(R (R (R (R Z7462 u16 16) u80 80) u104 104) u116 116),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4618 u63 63) u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1230,Z5962,Z1230,Z1230⟩,⟨Z2048,(R Z6620 u104 104),Z2048,Z2048⟩,(R u62 (R (R Z3179 u46 46) u61 61) 62)⟩,⟨⟨Z513,(R (R Z4897 u63 63) u127 127),Z513,Z513⟩,⟨Z1406,Z6124,Z1406,Z1406⟩,⟨(R u124 (R u106 Z2284 106) 124),(R Z6948 u92 92),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z773 u80 80),Z5237,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6332 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z262,Z4210,Z262,Z262⟩,⟨Z1107,(R (R Z5558 u63 63) u127 127),Z1107,Z1107⟩,⟨(R Z1868 u116 116),Z6484,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 Z2875 120),Z7491,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4745,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u120 Z1247 120),(R Z6000 u104 104),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u106 Z2176 106),Z6704,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3325⟩,⟨⟨Z547,Z4973,Z547,Z547⟩,⟨(R u29 Z1477 29),Z6162,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),(R (R Z7070 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3849,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z907 u20 20),(R (R Z5302 u63 63) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u106 Z1752 106),Z6366,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2589 49),(R (R (R Z7417 u16 16) u80 80) u116 116),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z290,Z4336,Z290,Z290⟩,⟨Z1144,(R (R Z5642 u63 63) u127 127),Z1144,Z1144⟩,⟨Z1943,(R Z6538 u104 104),Z1943,Z1943⟩,⟨(R u62 Z2964 62),Z7532,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4783 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,Z6050,Z1315,Z1315⟩,⟨Z2195,(R (R Z6791 u16 16) u80 80),Z2195,Z2195⟩,Z3388⟩,⟨⟨Z568,(R (R Z5046 u63 63) u127 127),Z568,Z568⟩,⟨(R u93 Z1498 93),(R Z6204 u104 104),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),(R Z7089 u116 116),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z615 u92 92),Z5133,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1553,Z6268,Z1553,Z1553⟩,⟨(R u49 Z2491 49),Z7208,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3991,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z969 84),Z5459,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1819,(R Z6420 u104 104),Z1819,Z1819⟩,⟨Z2731,(R (R (R Z7442 u16 16) u80 80) u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u103 Z330 103),Z4518,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1197,(R (R Z5742 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u103 Z2021 103),Z6588,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z3079 124),Z7734,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z496,Z4849,Z496,Z496⟩,⟨Z1363,Z6092,Z1363,Z1363⟩,⟨Z2249,(R (R Z6933 u16 16) u80 80),Z2249,Z2249⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z718 u80 80),Z5209,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1627 u16 16),(R (R Z6309 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2517 113),Z7317,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4130,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),Z5521,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1835,Z6456,Z1835,Z1835⟩,⟨(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z7466 u16 16) u80 80) u104 104),(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z2808 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z354,(R (R Z4691 u63 63) u127 127),Z354,Z354⟩,⟨(R u120 (R u84 Z1234 84) 120),(R (R Z5972 u16 16) u80 80),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z2083,Z6638,Z2083,Z2083⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨Z525,Z4912,Z525,Z525⟩,⟨(R Z1410 u92 92),Z6134,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2303 45),Z6952,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5253,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6340 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),(R (R (R Z7405 u16 16) u80 80) u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z275,Z4231,Z275,Z275⟩,⟨Z1116,Z5592,Z1116,Z1116⟩,⟨(R Z1894 u39 39),(R Z6498 u92 92),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 (R (R Z2889 u104 104) u116 116) 120),Z7498,(R u120 (R (R Z2889 u104 104) u116 116) 120),(R u120 (R (R Z2889 u104 104) u116 116) 120)⟩⟩,⟨⟨Z382,Z4757,Z382,Z382⟩,⟨Z1278,Z6012,Z1278,Z1278⟩,⟨(R u106 Z2180 106),(R (R Z6749 u16 16) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3333⟩,⟨⟨Z554,Z4985,Z554,Z554⟩,⟨(R u93 Z1486 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3856,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z923 84),Z5425,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u106 Z1756 106),(R Z6378 u116 116),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2613 113),(R (R Z7422 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z294,Z4370,Z294,Z294⟩,⟨Z1148,(R (R Z5662 u63 63) u127 127),Z1148,Z1148⟩,⟨(R Z1949 u46 46),(R Z6548 u116 116),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u124 (R u106 Z2986 106) 124),Z7547,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4802,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,(R Z6060 u92 92),Z1322,Z1322⟩,⟨Z2209,(R (R Z6833 u92 92) u116 116),Z2209,Z2209⟩,Z3399⟩,⟨⟨Z575,Z5064,Z575,Z575⟩,⟨(R u29 Z1502 29),Z6216,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),(R Z7129 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z5142,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),Z6280,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2497 49),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z180,(R (R Z4045 u63 63) u127 127),Z180,Z180⟩,⟨Z980,Z5468,Z980,Z980⟩,⟨Z1823,(R Z6428 u116 116),Z1823,Z1823⟩,⟨(R u62 Z2752 62),(R (R Z7446 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z334,(R (R Z4550 u63 63) u127 127),Z334,Z334⟩,⟨Z1203,(R (R Z5782 u63 63) u127 127),Z1203,Z1203⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6602 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u124 (R Z3099 u116 116) 124),(R Z7769 u104 104),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u106 Z500 106),Z4859,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1380,Z6108,Z1380,Z1380⟩,⟨(R u106 Z2270 106),(R (R Z6937 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z722,Z5217,Z722,Z722⟩,⟨(R Z1631 u16 16),(R (R Z6316 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2523 49),(R Z7335 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4143,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1070 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1840,(R Z6464 u104 104),Z1840,Z1840⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R Z7471 u16 16) u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z360,(R (R Z4708 u63 63) u127 127),Z360,Z360⟩,⟨(R u84 Z1239 84),Z5980,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6654 u116 116),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z536,(R (R Z4936 u63 63) u127 127),Z536,Z536⟩,⟨Z1419,Z6142,Z1419,Z1419⟩,⟨(R u109 Z2313 109),Z6956,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3821,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5262,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,(R (R Z6346 u16 16) u80 80),Z1712,Z1712⟩,⟨(R Z2574 u116 116),(R (R Z7409 u16 16) u80 80),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z282,Z4314,Z282,Z282⟩,⟨Z1128,Z5603,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6508 u92 92),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2902 49),(R Z7512 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z4767 u63 63) u127 127),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u93 Z1292 93),Z6030,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2184 106),(R Z6771 u104 104),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3351⟩,⟨⟨Z559,(R (R Z5001 u63 63) u127 127),Z559,Z559⟩,⟨(R u93 Z1490 93),Z6184,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3582⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z927,Z5433,Z927,Z927⟩,⟨(R Z1786 u39 39),Z6388,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2617 113),(R (R Z7427 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z298,Z4398,Z298,Z298⟩,⟨Z1155,(R (R Z5679 u63 63) u127 127),Z1155,Z1155⟩,⟨Z1969,Z6556,Z1969,Z1969⟩,⟨Z2999,(R Z7609 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z462,(R (R Z4812 u63 63) u127 127),Z462,Z462⟩,⟨Z1341,Z6068,Z1341,Z1341⟩,⟨Z2223,(R Z6848 u104 104),Z2223,Z2223⟩,Z3427⟩,⟨⟨Z585,Z5093,Z585,Z585⟩,⟨(R u29 Z1506 29),(R (R Z6236 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2443,(R (R Z7188 u16 16) u80 80),Z2443,Z2443⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3644,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z593,Z5106,Z593,Z593⟩,⟨(R u93 Z1527 93),Z6248,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u46 46),(R (R Z7195 u16 16) u80 80),(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩⟩,⟨⟨(R Z164 u20 20),Z3877,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z957 u20 20),Z5445,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1798 103),Z6404,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z7434 u16 16) u80 80) u92 92),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z308,Z4434,Z308,Z308⟩,⟨Z1170,Z5711,Z1170,Z1170⟩,⟨(R Z1974 u104 104),(R Z6570 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u124 Z3028 124),(R Z7660 u104 104),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z483 u42 42),Z4821,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1355 u92 92),(R Z6078 u116 116),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2237,(R Z6863 u116 116),Z2237,Z2237⟩,Z3451⟩⟩,⟨⟨⟨Z35,Z3719,Z35,Z35⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5156 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1582 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),Z7307,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z185,Z4063,Z185,Z185⟩,⟨(R u84 Z1027 84),Z5494,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1828,Z6438,Z1828,Z1828⟩,⟨Z2770,(R (R (R Z7455 u16 16) u80 80) u116 116),Z2770,Z2770⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4588 u63 63) u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R Z1227 u20 20) u56 56),Z5956,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2041,(R Z6612 u104 104),Z2041,Z2041⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u106 Z505 106),Z4871,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1401,Z6118,Z1401,Z1401⟩,⟨(R u124 (R u106 Z2280 106) 124),(R (R Z6944 u16 16) u80 80),(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z748 u16 16),(R (R Z5234 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1656 u80 80),(R (R (R Z6326 u16 16) u80 80) u116 116),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2528 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z255,Z4194,Z255,Z255⟩,⟨Z1091,Z5545,Z1091,Z1091⟩,⟨(R (R Z1865 u104 104) u116 116),Z6474,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u103 Z2829 103),(R (R Z7484 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z372,Z4740,Z372,Z372⟩,⟨(R u84 Z1244 84),Z5994,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u106 Z2170 106),(R Z6668 u116 116),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3320⟩,⟨⟨Z544,Z4968,Z544,Z544⟩,⟨(R u29 Z1473 29),Z6154,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z7054,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3545⟩⟩,⟨⟨⟨Z113,Z3843,Z113,Z113⟩,⟨Z900,Z5279,Z900,Z900⟩,⟨(R u106 Z1749 106),(R Z6358 u92 92),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2579 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z287,Z4330,Z287,Z287⟩,⟨Z1140,(R (R Z5616 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1936,(R Z6528 u92 92),Z1936,Z1936⟩,⟨Z2942,(R Z7520 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u1 Z408 1),Z4773,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1309,(R (R Z6044 u16 16) u80 80),Z1309,Z1309⟩,⟨Z2189,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2189,Z2189⟩,Z3375⟩,⟨⟨Z564,(R (R Z5020 u63 63) u127 127),Z564,Z564⟩,⟨(R u93 Z1495 93),Z6198,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,Z7085,Z2382,Z2382⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z612 u80 80) u92 92),Z5122,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1532 93),Z6260,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z7202,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z172,Z3973,Z172,Z172⟩,⟨Z962,Z5454,Z962,Z962⟩,⟨(R u103 Z1809 103),Z6414,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2688 49),(R (R (R (R Z7438 u16 16) u80 80) u92 92) u116 116),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4471,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1193,Z5720,Z1193,Z1193⟩,⟨(R u103 Z2016 103),(R Z6580 u116 116),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z3035 124),(R (R Z7691 u92 92) u116 116),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z491,(R (R Z4837 u63 63) u127 127),Z491,Z491⟩,⟨(R Z1359 u92 92),Z6086,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2241,(R (R Z6917 u16 16) u80 80),Z2241,Z2241⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z695 u16 16) u46 46),(R (R Z5182 u63 63) u127 127),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1604 u127 127),(R (R (R Z6305 u16 16) u80 80) u92 92),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2514 113),Z7313,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4119 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),Z5510,(R (R (R u84 Z1039 84) u92 92) u116 116),(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨Z1832,Z6448,Z1832,Z1832⟩,⟨Z2779,(R (R (R Z7463 u16 16) u80 80) u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4619 u63 63) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u120 Z1231 120),Z5964,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6630 u116 116),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨Z518,Z4906,Z518,Z518⟩,⟨(R Z1407 u92 92),(R Z6128 u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u124 Z2285 124),Z6949,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z774 u80 80),Z5238,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6334 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z263,Z4211,Z263,Z263⟩,⟨Z1108,Z5572,Z1108,Z1108⟩,⟨(R (R Z1869 u104 104) u116 116),Z6488,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u120 Z2881 120),Z7492,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4750 u63 63) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1254,Z6004,Z1254,Z1254⟩,⟨(R u106 Z2177 106),(R (R Z6716 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3326⟩,⟨⟨Z548,(R (R Z4978 u63 63) u127 127),Z548,Z548⟩,⟨(R (R u29 Z1483 29) u61 61),Z6164,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2322 109),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3852,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z920 84),(R (R Z5306 u63 63) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u106 Z1753 106),Z6368,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2590 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z291,(R (R Z4365 u63 63) u127 127),Z291,Z291⟩,⟨Z1145,(R (R Z5646 u63 63) u127 127),Z1145,Z1145⟩,⟨(R Z1945 u46 46),(R Z6540 u104 104),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2970 u42 42) u60 60),(R Z7533 u116 116),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4799,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,Z6052,Z1316,Z1316⟩,⟨Z2197,Z6809,Z2197,Z2197⟩,Z3393⟩,⟨⟨Z569,(R (R Z5050 u63 63) u127 127),Z569,Z569⟩,⟨(R u93 Z1499 93),Z6208,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),Z7092,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z616 u80 80) u92 92),(R (R Z5137 u63 63) u127 127),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u29 Z1554 29),(R Z6272 u116 116),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2492 49),(R Z7209 u116 116),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z176,Z3992,Z176,Z176⟩,⟨(R u84 Z970 84),(R (R Z5463 u63 63) u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1820,Z6422,Z1820,Z1820⟩,⟨Z2734,(R (R (R Z7443 u16 16) u80 80) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z331,Z4534,Z331,Z331⟩,⟨Z1198,(R (R Z5746 u63 63) u127 127),Z1198,Z1198⟩,⟨(R u103 Z2022 103),Z6592,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3081 124),(R Z7741 u104 104),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z497,Z4850,Z497,Z497⟩,⟨Z1368,Z6094,Z1368,Z1368⟩,⟨Z2251,(R (R Z6934 u16 16) u80 80),Z2251,Z2251⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z719 u80 80),Z5211,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1628,(R (R Z6310 u16 16) u80 80),Z1628,Z1628⟩,⟨(R u113 Z2519 113),Z7318,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4132,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1056 29),Z5522,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1836,Z6458,Z1836,Z1836⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R (R Z7468 u16 16) u80 80) u116 116),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z356,(R (R Z4705 u63 63) u127 127),Z356,Z356⟩,⟨(R u120 Z1236 120),Z5974,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u45 Z2095 45),Z6640,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3264⟩,⟨⟨Z530,Z4915,Z530,Z530⟩,⟨(R Z1411 u92 92),Z6136,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2305 45),(R Z6953 u116 116),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5257 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6342 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z276,Z4234,Z276,Z276⟩,⟨Z1117,Z5593,Z1117,Z1117⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6500 u92 92),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 (R (R Z2891 u104 104) u116 116) 120),Z7499,(R u120 (R (R Z2891 u104 104) u116 116) 120),(R u120 (R (R Z2891 u104 104) u116 116) 120)⟩⟩,⟨⟨Z385,Z4758,Z385,Z385⟩,⟨(R u93 Z1281 93),Z6014,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2181 106),(R (R Z6764 u16 16) u80 80),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3337⟩,⟨⟨Z555,Z4986,Z555,Z555⟩,⟨(R u93 Z1487 93),Z6178,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3857,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z924 84),Z5426,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1761,Z6382,Z1761,Z1761⟩,⟨(R u113 Z2614 113),(R (R (R Z7423 u16 16) u80 80) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z295,Z4374,Z295,Z295⟩,⟨Z1149,Z5667,Z1149,Z1149⟩,⟨(R Z1950 u46 46),Z6550,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u124 Z2987 124),Z7548,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z455,Z4803,Z455,Z455⟩,⟨Z1323,Z6062,Z1323,Z1323⟩,⟨Z2210,(R Z6840 u104 104),Z2210,Z2210⟩,Z3417⟩,⟨⟨Z579,Z5067,Z579,Z579⟩,⟨(R u29 Z1503 29),Z6220,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7145 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3694,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z5143,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1565 29),Z6284,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2502 49),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4046 u63 63) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z988,(R (R Z5472 u63 63) u127 127),Z988,Z988⟩,⟨Z1824,Z6430,Z1824,Z1824⟩,⟨(R u62 Z2754 62),(R (R (R Z7447 u16 16) u80 80) u116 116),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4551 u63 63) u127 127),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1204,(R (R Z5806 u63 63) u127 127),Z1204,Z1204⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6604 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u124 (R (R Z3100 u92 92) u116 116) 124),(R (R Z7770 u104 104) u116 116),(R u124 (R (R Z3100 u92 92) u116 116) 124),(R u124 (R (R Z3100 u92 92) u116 116) 124)⟩⟩,⟨⟨(R u106 Z501 106),Z4862,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1381,(R (R Z6110 u16 16) u80 80),Z1381,Z1381⟩,⟨(R u124 (R u106 Z2271 106) 124),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z724,(R (R Z5221 u63 63) u127 127),Z724,Z724⟩,⟨(R Z1632 u16 16),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2524 49),Z7336,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z244,Z4154,Z244,Z244⟩,⟨(R u93 Z1076 93),Z5536,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1846,Z6468,Z1846,Z1846⟩,⟨(R u120 Z2817 120),(R (R Z7472 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z363,Z4734,Z363,Z363⟩,⟨(R u120 (R u84 Z1240 84) 120),Z5982,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R u109 Z2121 109),(R Z6656 u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u120 Z3310 120)⟩,⟨⟨Z539,Z4955,Z539,Z539⟩,⟨Z1425,Z6144,Z1425,Z1425⟩,⟨(R u109 Z2314 109),Z6957,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5263,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1733 u42 42),(R (R Z6348 u16 16) u80 80),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2575,(R (R Z7410 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z283,Z4316,Z283,Z283⟩,⟨Z1133,(R (R Z5607 u63 63) u127 127),Z1133,Z1133⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6512 u92 92) u116 116),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2921 113),(R Z7513 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4769,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u93 Z1293 93),Z6034,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2185 106),(R (R Z6781 u16 16) u80 80),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3352⟩,⟨⟨Z560,Z5003,Z560,Z560⟩,⟨(R u93 Z1491 93),Z6188,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),(R (R Z7079 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3585⟩⟩,⟨⟨⟨Z148,Z3873,Z148,Z148⟩,⟨Z934,Z5434,Z934,Z934⟩,⟨(R Z1788 u39 39),Z6390,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R (R Z7428 u16 16) u80 80) u116 116),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z299,Z4402,Z299,Z299⟩,⟨Z1158,Z5693,Z1158,Z1158⟩,⟨Z1970,Z6558,Z1970,Z1970⟩,⟨Z3015,(R (R Z7635 u92 92) u104 104),Z3015,Z3015⟩⟩,⟨⟨Z465,Z4813,Z465,Z465⟩,⟨Z1350,(R Z6070 u104 104),Z1350,Z1350⟩,⟨Z2224,Z6849,Z2224,Z2224⟩,Z3428⟩,⟨⟨(R Z586 u16 16),Z5096,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6238,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2452,(R (R Z7189 u16 16) u80 80),Z2452,Z2452⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33185 ok33185)
