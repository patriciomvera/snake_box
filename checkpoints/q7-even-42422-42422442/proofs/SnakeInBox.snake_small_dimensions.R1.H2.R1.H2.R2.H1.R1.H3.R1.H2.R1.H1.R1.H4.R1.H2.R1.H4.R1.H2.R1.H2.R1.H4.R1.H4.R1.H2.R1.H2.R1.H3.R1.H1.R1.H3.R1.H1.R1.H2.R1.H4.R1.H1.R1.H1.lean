import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s23799 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 57349) (lf 57349)) (node (lf 8781505959233624260750) (lf 138551351017536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309199059) (lf 90169080578056) (lf 16309199059) (lf 16309199059)) (lf 13577312605488510795824)) (node (node (lf 13624270987) (lf 1409068) (lf 13624270987) (lf 13624270987)) (node (lf 135801968320663) (lf 747682759421771784) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 114358605185036) (lf 2056415) (lf 2056415)) (lf 66528440377399)) (node (node (lf 810733704834072708) (lf 2031736) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1040447) (lf 16845537300) (lf 1040447) (lf 1040447)) (node (lf 7047258181) (lf 7674728322658879438870) (lf 7047258181) (lf 7047258181)) (lf 1139548161054703836)) (node (node (lf 1324087980348203014) (lf 117659421818926) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 14027399365) (lf 1130534361507938372) (lf 14027399365) (lf 14027399365)) (node (lf 15906726059) (lf 134152767569976) (lf 15906726059) (lf 15906726059)) (lf 3391803))) (node (node (node (lf 4630618117) (lf 3441021) (lf 4630618117) (lf 4630618117)) (node (lf 1080969475564880044) (lf 9150666034429723279432) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 134704470204565) (lf 8560172030501967134728) (lf 134704470204565) (lf 134704470204565)) (lf 1085498367919390896)) (node (node (lf 918820095354028164) (lf 100067638165556) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8120705081) (lf 1130537656016338952) (lf 8120705081) (lf 8120705081)) (node (lf 8389369933) (lf 6789194530728616263694) (lf 8389369933) (lf 8389369933)) (lf 136905775440055)) (node (node (lf 117659959222418) (lf 139654889193596) (lf 117659959222418) (lf 117659959222418)) (node (lf 1613893) (lf 891802896575283236) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 7305739405685070168100) (lf 15369543845) (lf 15369543845)) (lf 3326211)) (node (node (lf 15772000427) (lf 9150485879449511854132) (lf 15772000427) (lf 15772000427)) (node (lf 44535388921869) (lf 1071971070926241872) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091627) (lf 8707908152260916215888) (lf 139104396091627) (lf 139104396091627)) (lf 3211591))) (node (node (node (lf 2617319431) (lf 138548935098396) (lf 2617319431) (lf 2617319431)) (node (lf 64324987297813) (lf 9372026965513663807564) (lf 64324987297813) (lf 64324987297813)) (node (lf 122609976533143) (lf 8781713103371979554824) (lf 122609976533143) (lf 122609976533143)) (lf 68727597867093)) (node (node (lf 1006739465) (lf 131953610063926) (lf 1006739465) (lf 1006739465)) (node (lf 11585104751533025017898) (lf 1130533258238197772) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 794719) (lf 7231799298206673846292) (lf 794719) (lf 794719)) (lf 66528440393785)) (node (node (lf 1279072873654419468) (lf 112161729380396) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1026937276964839556) (lf 1130537658029604902) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16577847527) (lf 127554355527716) (lf 16577847527) (lf 16577847527)) (lf 3375389)) (node (node (lf 130304007577765) (lf 9371810780636921724982) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 1130537662861443182) (lf 114912724033677) (lf 114912724033677)) (lf 9298240007368016167116) (lf 3359063))) (node (node (node (lf 13355901063) (lf 7822338307344378200092) (lf 13355901063) (lf 13355901063)) (node (lf 1499191) (lf 9372026969911710318676) (lf 1499191) (lf 1499191)) (node (lf 136354475983048) (lf 6493992581253686394892) (lf 136354475983048) (lf 136354475983048)) (lf 136905641205973)) (node (node (lf 10134659219) (lf 123158724870216) (lf 10134659219) (lf 10134659219)) (node (lf 4094074925) (lf 936833944174329870) (lf 4094074925) (lf 4094074925)) (node (lf 1843409) (lf 6493992586751244533782) (lf 1843409) (lf 1843409)) (lf 1121531563521933496)) (node (node (lf 1835200) (lf 6715425586424339398702) (lf 1835200) (lf 1835200)) (node (lf 57729796874311) (lf 1130538758212337712) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196226605860028488) (lf 8560172056890246201400) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3162407)) (node (node (lf 105015240155303) (lf 9371900852629469298742) (lf 105015240155303) (lf 105015240155303)) (node (lf 6510223433) (lf 7674485120582419595272) (lf 6510223433) (lf 6510223433)) (lf 140203773485231) (lf 3195235)))) (node (node (node (node (lf 1204357) (lf 3178869) (lf 1204357) (lf 1204357)) (node (lf 4362477615) (lf 9150548936441364922432) (lf 4362477615) (lf 4362477615)) (node (lf 1089988771796639890) (lf 6789194527430081380360) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 132507192107217)) (node (node (lf 3020136461) (lf 138550008840236) (lf 3020136461) (lf 3020136461)) (node (lf 9076626847213796245654) (lf 1130504670667014152) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728667) (lf 6493920524759159963662) (lf 1728667) (lf 1728667)) (lf 66528440148023)) (node (node (lf 954862087519248516) (lf 131955623329876) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819292335) (lf 882790749182656534) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 8560181045397803286550) (lf 7852564549) (lf 7852564549)) (lf 14093884496544365527102)) (node (node (lf 100617059360903) (lf 139649654702126) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595131529) (lf 16845930564) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 8560226106682844512324) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408193))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 3691421747) (lf 116561923440716) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 7674737322161552801800) (lf 65426780905495) (lf 65426780905495)) (lf 7986913395)) (node (node (lf 918828892453707908) (lf 1474612) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 136902151184565) (lf 698136016963354636) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305037) (lf 7305739393590442262542) (lf 15101305037) (lf 15101305037)) (lf 140204310323415)) (node (node (lf 3825393685) (lf 7527082324569524437036) (lf 3825393685) (lf 3825393685)) (node (lf 11953940565911115726917) (lf 1130504672680280102) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7047274567) (lf 101166076067876) (lf 7047274567) (lf 7047274567)) (lf 3482023)) (node (node (lf 1417261) (lf 8855355988668131672116) (lf 1417261) (lf 1417261)) (node (lf 59929625501773) (lf 13959913552) (lf 59929625501773) (lf 59929625501773)) (node (lf 139104127639725) (lf 134154378182736) (lf 139104127639725) (lf 139104127639725)) (lf 3457353))) (node (node (node (lf 4764852231) (lf 95667980976156) (lf 4764852231) (lf 4764852231)) (node (lf 134702591025331) (lf 136353669906516) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430150857) (lf 134149546344456) (lf 14430150857) (lf 14430150857)) (lf 68727329169461)) (node (node (lf 5435940873) (lf 109964048269376) (lf 5435940873) (lf 5435940873)) (node (lf 2056383) (lf 10403020812) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 7305649324896429572116) (lf 15101321431) (lf 15101321431)) (lf 1693419988264484920)) (node (node (lf 10537312397) (lf 131952938975276) (lf 10537312397) (lf 10537312397)) (node (lf 1468229559387742214) (lf 882802294390292528) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16577781927) (lf 114360350015526) (lf 16577781927) (lf 16577781927)) (lf 3490077)) (node (node (lf 1062946280693907620) (lf 9371846809433940754486) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886822541) (lf 16846340214) (lf 130305886822541) (lf 130305886822541)) (lf 9298226494919463764140) (lf 3391835))) (node (node (node (lf 598025) (lf 116558702215196) (lf 598025) (lf 598025)) (node (lf 65424767508503) (lf 9372026971011221946454) (lf 65424767508503) (lf 65424767508503)) (node (lf 761931) (lf 90169349013516) (lf 761931) (lf 761931)) (lf 139104664461493)) (node (node (lf 7748434236364146507923) (lf 139651399532616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107757) (lf 1071941932995690510) (lf 8389107757) (lf 8389107757)) (node (lf 942187) (lf 90170020102166) (lf 942187) (lf 942187)) (lf 2072827)) (node (node (lf 1315106070263595045) (lf 7822239238048180518958) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 44535120437257) (lf 1130511270958104632) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803301) (lf 7674737348549831868472) (lf 136905372803301) (lf 136905372803301)) (lf 3391789)) (node (node (lf 131404458762415) (lf 9372026953419035902006) (lf 131404458762415) (lf 131404458762415)) (node (lf 132505178579145) (lf 6493920521460625080328) (lf 132505178579145) (lf 132505178579145)) (lf 1144046262788374702) (lf 3342691)))) (node (node (node (node (lf 80273610948740) (lf 3342711) (lf 80273610948740) (lf 80273610948740)) (node (lf 7583834161) (lf 112163608428616) (lf 7583834161) (lf 7583834161)) (node (lf 12544200348022960848916) (lf 7305739390291907379208) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 132507191877809)) (node (node (lf 95118293049483) (lf 109962840309806) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737953558581) (lf 1130512367248523272) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 6493929531958414721038) (lf 1810525) (lf 1810525)) (lf 69826975031351)) (node (node (lf 450583) (lf 136353804124246) (lf 450583) (lf 450583)) (node (lf 11806208975238779568176) (lf 1130533258909286422) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 8707908120375079010326) (lf 16443580645) (lf 16443580645)) (lf 1148555360443547838)) (node (node (lf 100067236438150) (lf 7527091336166825705524) (lf 100067236438150) (lf 100067236438150)) (node (lf 8560226109437932765320) (lf 1130531063107223622) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792478765) (lf 129755526299716) (lf 68726792478765) (lf 68726792478765)) (lf 3522881))) (node (node (node (lf 10000375941) (lf 95667980976156) (lf 10000375941) (lf 10000375941)) (node (lf 16308936883) (lf 138552156323916) (lf 16308936883) (lf 16308936883)) (node (lf 16577650899) (lf 108860778528776) (lf 16577650899) (lf 16577650899)) (lf 16577880275)) (node (node (lf 122887) (lf 139650057355316) (lf 122887) (lf 122887)) (node (lf 136352328261814) (lf 792718755963994124) (lf 136352328261814) (lf 136352328261814)) (node (lf 16980353237) (lf 9076626824669780443150) (lf 16980353237) (lf 16980353237)) (lf 9372063017957968363734)) (node (node (lf 153935386165268) (lf 9371756731943835041836) (lf 153935386165268) (lf 153935386165268)) (node (lf 11953940565911115702276) (lf 1130512369261789222) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7449927719) (lf 8781532974780047196196) (lf 7449927719) (lf 7449927719)) (lf 3375377)) (node (node (lf 90673421238059478307651596) (lf 136351522422836) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827885064449117683724) (lf 1130537662458789992) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 132507057823917) (lf 3178833))) (node (node (node (lf 9597689991) (lf 98966515908636) (lf 9597689991) (lf 9597689991)) (node (lf 134702591025317) (lf 136355548954736) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711868617) (lf 6789041407241773760524) (lf 16711868617) (lf 16711868617)) (lf 136905641320661)) (node (node (lf 5436219405) (lf 123158187999296) (lf 5436219405) (lf 5436219405)) (node (lf 1400987) (lf 1130485979371716622) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348688) (lf 7674674278363839266836) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 136905775554745)) (node (node (lf 157234323701774) (lf 9371900847131911159852) (lf 157234323701774) (lf 157234323701774)) (node (lf 117661167575174) (lf 936845489918836784) (lf 117661167575174) (lf 117661167575174)) (node (lf 62129454227529) (lf 7674674293757002055728) (lf 62129454227529) (lf 62129454227529)) (lf 3440927)) (node (node (lf 1433647) (lf 9150503894947532996662) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 7674476113383164837896) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69826572574823) (lf 3375457))) (node (node (node (lf 109960357789828) (lf 138548935098396) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802102669491) (lf 9372081028500401651824) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765696389844770111562) (lf 7231952416195958210572) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 9298276040563618513076)) (node (node (lf 5704687637) (lf 131955086458956) (lf 5704687637) (lf 5704687637)) (node (lf 4362592303) (lf 1130485979774369812) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 7231952421693516349462) (lf 1990885) (lf 1990885)) (lf 2072701)) (node (node (lf 125906229502117) (lf 105564793733166) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 1130537659237564472) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117024664621465828) (lf 8781587028970692018232) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506479)) (node (node (lf 131403384971407) (lf 112163071557696) (lf 131403384971407) (lf 131403384971407)) (node (lf 131955422757064) (lf 6493929528659879837704) (lf 131955422757064) (lf 131955422757064)) (lf 62129856946281) (lf 3309929)))) (node (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 132504104607919) (lf 131954818023496) (lf 132504104607919) (lf 132504104607919)) (node (lf 16443482325) (lf 9076626821371245559816) (lf 16443482325) (lf 16443482325)) (lf 132506789224625)) (node (node (lf 112710479093893) (lf 131953073193006) (lf 112710479093893) (lf 112710479093893)) (node (lf 8120639543) (lf 1130531058946473992) (lf 8120639543) (lf 8120639543)) (node (lf 6510321693) (lf 7674521152677973508110) (lf 6510321693) (lf 6510321693)) (lf 136905775538359)) (node (node (lf 118209782145171) (lf 138554572243056) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187618913452080) (lf 10403102742) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906676933) (lf 7305658340891777351716) (lf 15906676933) (lf 15906676933)) (lf 3187075)) (node (node (lf 1400875) (lf 7822284277342989189172) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 16845946950) (lf 13758980235) (lf 13758980235)) (node (lf 68726792429645) (lf 9002947965552190685254) (lf 68726792429645) (lf 68726792429645)) (lf 3227973))) (node (node (node (lf 13221666949) (lf 109961632350236) (lf 13221666949) (lf 13221666949)) (node (lf 1089971177462849682) (lf 9298113888429124780108) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16577650887) (lf 9076734907762302648328) (lf 16577650887) (lf 16577650887)) (lf 68727597867123)) (node (node (lf 95667109314694) (lf 1490998) (lf 95667109314694) (lf 95667109314694)) (node (lf 499755) (lf 1130511268005314572) (lf 499755) (lf 499755)) (node (lf 16980353181) (lf 127552879132686) (lf 16980353181) (lf 16980353181)) (lf 9372063017957162926262)) (node (node (lf 1269907) (lf 9371765739143089799212) (lf 1269907) (lf 1269907)) (node (lf 1026937276964864197) (lf 1130531060959739942) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16040927463) (lf 108862657576996) (lf 16040927463) (lf 16040927463)) (lf 3178773)) (node (node (lf 95119232770189) (lf 9372062981116543303732) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 1130534364192292972) (lf 130305886871749) (lf 130305886871749)) (lf 139104127590605) (lf 3277139))) (node (node (node (lf 10134610055) (lf 7527172387765978988572) (lf 10134610055) (lf 10134610055)) (node (lf 1098979476296319140) (lf 139654620758136) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711950537) (lf 5534689831825006821388) (lf 16711950537) (lf 16711950537)) (lf 134706483601589)) (node (node (lf 1225023082331209736) (lf 112163608428616) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 4362575925) (lf 1130500273023090702) (lf 4362575925) (lf 4362575925)) (node (lf 193520556802128) (lf 8707908119275567382548) (lf 193520556802128) (lf 193520556802128)) (lf 16712114409)) (node (node (lf 15101075613) (lf 9372026947921477763116) (lf 15101075613) (lf 15101075613)) (node (lf 1646665) (lf 1130533260654116912) (lf 1646665) (lf 1646665)) (node (lf 13282196226605860044900) (lf 114361021104176) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195173)) (node (node (lf 61026049777679) (lf 136351656640566) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448841) (lf 5534662808028219293704) (lf 5436448841) (lf 5436448841)) (lf 132507192090799) (lf 3490145))) (node (node (node (lf 9597722763) (lf 100067101294636) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669479) (lf 698136016694919176) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 8707691942095406694412) (lf 2056413) (lf 2056413)) (lf 9298276040562678857908)) (node (node (lf 117108525670547) (lf 1736788) (lf 117108525670547) (lf 117108525670547)) (node (lf 516151) (lf 936833944576983060) (lf 516151) (lf 516151)) (node (lf 133056612319460) (lf 9002839852772854530070) (lf 133056612319460) (lf 133056612319460)) (lf 139104664527069)) (node (node (lf 125355869642884) (lf 112161863598126) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107132035271) (lf 936856485035114564) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117024664621449416) (lf 8781695115361749106744) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3391797)) (node (node (lf 8781505959783715651750) (lf 9298077853035035983936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 8559964864919107715080) (lf 1728595) (lf 1728595)) (lf 62129722695761) (lf 3244397))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3375473) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1450033) (lf 139650862661696) (lf 1450033) (lf 1450033)) (node (lf 16309215443) (lf 7674593206973476683784) (lf 16309215443) (lf 16309215443)) (lf 13577312605488242360368)) (node (node (lf 13624500363) (lf 116559775957036) (lf 13624500363) (lf 13624500363)) (node (lf 7010591510958326464662) (lf 1130494775062216712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826971) (lf 8707908114877520871436) (lf 1826971) (lf 1826971)) (lf 69827109511255)) (node (node (lf 954848892909928580) (lf 2064508) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575607) (lf 1130494776001740822) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 8560172038198548529174) (lf 7047258149) (lf 7047258149)) (lf 2089087)) (node (node (lf 1324114368627269638) (lf 131953073193006) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 128107132035269) (lf 1130537660042870852) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 7674737355146901635140) (lf 16040943819) (lf 16040943819)) (lf 3506491))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 131954281685166) (lf 9298239987019668127816) (lf 131954281685166) (lf 131954281685166)) (node (lf 9003002017000365523092) (lf 8707745983091911983112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1085498367650955440)) (node (node (lf 918828891447050372) (lf 105565196386356) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106115288719541) (lf 1130538755527983112) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241755165) (lf 7674638246268285353998) (lf 6241755165) (lf 6241755165)) (lf 136905775308983)) (node (node (lf 963870385950048390) (lf 6715398563727063498796) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 46734412161093) (lf 16845668388) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 8560118002699601379364) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 11745452171) (lf 112162266251316) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140421) (lf 1130534362313244752) (lf 51132727140421) (lf 51132727140421)) (node (lf 132507057873101) (lf 127557308317776) (lf 132507057873101) (lf 132507057873101)) (lf 3227975))) (node (node (node (lf 4764803079) (lf 7379472334386467536924) (lf 4764803079) (lf 4764803079)) (node (lf 93091568025198314593222676) (lf 9298276018015710412876) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116066455) (lf 9003074032256896827400) (lf 135804116066455) (lf 135804116066455)) (lf 68727597867061)) (node (node (lf 3288457229) (lf 136351656640566) (lf 3288457229) (lf 3288457229)) (node (lf 1564851) (lf 1130534357749841932) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 7674521155976508391444) (lf 8523604055) (lf 8523604055)) (lf 66528440295481)) (node (node (lf 1279072875734867988) (lf 9150503889449974857772) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1630279) (lf 1130538757541249062) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 129753378816036) (lf 16040911047) (lf 16040911047)) (lf 3391773)) (node (node (lf 130304007577741) (lf 109963377180726) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 1130538762373087342) (lf 130306155323533) (lf 130306155323533)) (lf 9298240007368016167084) (lf 3424599))) (node (node (node (lf 13356032135) (lf 7896125283639350624284) (lf 13356032135) (lf 13356032135)) (node (lf 31339772796967) (lf 9298276022413756923988) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354475966664) (lf 6789140486433576091660) (lf 136354475966664) (lf 136354475966664)) (lf 136905641205941)) (node (node (lf 12013707411) (lf 131954818023496) (lf 12013707411) (lf 12013707411)) (node (lf 4094074909) (lf 1130517865209397262) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 7231862349700968775702) (lf 843877) (lf 843877)) (lf 2056315)) (node (node (lf 15033958556) (lf 7527082325669036064814) (lf 15033958556) (lf 15033958556)) (node (lf 44535120453641) (lf 11812429872) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803303) (lf 8707746009480191049784) (lf 136905372803303) (lf 136905372803303)) (lf 3211559)) (node (node (lf 97318524477583) (lf 8855401025763917086774) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965257) (lf 8707502788712033533960) (lf 7583965257) (lf 7583965257)) (lf 140203773452463) (lf 3228003)))) (node (node (node (node (lf 1138823) (lf 3195253) (lf 1138823) (lf 1138823)) (node (lf 7583703087) (lf 9371909865326282195008) (lf 7583703087) (lf 7583703087)) (node (lf 1744981) (lf 7674638242969750470664) (lf 1744981) (lf 1744981)) (lf 132507192107185)) (node (node (lf 5167620109) (lf 139649520484396) (lf 5167620109) (lf 5167620109)) (node (lf 9076653869361651826838) (lf 882790748243132424) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056395) (lf 7674512145478718750734) (lf 2056395) (lf 2056395)) (lf 69826975260759)) (node (node (lf 1237015) (lf 136353669906516) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 936833944711200790) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 108861718052886) (lf 7852564517) (lf 7852564517)) (lf 140204310388927)) (node (node (lf 127005875364007) (lf 9372062977818008420398) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638077641) (lf 936857584546742342) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 9002947964452679057476) (lf 1941613) (lf 1941613)) (lf 3440961))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 11289920813158069854226) (lf 117661435084876) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12617996332616565440534) (lf 8560181037701221892104) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 16577896691)) (node (node (lf 1171471) (lf 116560312827956) (lf 1171471) (lf 1171471)) (node (lf 105565532897460) (lf 698139315498287116) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980386013) (lf 7674674275065304383502) (lf 16980386013) (lf 16980386013)) (lf 140204310323383)) (node (node (lf 3825393673) (lf 98967589650476) (lf 3825393673) (lf 3825393673)) (node (lf 11953868503918762827780) (lf 882796796832153638) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7047274535) (lf 7305793448880598712356) (lf 7047274535) (lf 7047274535)) (lf 3514795)) (node (node (lf 59926672416805) (lf 9298077846437966217268) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 16846028880) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 135253889826896) (lf 130307900154029) (lf 130307900154029)) (lf 3244363))) (node (node (node (lf 2617434119) (lf 9371729701549977747484) (lf 2617434119) (lf 2617434119)) (node (lf 99517816152213) (lf 138552693194836) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711868629) (lf 135249057988616) (lf 16711868629) (lf 16711868629)) (lf 112434676557187077582389332)) (node (node (lf 5436219407) (lf 112163071557696) (lf 5436219407) (lf 5436219407)) (node (lf 1466539) (lf 16845471756) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 8560027921910960783380) (lf 17114603743) (lf 17114603743)) (lf 1693419988130267192)) (node (node (lf 14832345229) (lf 136350985551916) (lf 14832345229) (lf 14832345229)) (node (lf 118210990497927) (lf 1130511270421233712) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 8707908129171172032550) (lf 15503777959) (lf 15503777959)) (lf 3522845)) (node (node (lf 1062946280693907596) (lf 112162400469046) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898132676) (lf 5239505895649074839560) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9298240007367613317292) (lf 3440987))) (node (node (node (lf 9195012228) (lf 117658213859356) (lf 9195012228) (lf 9195012228)) (node (lf 65424633159703) (lf 9372062999808240975958) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007709) (lf 6789194529629104635916) (lf 1007709) (lf 1007709)) (lf 139104664330421)) (node (node (lf 1220629) (lf 1671244) (lf 1220629) (lf 1220629)) (node (lf 8389107741) (lf 1130534357884059662) (lf 8389107741) (lf 8389107741)) (node (lf 1594336947366314084) (lf 91269531746326) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 2089211)) (node (node (lf 1315106069726666756) (lf 9150404811357684154414) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 57729259970569) (lf 1130512370469748792) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 108863999754296) (lf 132506789388489) (lf 132506789388489)) (lf 3457325)) (node (node (lf 131403519221903) (lf 9298276005921082507318) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353741) (lf 6789068426640514777096) (lf 132506252353741) (lf 132506252353741)) (lf 1144046262788341934) (lf 3178857)))) (node (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 11216124835161333678124) (lf 8855355999663247949896) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12544308438262509879316) (lf 7674674271766769500168) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 132507057856721)) (node (node (lf 112710479093899) (lf 112161863598126) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825655861) (lf 936833943771676680) (lf 3825655861) (lf 3825655861)) (node (lf 6510321749) (lf 6789077437138304417806) (lf 6510321749) (lf 6510321749)) (lf 113038991888536552793096246)) (node (node (lf 712727) (lf 139652339056726) (lf 712727) (lf 712727)) (node (lf 1441187619047702584) (lf 1130534358420930582) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 127553416003606) (lf 15638241477) (lf 15638241477)) (lf 1148555359906676926)) (node (node (lf 126455515504774) (lf 100067638165556) (lf 126455515504774) (lf 126455515504774)) (node (lf 7181279307) (lf 1071965573368102982) (lf 7181279307) (lf 7181279307)) (node (lf 68727060930637) (lf 134153572876356) (lf 68727060930637) (lf 68727060930637)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 98966515908636) (lf 11074117765) (lf 11074117765)) (node (lf 12282388627) (lf 139651667968076) (lf 12282388627) (lf 12282388627)) (node (lf 14430134423) (lf 8560226073697495678984) (lf 14430134423) (lf 14430134423)) (lf 16577880243)) (node (node (lf 385039) (lf 105565330604086) (lf 385039) (lf 385039)) (node (lf 136352328261812) (lf 1130500272888872972) (lf 136352328261812) (lf 136352328261812)) (node (lf 14832803997) (lf 101164599672846) (lf 14832803997) (lf 14832803997)) (lf 9372063017957968363702)) (node (node (lf 153935386165256) (lf 100067101294636) (lf 153935386165256) (lf 153935386165256)) (node (lf 117111747322053) (lf 936839992360697894) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798663) (lf 8560181053094384680996) (lf 7986798663) (lf 7986798663)) (lf 3457297)) (node (node (lf 90673421238059478307602444) (lf 138550545711156) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 1130538761970434152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104396091597) (lf 3211601))) (node (node (node (lf 10134560903) (lf 7527091322972686172188) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025301) (lf 138554572243056) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101239497) (lf 7674485122781442850828) (lf 15101239497) (lf 15101239497)) (lf 136905641320629)) (node (node (lf 5436219401) (lf 131954281152576) (lf 5436219401) (lf 5436219401)) (node (lf 2056363) (lf 738675560569667598) (lf 2056363) (lf 2056363)) (node (lf 193520556818524) (lf 101165002326036) (lf 193520556818524) (lf 193520556818524)) (lf 16712130793)) (node (node (lf 157236471185422) (lf 9150548925446248644652) (lf 157236471185422) (lf 157236471185422)) (node (lf 126457260597382) (lf 1130517867491098672) (lf 126457260597382) (lf 126457260597382)) (node (lf 66527500738633) (lf 9076626843361478115376) (lf 66527500738633) (lf 66527500738633)) (lf 3473695)) (node (node (lf 26941189316623) (lf 9298077847537477845046) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 8707493781512778776584) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826572574767) (lf 3408225))) (node (node (node (lf 13422895238) (lf 139648446742556) (lf 13422895238) (lf 13422895238)) (node (lf 105015777091751) (lf 9372081032898448162936) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827037) (lf 7305739392490930634764) (lf 1827037) (lf 1827037)) (lf 9298276040563618382004)) (node (node (lf 46732801187861) (lf 136353133035596) (lf 46732801187861) (lf 46732801187861)) (node (lf 532543) (lf 1130494775867523092) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 7674674279463350894614) (lf 1925351) (lf 1925351)) (lf 14020088513050675347548)) (node (node (lf 125906229436549) (lf 9371810776238875213870) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512069) (lf 16845832248) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110461640) (lf 9076734934150581715000) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178801)) (node (node (lf 131403384938639) (lf 7822338327135587500096) (lf 131403384938639) (lf 131403384938639)) (node (lf 131956429430988) (lf 6789077433839769534472) (lf 131956429430988) (lf 131956429430988)) (lf 62129856946257) (lf 3342697)))) (node (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 132504104607917) (lf 138551887888456) (lf 132504104607917) (lf 132504104607917)) (node (lf 16443416773) (lf 101164197019656) (lf 16443416773) (lf 16443416773)) (lf 1085498367919587536)) (node (node (lf 112711552835717) (lf 136351119769646) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362543157) (lf 1130533257969762312) (lf 4362543157) (lf 4362543157)) (node (lf 6241820749) (lf 8559964868217642598414) (lf 6241820749) (lf 6241820749)) (lf 140204444672231)) (node (node (lf 118209782145159) (lf 139654083887216) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575601) (lf 16845553686) (lf 12953575601) (lf 12953575601)) (node (lf 15906676901) (lf 91270471270436) (lf 15906676901) (lf 15906676901)) (lf 3195139)) (node (node (lf 3154485291) (lf 9150449850652492824628) (lf 3154485291) (lf 3154485291)) (node (lf 128656552321162) (lf 1044949473161969744) (lf 128656552321162) (lf 128656552321162)) (node (lf 68726792233005) (lf 114362497499206) (lf 68726792233005) (lf 68726792233005)) (lf 3293509))) (node (node (node (lf 13221798021) (lf 112160655638556) (lf 13221798021) (lf 13221798021)) (node (lf 1482805) (lf 9298122895628379537484) (lf 1482805) (lf 1482805)) (node (lf 14430036119) (lf 114358336749576) (lf 14430036119) (lf 14430036119)) (lf 68727329415253)) (node (node (lf 11678113930) (lf 116560447045686) (lf 11678113930) (lf 11678113930)) (node (lf 516147) (lf 936833944040112140) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 130851414065166) (lf 1826911) (lf 1826911)) (lf 9372058511608756486326)) (node (node (lf 1269899) (lf 105564659515436) (lf 1269899) (lf 1269899)) (node (lf 954875284611965060) (lf 1130533259983028262) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16577798375) (lf 114360215797796) (lf 16577798375) (lf 16577798375)) (lf 3375385)) (node (node (lf 130303739125925) (lf 105565330604086) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 1130537662727225452) (lf 112713566560397) (lf 112713566560397)) (lf 139104127590573) (lf 3391829))) (node (node (node (lf 11208351879) (lf 109961632350236) (lf 11208351879) (lf 11208351879)) (node (lf 1098979476296319124) (lf 139654889193596) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123159665344712) (lf 6789068428839538032652) (lf 123159665344712) (lf 123159665344712)) (lf 139104933028069)) (node (node (lf 1204243) (lf 1638472) (lf 1204243) (lf 1204243)) (node (lf 4362575917) (lf 882790748645785614) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 127553281785876) (lf 1843423) (lf 1843423)) (lf 136905641238713)) (node (node (lf 1573020) (lf 9298276000423524368428) (lf 1573020) (lf 1573020)) (node (lf 44535120453701) (lf 1071953478740197424) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282160193960349040712) (lf 134152230699056) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227941)) (node (node (lf 91276186993368266130636814) (lf 138550679928886) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192781) (lf 6051171642093026263048) (lf 62128917192781) (lf 62128917192781)) (lf 140203907735783) (lf 3514795))) (node (node (node (lf 11476770955) (lf 105564659515436) (lf 11476770955) (lf 11476770955)) (node (lf 100617327796375) (lf 1130481580922486792) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810587) (lf 9076626823570268815372) (lf 1810587) (lf 1810587)) (lf 2023543)) (node (node (lf 99516339626117) (lf 1753174) (lf 99516339626117) (lf 99516339626117)) (node (lf 8523341879) (lf 1130531059751780372) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 9076626829067826954262) (lf 1876069) (lf 1876069)) (lf 139105000128748)) (node (node (lf 125356406513796) (lf 7822338317239982850094) (lf 125356406513796) (lf 125356406513796)) (node (lf 15638012103) (lf 1130531062973005892) (lf 15638012103) (lf 15638012103)) (node (lf 7449976939) (lf 9003056044246666379320) (lf 7449976939) (lf 7449976939)) (lf 3359031)) (node (node (lf 8781442908838841073806) (lf 116561118134336) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 8707538817509052563464) (lf 5839167571) (lf 5839167571)) (lf 62129722695729) (lf 3211631))))) (node (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 35737416622125) (lf 9150539929242110165056) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 8707610875103090622472) (lf 14430134419) (lf 14430134419)) (lf 13577312604388730732592)) (node (node (lf 7453250302387237781643) (lf 131952938975276) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653869361651925158) (lf 792718755695558664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728715) (lf 127552744914956) (lf 1728715) (lf 1728715)) (lf 69827109511223)) (node (node (lf 954862087519248530) (lf 2080894) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953575599) (lf 792718756635082774) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 107762206408726) (lf 7315693637) (lf 7315693637)) (lf 69826975227999)) (node (node (lf 1324114369164140550) (lf 136351119769646) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 15638012101) (lf 1107993270875504708) (lf 15638012101) (lf 15638012101)) (node (lf 16040943787) (lf 8560181070686570725444) (lf 16040943787) (lf 16040943787)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 131954281685164) (lf 9298276015816687157320) (lf 131954281685164) (lf 131954281685164)) (node (lf 1761367) (lf 9002893888271801679880) (lf 1761367) (lf 1761367)) (lf 1085497268139327664)) (node (node (lf 918828892453707914) (lf 109963242962996) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 136901614297269) (lf 10402988040) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389369885) (lf 96766553096206) (lf 8389369885) (lf 8389369885)) (lf 140204310421719)) (node (node (lf 117659959222406) (lf 95669054717996) (lf 117659959222406) (lf 117659959222406)) (node (lf 55531042086981) (lf 792724804284579878) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449944167) (lf 8707691955289546227748) (lf 7449944167) (lf 7449944167)) (lf 3416479)) (node (node (lf 15772016811) (lf 7822338320538517733428) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162629) (lf 1130537660848177232) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873069) (lf 129756331606096) (lf 132507057873069) (lf 132507057873069)) (lf 3293511))) (node (node (node (lf 1543626759) (lf 94568469331996) (lf 1543626759) (lf 1543626759)) (node (lf 101716973740197) (lf 117661971955796) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 129751499767816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 66528305913909)) (node (node (lf 5435940877) (lf 138550679928886) (lf 5435940877) (lf 5435940877)) (node (lf 1564843) (lf 1130537656284774412) (lf 1564843) (lf 1564843)) (node (lf 778327) (lf 82473304375316) (lf 778327) (lf 778327)) (lf 66528306077753)) (node (node (lf 1279072875734867980) (lf 116559775957036) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1468229558448218118) (lf 16845684774) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16040911015) (lf 9002839861568947552294) (lf 16040911015) (lf 16040911015)) (lf 3440925)) (node (node (lf 130303739076749) (lf 9150485880549023481910) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629957) (lf 16846274670) (lf 130306960629957) (lf 130306960629957)) (lf 8855504637150434525356) (lf 3490135))) (node (node (node (lf 7305658333200028598407) (lf 9150503880653881835548) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772698647) (lf 9372081013107238862932) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 7305649320498383061004) (lf 778333) (lf 778333)) (lf 136905641074869)) (node (node (lf 14161191059) (lf 136352864600136) (lf 14161191059) (lf 14161191059)) (node (lf 8389107765) (lf 1044920335231418382) (lf 8389107765) (lf 8389107765)) (node (lf 876645) (lf 7305649325995941199894) (lf 876645) (lf 876645)) (lf 1024123)) (node (node (lf 29140078338053) (lf 98967723868206) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259986953) (lf 16845766704) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 9002893914660080746552) (lf 132506789404873) (lf 132506789404873)) (lf 3309863)) (node (node (lf 131403519221927) (lf 9150666024534118629430) (lf 131403519221927) (lf 131403519221927)) (node (lf 7584096337) (lf 9002650693891923230728) (lf 7584096337) (lf 7584096337)) (lf 1144046262788374758) (lf 3260771)))) (node (node (node (node (lf 1204359) (lf 3162487) (lf 1204359) (lf 1204359)) (node (lf 4362477613) (lf 9298276011418640646208) (lf 4362477613) (lf 4362477613)) (node (lf 64327135158341) (lf 96766150443016) (lf 64327135158341) (lf 64327135158341)) (lf 132507192074449)) (node (node (lf 5167751181) (lf 100067235512366) (lf 5167751181) (lf 5167751181)) (node (lf 9076653868811560468630) (lf 1130511267736879112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1663131) (lf 9002677718788222386190) (lf 1663131) (lf 1663131)) (lf 69826975260727)) (node (node (lf 188435) (lf 138552693194836) (lf 188435) (lf 188435)) (node (lf 17114325167) (lf 1130517865746268182) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 8560226081394077073430) (lf 6778560549) (lf 6778560549)) (lf 1148555360443678942)) (node (node (lf 127005338427527) (lf 9372080992216517935150) (lf 127005338427527) (lf 127005338427527)) (node (lf 14027399305) (lf 1130517868967493702) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930667) (lf 114362363281476) (lf 68727060930667) (lf 68727060930667)) (lf 3473729))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 12282405043) (lf 131955086458956) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672278) (lf 8707754990291166740488) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16443662547)) (node (node (lf 122891) (lf 136351522422836) (lf 122891) (lf 122891)) (node (lf 1116998273120780468) (lf 1130485979237498892) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101304989) (lf 8560117990604973473806) (lf 15101304989) (lf 15101304989)) (lf 140204310192311)) (node (node (lf 3825377289) (lf 8855247897879028072492) (lf 3825377289) (lf 3825377289)) (node (lf 11953940561512800755716) (lf 1130511269750145062) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7986864231) (lf 8560172045895129923620) (lf 7986864231) (lf 7986864231)) (lf 3547567)) (node (node (lf 59926403915789) (lf 116560312827956) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 1130533264412213352) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 135255500439656) (lf 139104396091621) (lf 139104396091621)) (lf 3391821))) (node (node (node (lf 4764917767) (lf 7379508363183486566428) (lf 4764917767) (lf 4764917767)) (node (lf 134702322573461) (lf 139652204838996) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101255881) (lf 5534662810227242549260) (lf 15101255881) (lf 15101255881)) (lf 112434528969722038816768052)) (node (node (lf 3288440841) (lf 1572928) (lf 3288440841) (lf 3288440841)) (node (lf 1466523) (lf 698139315632504846) (lf 1466523) (lf 1466523)) (node (lf 17114587351) (lf 7674638249566820237332) (lf 17114587351) (lf 17114587351)) (lf 136905775554793)) (node (node (lf 990878240020267148) (lf 138550008840236) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127007083520135) (lf 891809493645049904) (lf 127007083520135) (lf 127007083520135)) (node (lf 9076870068535266164902) (lf 127554489745446) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359007)) (node (node (lf 1062944631225090188) (lf 7822338321638029361206) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117504253868195217548) (lf 6493884492663606050824) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1957999) (lf 3490139))) (node (node (node (lf 109960357789828) (lf 131951865233436) (lf 109960357789828) (lf 109960357789828)) (node (lf 93696104730989123407855638) (lf 9298276037806919712880) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778323) (lf 7674638245168773726220) (lf 778323) (lf 778323)) (lf 134705544077493)) (node (node (lf 3557007381) (lf 116561923440716) (lf 3557007381) (lf 3557007381)) (node (lf 1564735) (lf 10403037198) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 6789194535126662774806) (lf 1892581) (lf 1892581)) (lf 2056435)) (node (node (lf 1315106070263537668) (lf 9297978763947629002798) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 57729796874249) (lf 1130533261190987832) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803273) (lf 8560226100085774745656) (lf 136905372803273) (lf 136905372803273)) (lf 3359023)) (node (node (lf 96218744414351) (lf 9372062982216054931510) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353737) (lf 7674512142180183867400) (lf 132506252353737) (lf 132506252353737)) (lf 1144045712696983726) (lf 3211625)))) (node (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 106114751783085) (lf 117661166649416) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916741) (lf 8560117987306438590472) (lf 14295916741) (lf 14295916741)) (lf 132507057856689)) (node (node (lf 112711552835723) (lf 1425454) (lf 112711552835723) (lf 112711552835723)) (node (lf 66524279136309) (lf 1130517864806744072) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321741) (lf 7231799294908138962958) (lf 6510321741) (lf 6510321741)) (lf 140204444672243)) (node (node (lf 5838921751) (lf 136354475212896) (lf 5838921751) (lf 5838921751)) (node (lf 1441187619047702576) (lf 1130537656955863062) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241445) (lf 129752439291926) (lf 15638241445) (lf 15638241445)) (lf 9408965512754617893054)) (node (node (lf 126456052375686) (lf 9150404814656219037748) (lf 126456052375686) (lf 126456052375686)) (node (lf 1486246156249423882) (lf 1130537660177088582) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 68727060930605) (lf 8560226107782356140102) (lf 68727060930605) (lf 68727060930605)) (lf 3178821))) (node (node (node (lf 13221601413) (lf 100066027552796) (lf 13221601413) (lf 13221601413)) (node (lf 16308953267) (lf 7896161338824648720460) (lf 16308953267) (lf 16308953267)) (node (lf 14967038151) (lf 8707800026287440527368) (lf 14967038151) (lf 14967038151)) (lf 9224480056519836713138)) (node (node (lf 95667109314694) (lf 109963377180726) (lf 95667109314694) (lf 95667109314694)) (node (lf 516157) (lf 1130504670935449612) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 108861181181966) (lf 16980353229) (lf 16980353229)) (lf 9372063017957968232630)) (node (node (lf 153935386148872) (lf 7896026213243641315372) (lf 153935386148872) (lf 153935386148872)) (node (lf 125907840344261) (lf 1130517866820010022) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 8707755005684329529380) (lf 7986798631) (lf 7986798631)) (lf 3490065)) (node (node (lf 97318390292645) (lf 139650057355316) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114897932) (lf 15570526312) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139104396091565) (lf 3244369))) (node (node (node (lf 11208302727) (lf 100066027552796) (lf 11208302727) (lf 11208302727)) (node (lf 134702322458773) (lf 139654083887216) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711950549) (lf 8707502790911056789516) (lf 16711950549) (lf 16711950549)) (lf 139104664576213)) (node (node (lf 1225005487863463944) (lf 136352327729216) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 2056347) (lf 747682759824424974) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348688) (lf 107762072190996) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 136905775456441)) (node (node (lf 157236471513110) (lf 9371909854331165917228) (lf 157236471513110) (lf 157236471513110)) (node (lf 1035945575462789254) (lf 1044931880975925296) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66528037642313) (lf 101166881374256) (lf 66528037642313) (lf 66528037642313)) (lf 3490079)) (node (node (lf 61026184060967) (lf 116560447045686) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898083468) (lf 76974940848136) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13503521126143666995246) (lf 3440993))) (node (node (node (lf 13422895236) (lf 95669054717996) (lf 13422895236) (lf 13422895236)) (node (lf 135802505339063) (lf 698134917183275016) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810643) (lf 7674674273965792755724) (lf 1810643) (lf 1810643)) (lf 9150688575524852891828)) (node (node (lf 83418980840616371454885892) (lf 138552156323916) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8523358271) (lf 1130500273425743892) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 8707691947592964833302) (lf 1990887) (lf 1990887)) (lf 14020088513050675216444)) (node (node (lf 98967590576260) (lf 7527172397661583638574) (lf 98967590576260) (lf 98967590576260)) (node (lf 128106595147973) (lf 891820488761327684) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425608) (lf 114361557975096) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3244337)) (node (node (lf 131404458745999) (lf 7896125303430559924288) (lf 131404458745999) (lf 131404458745999)) (node (lf 131956429430984) (lf 7231799291609604079624) (lf 131956429430984) (lf 131956429430984)) (lf 62129856913489) (lf 3178861)))) (node (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 105564995961004) (lf 139651399532616) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295802005) (lf 7305793433487435923464) (lf 14295802005) (lf 14295802005)) (lf 1085498367919587504)) (node (node (lf 112711552966797) (lf 138550143057966) (lf 112711552966797) (lf 112711552966797)) (node (lf 66524816023605) (lf 1071941932593037320) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369941) (lf 82472901722126) (lf 8389369941) (lf 8389369941)) (lf 140204444672215)) (node (node (lf 100065692762246) (lf 138555109113976) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953526449) (lf 792723704772952100) (lf 12953526449) (lf 12953526449)) (node (lf 16443547845) (lf 96768029491236) (lf 16443547845) (lf 16443547845)) (lf 3219847)) (node (node (lf 11745468587) (lf 9298023803242437673012) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 1130531063778312272) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630630988) (lf 8707908146763358076998) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3342661))) (node (node (node (lf 1105927) (lf 1277980) (lf 1105927) (lf 1105927)) (node (lf 31339638464533) (lf 9150666036628746534988) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577650839) (lf 8707908112678497615880) (lf 16577650839) (lf 16577650839)) (lf 68727329415221)) (node (node (lf 11678113926) (lf 117659958689846) (lf 11678113926) (lf 11678113926)) (node (lf 516139) (lf 1130517865075179532) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 134149948997646) (lf 6510338135) (lf 6510338135)) (lf 2039929)) (node (node (lf 1286173) (lf 7527172396562072010796) (lf 1286173) (lf 1286173)) (node (lf 1026932878649892996) (lf 1071947981182058534) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638257863) (lf 8707908128071660404772) (lf 15638257863) (lf 15638257863)) (lf 3408153)) (node (node (lf 130303739125901) (lf 7896071254737473241142) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 15838961772) (lf 130305886871693) (lf 130305886871693)) (lf 130307497500845) (lf 3424597))) (node (node (node (lf 13355835527) (lf 7822320292945868685340) (lf 13355835527) (lf 13355835527)) (node (lf 1098977826827436180) (lf 9150666041026793046100) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136354475983060) (lf 81373255860236) (lf 136354475983060) (lf 136354475983060)) (lf 139104933028053)) (node (node (lf 1543675923) (lf 116561655005256) (lf 1543675923) (lf 1543675923)) (node (lf 4362575901) (lf 1130511268139532302) (lf 4362575901) (lf 4362575901)) (node (lf 1843421) (lf 134150351650836) (lf 1843421) (lf 1843421)) (lf 16712114361)) (node (node (lf 1835164) (lf 9372062976718496792620) (lf 1835164) (lf 1835164)) (node (lf 57729259987013) (lf 1130534360165761072) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757368004680) (lf 7305793459875714990136) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3309861)) (node (node (lf 91277957943850287122169870) (lf 139650191573046) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510223437) (lf 6493893499862860808200) (lf 6510223437) (lf 6510223437)) (lf 132507192058031) (lf 3539297))) (node (node (node (lf 13624254603) (lf 109962706092076) (lf 13624254603) (lf 13624254603)) (node (lf 135801968418967) (lf 1130484879457419272) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827027) (lf 101164465455116) (lf 1827027) (lf 1827027)) (lf 69827109511283)) (node (node (lf 117108525670533) (lf 1835104) (lf 117108525670533) (lf 117108525670533)) (node (lf 516143) (lf 1130533258775068692) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 101165136543766) (lf 7315726437) (lf 7315726437)) (lf 139105000128732)) (node (node (lf 1026919682631049348) (lf 9150503890549486485550) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13490512009) (lf 1130533261996294212) (lf 13490512009) (lf 13490512009)) (node (lf 16040960235) (lf 127555697705016) (lf 16040960235) (lf 16040960235)) (lf 3424567)) (node (node (lf 8781505959783715651726) (lf 131954281152576) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12470512451469814947858) (lf 82472499068936) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 62129722499121) (lf 3244399))))) (node (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 3288719405) (lf 9298113881832055013440) (lf 3288719405) (lf 3288719405)) (node (lf 16309182611) (lf 91268592222216) (lf 16309182611) (lf 16309182611)) (lf 132507192107241)) (node (node (lf 1155085) (lf 136350985551916) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925142) (lf 1130500272620437512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 5534689832924518449166) (lf 2056403) (lf 2056403)) (lf 66528440279127)) (node (node (lf 954862087049461892) (lf 123159530176596) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114341567) (lf 1130500273559961622) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 7674737329858134196246) (lf 7315693605) (lf 7315693605)) (lf 14093884496544902398014)) (node (node (lf 10847144912193109417990) (lf 138550143057966) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13490495625) (lf 1130538759554515012) (lf 13490495625) (lf 13490495625)) (node (lf 15772246187) (lf 108864805060676) (lf 15772246187) (lf 15772246187)) (lf 3375425))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 9372081006510169096264) (lf 1466419) (lf 1466419)) (node (lf 65426781003799) (lf 107761266884616) (lf 65426781003799) (lf 65426781003799)) (lf 1990771)) (node (node (lf 7527046286980775231620) (lf 112162266251316) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 136902151184567) (lf 16845438984) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305045) (lf 7231952417295469838350) (lf 15101305045) (lf 15101305045)) (lf 140204310421687)) (node (node (lf 1543675913) (lf 9371729710346070769708) (lf 1543675913) (lf 1543675913)) (node (lf 46734412128261) (lf 1130500274633703462) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986815079) (lf 9002839860469435924516) (lf 7986815079) (lf 7986815079)) (lf 3449251)) (node (node (lf 1053937981860438154) (lf 7896125296833490157620) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 44535388872717) (lf 1130538760359821392) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 130855843250256) (lf 139104127639757) (lf 139104127639757)) (lf 3342663))) (node (node (node (lf 2617368583) (lf 6641611578635998052380) (lf 2617368583) (lf 2617368583)) (node (lf 101716973740181) (lf 131955623329876) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101255893) (lf 130851011411976) (lf 15101255893) (lf 15101255893)) (lf 68727329300533)) (node (node (lf 3288457225) (lf 139650191573046) (lf 3288457225) (lf 3288457225)) (node (lf 1564827) (lf 1130538755796418572) (lf 1564827) (lf 1564827)) (node (lf 1040479) (lf 6789140490831622602772) (lf 1040479) (lf 1040479)) (lf 1693419988264583224)) (node (node (lf 10478164998020038557708) (lf 117659287601196) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12027736550504451858438) (lf 1130504673351368752) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16577781959) (lf 108862791794726) (lf 16577781959) (lf 16577781959)) (lf 3473693)) (node (node (lf 792728653582860428) (lf 9298059833138968330294) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793800333) (lf 16846323828) (lf 121509793800333) (lf 121509793800333)) (lf 9298240007368015970476) (lf 3359067))) (node (node (node (lf 1122313) (lf 9298077833243826683932) (lf 1122313) (lf 1122313)) (node (lf 65424767508519) (lf 9150666042126304673878) (lf 65424767508519) (lf 65424767508519)) (node (lf 761939) (lf 8560027917512914272268) (lf 761939) (lf 761939)) (lf 139104664461525)) (node (node (lf 12013723795) (lf 138551887888456) (lf 12013723795) (lf 12013723795)) (node (lf 4094009373) (lf 1130533258372415502) (lf 4094009373) (lf 4094009373)) (node (lf 942181) (lf 8560027923010472411158) (lf 942181) (lf 942181)) (lf 1040507)) (node (node (lf 55528894341157) (lf 100067235512366) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874309) (lf 882806692436803640) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 107764488110136) (lf 136904835915977) (lf 136904835915977)) (lf 3326247)) (node (node (lf 105015240155279) (lf 9298239977124063477814) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716473473078755400) (lf 78074452492296) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 1080995317913796782) (lf 3309923)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 7583703085) (lf 9372062987713613070400) (lf 7583703085) (lf 7583703085)) (node (lf 64327135043605) (lf 7231952413996934955016) (lf 64327135043605) (lf 64327135043605)) (lf 132507192074417)) (node (node (lf 42334217805837) (lf 105564793733166) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515577) (lf 891797947497889800) (lf 1515577) (lf 1515577)) (node (lf 9224371956932425629850) (lf 6124994650483552600078) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 65428660084791)) (node (node (lf 188423) (lf 139652204838996) (lf 188423) (lf 188423)) (node (lf 1581121) (lf 1130531059885998102) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 114359276273686) (lf 15906709733) (lf 15906709733)) (lf 1148555360443678910)) (node (node (lf 127005875298439) (lf 7084369478396991160372) (lf 127005875298439) (lf 127005875298439)) (node (lf 15638012041) (lf 1044943975603830854) (lf 15638012041) (lf 15638012041)) (node (lf 68726792478797) (lf 127556503011396) (lf 68726792478797) (lf 68726792478797)) (lf 3506497))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (node (lf 12148170899) (lf 136353133035596) (lf 12148170899) (lf 12148170899)) (node (lf 14430134471) (lf 9002902895471056437256) (lf 14430134471) (lf 14430134471)) (lf 16443662515)) (node (node (lf 3154239499) (lf 138550545711156) (lf 3154239499) (lf 3154239499)) (node (lf 136351858475188) (lf 1130494775330652172) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832804045) (lf 9002839848374808018958) (lf 14832804045) (lf 14832804045)) (lf 135805189939383)) (node (node (lf 153933104447496) (lf 9297969755648862617644) (lf 153933104447496) (lf 153933104447496)) (node (lf 11953940565910847266820) (lf 891803996086911014) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7449927751) (lf 8707745998485074772004) (lf 7449927751) (lf 7449927751)) (lf 3383707)) (node (node (lf 90673421184014633310388236) (lf 131953475846196) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344237589254090412032012) (lf 1130534363923857512) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823949) (lf 135255768875116) (lf 132507057823949) (lf 132507057823949)) (lf 3457357))) (node (node (node (lf 4765048839) (lf 7527082315773431414812) (lf 4765048839) (lf 4765048839)) (node (lf 101716973625493) (lf 131955757547606) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950551) (lf 6493893502061884063756) (lf 16711950551) (lf 16711950551)) (lf 139104933028083)) (node (node (lf 5435924489) (lf 116561118134336) (lf 5435924489) (lf 5435924489)) (node (lf 2056371) (lf 698140415144149006) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 96766955749396) (lf 1843297) (lf 1843297)) (lf 16712130805)) (node (node (lf 4228046863) (lf 139649520484396) (lf 4228046863) (lf 4228046863)) (node (lf 126458200129735) (lf 1130512369932877872) (lf 126458200129735) (lf 126458200129735)) (node (lf 1908841) (lf 135251071254566) (lf 1908841) (lf 1908841)) (lf 3408159)) (node (node (lf 1062946280693858444) (lf 7896125297933001785398) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707800064226900869260) (lf 6789032397843495747592) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69826572574827) (lf 3318163))) (node (node (node (lf 109960357789828) (lf 136349911810076) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107957927) (lf 9372063014101892137072) (lf 101717107957927) (lf 101717107957927)) (node (lf 680011) (lf 96766418878476) (lf 680011) (lf 680011)) (lf 9298276040563618513108)) (node (node (lf 5704491029) (lf 117661435084876) (lf 5704491029) (lf 5704491029)) (node (lf 4362592311) (lf 16845488142) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 96767089967126) (lf 1925349) (lf 1925349)) (lf 2056427)) (node (node (lf 99517413499013) (lf 7527136368864564609070) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532530700077006856) (lf 1130534360702631992) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9150666052579048063176) (lf 8707800052675719594040) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457327)) (node (node (lf 131403384971431) (lf 9372080996614564446262) (lf 131403384971431) (lf 131403384971431)) (node (lf 123159329734856) (lf 81372987424776) (lf 123159329734856) (lf 123159329734856)) (lf 1974385) (lf 3228009)))) (node (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (node (lf 132503030849709) (lf 123158724870216) (lf 132503030849709) (lf 132503030849709)) (node (lf 16443416787) (lf 9002839845076273135624) (lf 16443416787) (lf 16443416787)) (lf 132507057660081)) (node (node (lf 95118293049477) (lf 116559910174766) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362543159) (lf 1044920334828765192) (lf 4362543159) (lf 4362543159)) (node (lf 8389402717) (lf 7305586271203111387150) (lf 8389402717) (lf 8389402717)) (lf 136905775538391)) (node (node (lf 5838921751) (lf 136355548954736) (lf 5838921751) (lf 5838921751)) (node (lf 1441187619047669808) (lf 1130538756467507222) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443613413) (lf 130851950936086) (lf 16443613413) (lf 16443613413)) (lf 3162371)) (node (node (lf 1035927981531652230) (lf 7527136372163099492404) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15772262603) (lf 13288824902) (lf 15772262603) (lf 15772262603)) (node (lf 62129722466349) (lf 8707800060372300988486) (lf 62129722466349) (lf 62129722466349)) (lf 3195205))) (node (node (node (lf 11074183301) (lf 105563585773596) (lf 11074183301) (lf 11074183301)) (node (lf 16308920467) (lf 8855392030659290234956) (lf 16308920467) (lf 16308920467)) (node (lf 14967038103) (lf 9002947931467330224136) (lf 14967038103) (lf 14967038103)) (lf 2007157)) (node (node (lf 9597698182) (lf 112162400469046) (lf 9597698182) (lf 9597698182)) (node (lf 499763) (lf 882790748511567884) (lf 499763) (lf 499763)) (node (lf 14832738461) (lf 114358739402766) (lf 14832738461) (lf 14832738461)) (lf 9150697582724241866934)) (node (node (lf 1286299) (lf 9150404810258172526636) (lf 1286299) (lf 1286299)) (node (lf 117111747289221) (lf 1044926383417786406) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 9076689887159191650340) (lf 6912794663) (lf 6912794663)) (lf 3522833)) (node (node (lf 97318390292621) (lf 9298239976024551850036) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 16846225512) (lf 130306155323595) (lf 130306155323595)) (lf 132507057627309) (lf 3162451))) (node (node (node (lf 13355786375) (lf 105563585773596) (lf 13355786375) (lf 13355786375)) (node (lf 828761849185206420) (lf 138555109113976) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16711852233) (lf 78074720927756) (lf 16711852233) (lf 16711852233)) (lf 139104664576181)) (node (node (lf 1225023082331226124) (lf 139650862661696) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1126004372394033306) (lf 792718756098211854) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 193520556818512) (lf 114359142055956) (lf 193520556818512) (lf 193520556818512)) (lf 16712130745)) (node (node (lf 157236471513102) (lf 9150666019036560490540) (lf 157236471513102) (lf 157236471513102)) (node (lf 126458200121478) (lf 1130531061630828592) (lf 126458200121478) (lf 126458200121478)) (node (lf 108807751488355205487820872) (lf 9002893910262034235440) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178789)) (node (node (lf 61026184060943) (lf 131953610063926) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 5460875831733246869512) (lf 1712209) (lf 1712209)) (lf 140203907735787) (lf 3473761))) (node (node (node (lf 1006739467) (lf 98967589650476) (lf 1006739467) (lf 1006739467)) (node (lf 101717107859607) (lf 1130480481410842632) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 8560117989505461846028) (lf 1810635) (lf 1810635)) (lf 9298262528114529304756)) (node (node (lf 99516339626131) (lf 139651667968076) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309039) (lf 882790749048438804) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 8781478923887937257494) (lf 1990891) (lf 1990891)) (lf 14020088513050138345532)) (node (node (lf 125356406571173) (lf 109962840309806) (lf 125356406571173) (lf 125356406571173)) (node (lf 14027399367) (lf 1130512371275055172) (lf 14027399367) (lf 14027399367)) (node (lf 1117024664621465800) (lf 8707908139066776682552) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3277107)) (node (node (lf 7010555477762724118670) (lf 9150503900445091135552) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1080987069898653896) (lf 7674521149379438624776) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 62129856913457) (lf 3195245)))) (node (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 131953275027628) (lf 8855401035659521736776) (lf 131953275027628) (lf 131953275027628)) (node (lf 16443416725) (lf 7674728314962298044424) (lf 16443416725) (lf 16443416725)) (lf 8892402629997261095088)) (node (node (lf 774704907278172292) (lf 139649654702126) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8120639541) (lf 1130534357481406472) (lf 8120639541) (lf 8120639541)) (node (lf 6241820701) (lf 90169483231246) (lf 6241820701) (lf 6241820701)) (lf 140204444672183)) (node (node (lf 117657878806662) (lf 139654620758136) (lf 117657878806662) (lf 117657878806662)) (node (lf 106115624272048) (lf 882795697320525860) (lf 106115624272048) (lf 106115624272048)) (node (lf 16443547813) (lf 7231952429390097743908) (lf 16443547813) (lf 16443547813)) (lf 3293443)) (node (node (lf 11611234443) (lf 7822320306140008218676) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921925) (lf 1130533262801600592) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016382146554406048989228) (lf 127556637229126) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3162439))) (node (node (node (lf 1006706695) (lf 116558702215196) (lf 1006706695) (lf 1006706695)) (node (lf 64325255864357) (lf 9298239989218691383372) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164759) (lf 127552476479496) (lf 135804116164759) (lf 135804116164759)) (lf 68727597867109)) (node (node (lf 95667109314694) (lf 123157516910646) (lf 95667109314694) (lf 95667109314694)) (node (lf 417835) (lf 1130531059214909452) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 6493929535256949604372) (lf 8523620447) (lf 8523620447)) (lf 66528440393833)) (node (node (lf 1279055281468375052) (lf 9298059827641410191404) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1026937276696404100) (lf 1130534359494672422) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15638257831) (lf 9003056033251550101540) (lf 15638257831) (lf 15638257831)) (lf 3424537)) (node (node (lf 97318390243469) (lf 9150449851752004452406) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 16846258284) (lf 130306155323589) (lf 130306155323589)) (lf 139104127393965) (lf 3539285))) (node (node (node (lf 11208417415) (lf 112160655638556) (lf 11208417415) (lf 11208417415)) (node (lf 1098979476296204436) (lf 9298239993616737894484) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136353804878024) (lf 82472767504396) (lf 136353804878024) (lf 136353804878024)) (lf 139104933028021)) (node (node (lf 5570224147) (lf 117661166649416) (lf 5570224147) (lf 5570224147)) (node (lf 8389140541) (lf 891797947900542990) (lf 8389140541) (lf 8389140541)) (node (lf 15101305041) (lf 6125057705276382412822) (lf 15101305041) (lf 15101305041)) (lf 16712016057)) (node (node (lf 15033958556) (lf 9372080991117006307372) (lf 15033958556) (lf 15033958556)) (node (lf 40136939708425) (lf 1130537658700693552) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860044872) (lf 7674728341350577111096) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3326245)) (node (node (lf 97318524510375) (lf 9298113876334496874550) (lf 97318524510375) (lf 97318524510375)) (node (lf 7583965261) (lf 6789041405042750504968) (lf 7583965261) (lf 7583965261)) (lf 140203907735727) (lf 3162467))) (node (node (node (lf 11476787339) (lf 112161729380396) (lf 11476787339) (lf 11476787339)) (node (lf 105015642742935) (lf 1130485978969063432) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827019) (lf 7674728317161321299980) (lf 1827019) (lf 1827019)) (lf 66528440377431)) (node (node (lf 117110136348821) (lf 1966192) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341871) (lf 1130538756333289492) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 7305793441184017317910) (lf 7852597349) (lf 7852597349)) (lf 139105000063196)) (node (node (lf 1368103) (lf 116559910174766) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 1071964473856475204) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 8781713129760258621496) (lf 15906726091) (lf 15906726091)) (lf 3359035)) (node (node (lf 8781505959783715618958) (lf 136352327729216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 8707601867903835865096) (lf 14430150867) (lf 14430150867)) (lf 62129454063665) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p23799 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ff640787fc9e37106c22f4ecf8a261074767477f90521dfc1604f198c561ac278bc52f06893c5627b85e69e27099476a4f11805601b21bfc53d06fe0d4a778c6931de21d9a787c6a305113c3620f84629e1700ac0354f0989de179a783c02900d53c16014806c9e0709940c24ef7806a3bda780c253083e19d277fc31d1df5091e12382d69dfb15ec2cf4efb8292056a756c53d06f63ab277cc26b05163b54760cec10f493bde1e4833c878f0f1c1dd848e9deb1a5427c4ef38c0e3b8a778c78510213bbe40d87e109d5203640c880c86eb14f41ba8eed8a2615d2400c7a50baa1f3c40041b78062052403d81b7013d3bae0a481029dd30104743c5351d0d3b9e2be85c49dcb006c1974ee38afa179a770c6070a72179a76fc26102453b7639a874e9db7069416b4ed98a6a09ac0c24ed78a7a0dec1a94ecf80723b3a76ac53703093b4e29f8e309da3207c3e984d09d9f0e1419f4ecd83a202fa765c7a51d82060a054c149006202a2758ceb10ecd3b26002851d08360cfa763c149000a003420e81029d8b1e5c3d04ec38d6a1adc2a08e4a9d831f3c3b24ebf88fe0f2a21bc4f70bd910ce21b8433091d3af675b855c9d77157475cc3451d6f1e7c3f54eb583aa060a759c4f70cdd38060318e009d1b00c40a48e8c9d4f09ac7534eb18f0a1fcc2ac428b8a6610a41a3428985120b0c1454eaf8a221b642ba46db8a221b6c2ba4ead88760d52755c009000a0472754c005023d3a9e295804b03091b4631586d10d6d3a961c780729d4701741a94ea19b6e05526f8c0631be13a7e21c834e9d3b11e4239830b0e210496014806b0016028a090c125001a048233cc69f1c5d19ce01981748b9719e427886728b8f172c27785c68ed7201c3b54a078c8619145034e9b8a52157274cc19b03b93a5e03c809e9d2b18ac3384e938a3a19c213ac27504e20b5a748c0e1023d35c66b68d710be235ba747c01f035a05aa40ac0e1020d02d603c80b48d7301e405146b58d6a13d435c43b5860a0ed23bec8150ef9067e0e481cf033e0282746c07901413a2e09d81370141100620086349017206c4054e8980f202da743c26703093a1629b83449d07013c1a34e81845a0b5a73fc039020539f62a284f88eeb203c3ba4e7b8ab639e60c18e778bd21faa3d8c79f0f6139d61b68361152139ce0ce81f68f7b20543de4e71870e39be017833e9cdb13e43768631091d207629c85708e4b207439287d309a5204e41086c70e4f1c9c4094e6b892e1bca734c7570f3f20643cf4e6784ce22d2732c05300d918b6376862c9cc714041b3832c8c5b18b42474e61847a140c011816c9cbf19ac37e40a981c2040a052c0a5000e02a272ec4af06660f3272dc6eb099a1ab43884e598e1e09e40ff4e5785f204440aa4e558ada0fa43124e2385e2388a729c6670caa13e2728c2e90b361bda727c7d90fb61e3a37fc6eb060e132c388854109561bfc726c57d0211392e2658e48876b067410a81fc87630ec423483b49c931bac18387129c8f131408981531c8b10b43e187509c8712d437f41098dd21bf437f862b0a2e13e2082c2190c3901d60828009021101ce03a800500e5390601c833a8e3b003c00680b68e37000c38e871a9c7f160c1cd4e3980c238e271ec6eb0d2a1c4423e86349c77209c3e8473f902a1cfa71cc4430a8e0d5a71bc30d0e2938d62fb85250abd38ce281816a9c6309dc0ca4e2f86161c3a716c41f08b938ae29f819489cf1a4c273855c9c1f00047074e29846a0b5a713c22d0509388671080b49c4b00e40834e2385be0c52710c00f023d1c5637587149c3f00ec0084aeb95d62ba42474e1d8eb21fb270dc52100760cf23cdc7cf0f35386608e800f01691d6640d87589c2f18ac35b4e1588760ddc1a84e138a7a0d4a3afc0e305ad1c8e391875e810b04ec0424e1183c2077c16b4e0f8a021574706cde9065d382e04080b69c13152c0fc4dff9bce2b5a3a6cdff0e99381e2e681fc8e5f1cbc3a646f38dca1bca702c0b7001e0472701c57d0bc938062a583529bff20a43e84dfd81fa03e40084dfb89ee19c26fccded09a91fe640787f89bef12a41e64df5895637ce37486fe8f2f206c3cb4df18a9606523e0c8290f8137be39a87d28ed3207c3b4472f8e5e1f4426a4ded9b7e1f4a3e2c7db0f891f0e39387c29bd71e6c3e7875c8e1f1bac3874de98f2e206c3f64de7827602da6f2c64305ca1bd26f1c19d03f115e627686b28aef15dc27685789bc313d427b85e49bbf13b427785e486330c644114ddd810e162c6ec48058a821aca394c7291009372e1738dca9ba30b8c6e84ddb851a0b2c1004dd9833a072a3b0c76110321e526ebc6e90b7e1c023efc6e50fbd375600380b69ba7016405b4dd18dca129432186f48f13370418947438f121cd640f87428e571cac39a4779903e1de26e7c3fb082537361fd842c9b9712942ca86f69b9308b46e3c19d05ad371625281429b8703ac0984dc19b7e1e223efc4a50de91e4628e833e8bd71d5c2f4c8190ec102f62f484f30bd502ee05d800b01791cb639687908e331c643ef84ea8edf201c3b7476d90521db26dfc81f103936f60ab8dbb8f0e36e6414874c9b6f20bc3aac7db0ea9209e41488269b6b209c41487869b670af40d843198e561d2218bc319056a0c5a26cc3970795135e26c846509ad36c614b82ef062d) (q (ReplayFast.packedGroup 6 0x38471247a7845a095a3d1c549032517560d284f8884310841a045618a52140475d422589e61702092c585009301ec0d34047993e346c0398359044a3a143d387670a6e01241a180470ac2074c0c381250222337a2b0c0471a39089669d80471a72015c7838c60824b372c0c340db8a72143c303857080ef143c2b84047993e01cc1c780db008e346c69d86bd00e60d6474287a10f461e5c3da8077070e34b40628c6700523c1c005800d0baa34f40e18125013e0e740a48ccb004a0cac205845d099e05641f385ef044901de1ac8d3b0d7a01dc18e82b104c23b02057c4cf08b901de1ac84e51d0a1e9c3b387a10f2e01246748811070e158468f80291e0e140400680771cc60ca4012840b1dd6331a03bc39d074a349409240479a3634ec0398077008e0df469940478ffa0d641be8ce519ce348418e8d37008e332477f8f8118c9011e295804701ba00947a88c651a6a398c3ca85e9000602bc0c34ce7808e3dbc40840779e9a01da671c3a51cc501de03b837d1a3101de3fe8053008e0df4699807718c91ff61be8d2a81b701cc1c780da8e37183c40e46cd8a2214ec366857089cb014c7aa40db81b6327a132c30b05ad036e06d807306b234ec1c38d390092346c7b18e850f421e9c06287970ece13946968c6700523d347838ce7001600342ea8d3d0386049404f839d0292332c01280dd065a1c6c28480af1a7e061c13082651a460c7436e82b08bab0e942828329065a102c0128eeb1995139668d8e850f3e1fac3d387670f461ff47b18f7918d23d346718d29063a139428085570bde08940e18d4289cb34bc0e18225043a17bc30581d10aae34c427285d498d303146344f83899e057269bc26104d60ac436b8d369f0304347a84f778386182c10f4ce3808e3ddc4088ce29a6b0e741d28125038634d27a8c0471ea13dde280855d0fda1fac3cb8f771cbe014c7838c689eff12ac3804f7d899e05827bdc5190b813de627e85f90aad3dde02385e90f3e20447428ce49eeb150c1ab4f738096204206dc37d00e501de03b8e5f0042036c3ca4d258386349206dc00301b6047a7aacf5500d538660238e189a570e1c6954f71829201d27b7c7650f4a3a1469c4f6d89520f2a7a8c07700423d422b0cd2318c6158468f4f6b89fe1b142ae4e5f8042397a7b4c509065d3d9e20e833e9ecb144c19e4f638a5614dc6994f618a761b542ba43498f4a044c1a44f5f805e338602b806c99bf337c0238ce51c323382037c05500dd3c6629d86cd1e313d467a88e5e9ebb3b141a345618042397c2948f3c8abf015470244e38ac2138c2af401d81ba007403b871a9eb71fac2ab479188421e427acc05706a102161cc80849bb70c246ed4f5780a639947aac009023d3d4e36c842298c3032c0628c609ea3000c3ca4f2f9bd23be2706cef90a0200947064f2b8a520d12789c04703a63c0629581829df314042ad4ecb8d7e1562760ce851cf33b0476a4e5f874e398a72ccecb1d09394627f86c50ac1388628c833c9c333a1429b81d31d9538160f28de58a8a064a6e5c261024120a62a58354903f14f41aa481b86163962080c031020120662958f2e901f13f440d48078a5639e23ffc52b1e551fce29787f28bab14bc2ea47e980b238623f3c0591c411f9602c8e048fc7014403547db8dba3c023ecc04f1df11f3e0278f128f9b1b9472847cb8dd2397a37fc6ff1c951c1e37387068f931b946e547938dca379237ac6e50de91bde37286f68e131b9c384474b8f261d2a39bc7930e6d1e0e3ed87828f0b1f6c3ec47218f0a1c8238fc7cf0e3d1e963e787a48f5f201c3d747a9900e1ea2399c8070e651e0640f87808e2f207c38b47ad903e1eb23d5c8290f551dee414877a8eef1ffc3bb422b8ffe08aa1cac80f07291ed640787b487fb20641fe40039032000a275c7e909d51f1e3f384ea8f731f9427547b78fc613aa238c7cb08e11eae3e384708f071f3423847818f9211c21fec7b707f91dde3dc83fc872b1eac1ca42c18f060b0238bc781058108ae3bb822a80071c5c001471f8e3e000a390c72100053d3e2a1834e9e2f012478b4f4d80a63c1a76ac04f1da9100637684009d1f141c7474e85809e3a12721c6e91c8538560308e149c63017c71840e9827203a231ac6ed0c691c36375870c8e231bac38847138dd61c4a0a6c1370299162637785888dfb1ba437e46fb8dd21bea380c6e90e011f7e17587de8887151c2214ed380be3b4a72dc30b1cb5375e25a8dd69e970f0419e4f4985960b141424f298a563ca40c24f478be2155a080c14902023d16007809e9e87015c7a0c54306a53cfe2be85c09e7b3b141a24ef78a323bda79dc05300d537261848dc88e931d2416087db0f051d9e3c28766824710940914f398056399279bc26f05ad39e671a81d51cf13cd6028806c9e6701ac798c00701713cbe0ea85f71cf53cb601783871cc93cae3618e871e5339dc2ae4dd59baa01aa75bceb70ab5385e3678e169d3f151c74f47bb903e1eea368c54904f21b42793c1c30449139e29384e69e371b7478d48118a563c0a3f9cf1703b23b2a273c7f31022139a792c41d08bd3c8e28085250bee156a768ced10f753c86199845c9e3f06f416b4ead9bd23a6a40dc5fb0ab51fee0308eac8887018422183548fc3175427587fb10361f8278ec13d061e056a3fbc81b0fed) (ReplayFast.packedGroup 6 0x185428785c49cb318542878e58a0cf15042f34dcb8c26372a832c1c11fdd410628e9040a0c717ac0b55061806a0f04745505f85a204dc09d80a1014a00cc0e4505d86be0d1282dc6191b95416609c813b00c6004282bc1eb017541562638156a0a713f42ad503196a22e8475a8b329a8736ec1894aa995ca0d8456f4a7980c6350a53aca7914ea03040628a9294eb29d40648aba94f329e455480cf15c1408609b815a8937131c24d8db71cad3e5e2878572956340c455890211f2e29d2810d031156204dc06880cd20422a4a828c60d1f6540c6558904f00a2408c8188aa901a22b82818c0c301962aea558d04f156240c456b80c520462d42818c05120622a12827d023209d3b862be8ee0a09f413c5b18de720a2032c5545051a09e03445b1501f85a20b1c80f504f95762d8c0618de715c141366f38aeaa0972ccc1b48b2aa093193c37e50418702410280fc1f9203d2ade00a801b156d411e09b815c9bf737ec2e15045854a096a704ce0906d60db45bc4e0995260d9c54540bf85a20b1c09d80bf1c123a8a821cf4116e9410620d8338a07f379c569503595ee40d40938b08a07b13dc2e4503b809e206281cc043068d40de2be8e7ca06b04e421d811ea06714042818b4900762c72818c137019e40845a8502f8a320e041df833ca05b04e409d8010a0570a9c0ad502983b225e2813c4f30b9140962878613071615ba49ec3850dbe15d2421c843011624f27a0c3771e81408e09b902189c205727cbc0cd15912cbe56f8f97165d401609d8f9696cf2c245b382771d55075e260900483a740840eb81d316794086246848308f6122456a81d515d5407e09d80bea03b0bcc189501b9bce07da691cd231c65406608981528f9712c43e55017811e05122d1c5a30b5e13e280ac4b90dfa37cc327900ea0271bbc2c1848ea02312647df500f8b5a168427c500d8cae19a427c500b89ea13b433a414785f6051a3eec74d09ad1cde26b80d70e6e1f72804c51d0f220cfc803c099029940160ab81b38e9a134a0d7c1b3057206ba6cac2e7011205126c4cd8918660d7c6ca500386b60da4608500189663ffe32e86fc9c7f38fc2474ff9897237ca102c2db040a3fe27fec05d08893fee237839f08211a7634e81ff899a1c420fdc1ff058a07ea3e6c4951bf21f327fcc19b03613fde2ef830d0e2536d66da87069feb0c140fc4ff3892e1e4a410c40501d11f1e3e388208e130c0426387089fe313347244fef8a3605e27f6c4a10ded3fae318840899bb03c466e482d8d8e20b43834e078156381a0bbc51b02ed3fa634f87108ee31d543b84fe78a3e146c3804147897e051a7f2c4a10f993f8e2ef86789fc3197c37e47c78f7a104a38fc71f0f8d3f7e2d885a509f13f7617a8fc989863f227edc2f50e0d1f7e41287de8f8b0b9432486f4885b1f142164fd9845a096a7ebc47f07a13f5628c833e8937131c24d4fd39b821bda7e8c4ab0df93f3e3be87509f9b12ac7e14fcb904e1c223dfc74b0f7d3f2634187069f8f071c28d817a9f8b016c0084fc38b6a37ca7dcc685093619047dc4fc18a8e0d3a533c6850d22299a7dfc0ed02853ef612e8fbb8596072278ac49d0c821bd23efc6410fbd3b0e76185411e293ee6363882d8e4e20b2079c08f01e53ede18281fc882f105c2474fb58d221c1a7d8c11504d9126e17d81478d0a1c1a079c32301e63ec41d840f385c2126c04780f3028d3ece29c85729f631ebc3a347c58f8a20ba7d7c51f02ed3eb61cd848e8e7b1cd439e4fab883e172a7d4c03702e93e9e085867b050d3e9603083509f471ccc3a94fa1805a05e27cfc53703053e7607182389f373e0416b419780b6065a7ccc059023d3e5e0f980be9d8b0f7c7624f9589961c427c9c05d1e813da62078f689f2314841c08f02993f016c64f4f8f847605b27c6c4f51e293e2e01981789d8b0cb47628e849ec714847b14eeb806e3baa7c4c62f0471095601b851f04aa05ea7c3c03506753d9e1b98f66888311041ab4f858a4200ec1a04e3f80fa38fa7c0c585034d3dbe070824f020d3d8e01d833e886b10d4217848e9eab138418e81629ea307647804f4b86e23c0a798c41d1c8134d629285f51a693cbe270845a8707144c1c18f028f2300e43c84f03806a3d2a75ac5311d693bfe0a48e969dd7145476fc24f02f53ade11f8eb69d9b01847094ebb8a1a0cb21bcc53d06f13ade285816c9cbf0e5c2c44e598a7a15ca70bc22d050d379602e8e129b971b7c1c5857686f30de47514d438a96064a0dac1b505ad01b6798806c9a7f17fc1b0855a9a730d6c70c4d37884a13842304d359d6e0d12699c32d1bd2156a698c025047a05b2697c38f005a3992696c04b1e0511c63de847099cb33943f64d2b845a0c241434d2989da0d4a038c02d00e1349628a81789a471d643f6855a9a4314340b58deb065d347e290817a9a3b0b140e54d1b871a01ca68cc52102f1339e0df817886ff015c1bf4ce58eb205b266fc02d00d50f560078106879f0f3c23b83d4999317a46648ed5001e3b7a665c537009e075472c4cc98a6e013c2f48ecd0305331e2808ead1cbd065e0f98545032d327e0f98de498d33cbc72f4c678a523ae2632c79f068920462a4881098c3193c27c48118502385a023cc9f008e01547838c691a7501260de858100911ff6181831e8f03134c3c087d28f6b))) (q (ReplayFast.packedGroup 6 0x32c572434980aa014459b8e1915c90d1e0028029209d0b361668bbd026e04ec1a38ab0859b2ac41ac8bbd05a204dc24182c7091204ec04f80a103520e742d5848d059a00f402a805100a611ec0fb9067088a011c281853116ea2cac70c8ada859b04dc09d80a1073a027c0d483490a0214c46f382cc8693379c1a44531804e2b32246cb1d1692009c57440a7809e1fca04dc01701360e3c552409b977a143c01f8573007e2ef42878fb31562026c00281370276029c0d4809e814f2ef404d8005002e029c01e81f320da3bdc028847b88f62ef409b813b013e0714298447b891a120c23d8489167a2dfc5d08b931a722baa298c2cd0692074c3ab85e91d6a40c40658ad486932de40658ada859b34ec0658ad283e7005c55241d3804e14340b5409b802e2ef4053904f1dee40b40148acf0135029e5428b4d164a2c84053904f005240b2053cb4d009e2d6c02880530a622c141a48764807f2ef400b80a7209e00fc0148aa4814f2ef4002803f1561026e5478a93153a2a2c540835b199500fe09b813b013e16dc0504017977a005c01f835920462bdc77b8ab0807f2ac401f805d1d1100fe5de809b20b200fc16882c703ee029c00b8359007e3b3404d905916c6074c16382d103ee005c1ac8bbd1dee0b340f9904b1d3e0a345d4836916122e14135896683e72ef404d906c802f026c00b8b671561005e00b8b97156207cc7448ae116c507ce5b1805d15c1029e29e8ef2802f00fc0f98015002e029c55b8ecf1555029e5de809b03e6006400d8d23014e2c7a691cbbd01361d8609b813b068d07ce04d8bbd156241b40f98ab116c61d845708c6580b63a223b0c2d1058e07e405d8ae083e72ac45b18bbd007e143c2be860718ca17042e183c3038a348c5de83c30a72181c2be85e703a21d840f98ae181a62b823b0cbbd07860e7402180d3166642047cf87611d75348e0698d3a98cb2ef4558809b026e04ec05085bf013d2c862978537167915ce29f857295d32ef409b813b0142027c1ce81a9038a2c742868acd865a37ac0b5409b96c6001401f82d1058e2b3429f809b15d207f40c94ae9800a3a24827409b807e2b3429f8005209e2ef4287857d0c0e026a566cacd000a413c5de803f0a1e3194002901f018e2b52566cacd000a413c5de803f0a1e2c845748c658afa181c29c809b813615f423d907d0bc92ba60bf8005203e031c56f8ccb15d12b3e002904f07162b3a590c005209e00d41ac8acf15ef2bdc1af836917152bde5ba836316f12b3e30983c307e12b360028ed7007d026e2e0809b0b8502fe2868d30807f019c5de8ab1007e0d6477b80bf06ca0dac7048b7516ce001401890348bd717ac719403f807e02fe5588b55017e00140638e8915c902fe5de80d320da2e6a053c3c91d1500fe053803f156202fc57b8acd159e2bdc1a19059006a410c5bc4acd956200fc05f8b2120b200d4018803316922dfc2fb8acc96432ac401f80a7017e2bdc5de81390276319470f8b211a762e845a88b330a062cba632cde71692031c56d4b218a323d2a57bcbbd2102001474540bf814e00fc5588bbd017e001402e906d15ed02fe59080a7007e02fc567cc65159e379c5704acf977a0b441638ace98cb2ef416882c716a22b3e80d9078817f2c8428080a7007e0b4416381f9159e2c945a88b5b06ee02fc83a889096cf41b45de4acf9bce031c56a8acf165f010440c4b21814e00fc590806305a20b1c6f381fd14f12c8603190051e822bde5a88ae1818e2b82567c48d090611ec244904c959b2c7c57b850316fe14942ad87ed0eb239840938b66814f029c00280d3019237fa053c0a715622b345de81370276034c04f8eb91bd63cf2566ce8b1561029e5588bbd01a6029a01fcab11642319401f80130036034c8418bbc807f2ef409b813b007e034c050906d013e2b340d481c50f3a348c69d4acd873a41ec8404347838a027a01fcbbd000a00c41a39033073a00fc3cb907b01a642021a3c033006200140d4803f0eb238cc063903e807f00fc09c87a1018e2cbc2948347084a379c08f8acd024e2b3a597cde715bd00fe09d8043008200fc5975033826e0292632cc6516993cf61ce83c307922d447318b489d732ef40d481c51c662c72053c1370276029a632c043177a04dc09d80a7177a04dc09d8c65014241b404f839d07922d440d481c51692398c58e879d1a471c8c7194c658a5204dc0198b1d18ca00d45a490330a520e7479e832c96432ac40338bbd16422d345ad80431d72004c6914eb996b604dc09d80a120da027c1e48b51072216dc8384d238a522ef409b803320662c7469a8b510786319605281a91c6631943ab4b21977a1234241847b0912031c0698b211a462bac5d0907f20d9348e2948bbd026e17dc75c90811d1602940098035006606a458f85031a453ae629480431d723c8a590cbbd026e2e4c5c583c320da4184052801300662dd40d48b211e46387471950839d1642061e183c916f1029e009801b00322d2458e83c9038a029a83fc0051bcd41f60848483058e1c4283dc501065914c62988eb5030641d60ec8ad686e30dc483a50798afa150c30485e6a0ef37e437b5075877e386a837c03320dd41ce01d906483cb182c0f250718bea28620f2c54503ca3b8a7cbc6150a7e3e5a837c51b038a05e2836c3c31d1541ae0169064a0d3) (q (ReplayFast.packedGroup 6 0x3a2276dc51b0b85198e11686630ca62e1271dc6ef1db531b63768e3a97bb3a240fe81f70a8a065203fc07f1f012f365e68bdd018203246364f01896e3c02846cf0b1e0e0532315c62b0af219ba7d8c6891f61422e16d831482ff05fc14150898ea2421e39f81309f1742147c582569ea3131c1808db9104e3d427f4c30b1fd1421612b851f04b5420e2e68e48a1031afc13642c18eaa0b0276bc2590a363b5a7d1cfa301a941fe4178755156d1dae3b581b0a0fb05fc1424e978d3e0a1a05ac0b5000a3a5a83cc4af079541d61f180d88fbf03bc3ef5071860e0c7a5efc0cf17bd41b63a082ff1b72388a830c5b51ff11d0e3a18312a0bb0fec55dc4c515751cf639e81348287127c0a150598ff21fba0a1c0ef0285414e028805503ed413e34286c69e3f07140a642458dd212e45828ff904a6092478f814c837709140dd504581de373a804c305208905be0b79008a09b0bac5424dc585d6371234bc4030d2e194c1184ea18602131c7508708a09715f46f34c2986ba30a2822c215063d410e03481328f1f1e3c3a8503f824e2c02667cc0d199e049c6774fb38122025c0084e199c322d920ddc1bb05ad386655380c715dd313e7d98c0c97bb2f7462780cf19452f365ee8bcd018a302a5cbc57b0ff2167a567ce19037e093c5674aed89662e5a564caed154a030456450358ae2207429d870ea06714ec35947df85d637143a587dea06302cc0898c9ca05b13141808ae1022e3a826dbc2fd1b6d408e12582d69e670144799501f845a1a7c142501b860a0c7a54bc171152d40660fe81f70a8a01540ca4db78ba6388c6db87088ef71dec39d50179d563cea5bac5b116e9402604b81c6a00b04441364d3f896634fa7fdc4c71cad3d6e38c8f5a917f0a5c45f4fed859609727ebc2df0de93f1635687149f7f197c5824fbb8f0e0c5a7dac5b515513ece63780c119490ae615c83109f4f178c71b4f9f8d3e3a7437e4f898b6e073a7b4c0b319493d9e2d98e429ea31c1c7d381549e97085c0ce830d0bbe2a0475c85491bc5381e3848e0720a93d1e1d68d5e9e8311cc7eb4f3d8dde068416b4f0982e2198c12c4e23898e388a698c09d1a61371e17e8156845f04e41178dc69e0303ec8034d2381660bf4691476b8ed61d1a71fc14b013a38fa0c9c05f03251db63b687409d8b03dc07d80109c7b0c2c116856d1c7a19e434f8ec50bae39f41424d4385e60a846a18ab69deb0ccc1e74ef389da3c22118c2310c693b5e12c825b006e05e271ec2310ca638f2766c22f00213b1633186e09d77371c11884f89a6312dc0a6478f8e7e04ca355c6ab1a611cae395878e9d7307e472281fc9d170e5c1cc81a68bab175416b4d2580663492722c05b032938ee11882d69c4702cc0ab4e1f822e054270cc2450369382601a83409bff01540c84def818a31ba6f5c3330795379e0e48db5848a0b5a69fc0ff029934e62f184f89a6b08247114d318d4e13e2691c4c502ad34866dc82f302ad346604e81ca99cf04440a84cc78bc2397a634c03319cd2e8608b84c502a92e6e24283ca972f03fc04e814c9727164c7f64b8f894a36525c5c7c9094a0c646ca4b8589f22de40c5828496ff18ec7774223839e07340ce822296f31a6435084f896eb085c0b8819d03912d9e2ec85dd09f12d8e1f18ec496b70d6c63342c786c20b1a5aac52b20a511a62348ffa8827124c2094b5186c234d25a6c361198d2d262948d3e967b0d9c634456186ba1582572c66515c92b5628e8ad48a1712f46e6448d8a4a12321a3c4ff068d0b3628582cc966f010c82e4b33898a406249ec51312792cae1718fbe964b01047a84b21804e348257cc2e715f11c1e263870695c30bec5704a8f85d62a3a58fc0271d752c760278f9e8f8b12743e24b0b804a3da2220c5430881204621e88108ec300e47b3428b809a0a2a126c51b0ec1038e12680e2884314742104b0980763462582c4b90df920a6031882895f3128c80b4af789320b8c2698def20212bae70d8ef7038d2ba607e814c95cb08b407f90448e0f0c043834ae189863ed256fc6990d42168a566c4c305ea1a0c6da8acc95b7132c185871095af0b6c106831095ab0ce425b900895a7127c6ca4a8589462a12567c47902992b361508316957739140aa4ab7898a044c0aa4aab89a638ec3834aa98cbe1bea54ec1f903fa01e47e24a979f760962549c2df1e292a3e2528144951716fc7214a8581160512540c30d0bbe1c3a3f9c69b1de9098e15f82ef0622098c0ed4761806607140be43c587720f1424745738a2e40da071c0e31f1114c60208f00884300e4210448d89fa3d1a244c53b0da615d223dc4390d690d262a185e4868f149c35f855c859b09040b642c7809e34d20f9c79720f5014e2078241115500fe7648352803b0efc2e0401783e6005c02b837d0599005e0f9803f059a408c00b803f00a20b1c00e8b8b01962b7a00ec05115da00fc00b9023058e0154029803d068e2ef409b813b003a2ac40658ef7013e02843b08b7903520e7469d85010a6100765de835d06c22de45998b0b0a3239c477b8f13083a2aec3b1801d15f10b1e163805505a201440fb8b4d16a22b5c1b0809b816625da00bd02301362e3c00b8a9716aa00fc5cd82cd00a20d240658aa8859b3c14827403f81360d6401f81f3070e0e341a382cd16aa2e3c5cd83491bce) (ReplayFast.packedGroup 6 0x39465b986c3179138d621d8fa496df1bbc37585430bd92ca62a085ec901f1bbc376852109f10d2637786eb101e2ca45b4852b1e463be45b785ef0691203e377848b0dda0b542408479101e39b427c85230a8639445c08b870d8638d2728c5011e4615743618bc2901f146c28f880f0a562cec5a085fb1ca1203e4078f6b177545de5c88b7b06be2a628bac50109fe2e0a8b9c04f1cf545c627884089d9b0aa485943db87b6164c7664f9d8a020d7474d424b84963e728b7c52b0ab939ee2958e7aa1730b2c85c41f181de07c40a1511987ca02cc88c516d8b6e18828b5c2e90b2a3b3288cc4c1092e44628b4c4ab1fc1459e1838710a2cb044472b82932111458e1c68f04a2c30d64039515f871201ca8aec0c91ae9456e0df8b08a2b306fc6924e838a6e3a0a509c3e107ba284a854c00d2151455e03488e29da3124c25e8ed11b9d455608882f903653b76256814c9b8b371476e8154a2a72cac76e8ab6a2a3180439487d6a29f0c34387514d8a7a0d3a72fc5a71cbd41de2dc86670e01407e1808fc89e3f12f426947c78f8a19243e341bb826e06ec23c8f1ea0230a9480f4e3d854a38f270fc2f91c3d331e0d28cc6859b008c166440785c6404211bc237080d1106030844085a30b4400b858b0395332602c8cc89d9b125c83b4ec59d8a3b3412e474385ba1d0a54bc511152d3f2e25f8fcb09a544fe21d913ea29709643c88256a2930ba437a400f801e040a0a2c2e702891d0e3a18144a0f3107483c51478836096a88bc0b3222d45161798ab6a287017c7484dc78166371a8a0cbcd018e030c0658bd09797034c0688bcaa27f01841aa513d8016001404f511fa23e135289dc54b09f1382601a833c87930f247045139892a124c4764f1f849e3c7a893d12708453f2e7e587d0a26f0b0c12c5135801e002405140e581ca040a899c4b90e010cd61c8833509f127ce24a849313e525ee24a849312f544c628d85c89d67145c75985c8a25f144428a8258a25b144c19f4a098d0a1a44504512b979e30240688c12a25340343804aab897e2aaa81ec4f12079449e70d825e9f43146c7d0502789da409a892c2f30629106624b8499092a219a20bc419082d3d1e7a38d6ea247146419c4e098a32382286dc30b0d4e436a890c05700e1447e3a68154836713040d981549b7b0bcc6de42658dd608b41324fed8a4a156a7ddcdb91f75067e28a8511033e073c0e480311fd939ae3208e6aa237125c24a8a428cc3198488d511d892e12544fc511b911e081c43d4a9389ea13b4337478995260b7c3c4511989aa1d340ab511785fa075a51cc497092a124c51c51158cb2108a889c78509ad1986106820910e91946328866082ef2c240bb8673079d44462588e530df9443e0899089156d443616b826f03ed442e0898bf2a00b0be48025109853204ca883c51f0ce131f66ba8c7d019e306a036c05100d93e6e00782331f3537560288dd4a10f001c8435105800e001405b51038a2a40d2880c71d047143fe2dd865b0df543f63198238a1f708a408bc2f9022d43e6829806a95d312cc04b8ae89c47053412a81c685ff0bfc7114ddd8612377287bcdb9156d3ebe7d781770df53c2e785802b001a041a865c303219543d601b81c6a1e70b7c37b50f18806123a736c5471cd943be1ec80d8a00b1d443be90048e2f066c17087169a3316dc68c500584520a4c80250ed89ea10da83fc30120fe3f221eac00707a943ae04b814ca18b02ac862507d822633f2113c74f0ea61c5c3b7822720fa076a874c62f0bc1439e0e3857d21cb146c2e050e39dba348a040c08107350afe2d485bb0d5505fe15f822702fe076a870c00f001a02e286fc29304d94376257848f0776108a18cc2eb063120ae10a83051055436e11a8284880f101c31a4c6fa1ae303463780cf1ab1435e86b80d101a62f5286cccb71ab2031c61d50d79902033461d50d59876335c869c1271a1d434600780090141433e00780a09c0f36e44138e068cbb19746eb50cda0b2167a865c2a7063d3ffe2588ffea19308cc14350c7822604c2861cdb9104e415438480ab2185430625a90c0a18b042c33d85cd1bb5430e2e68200a18316e485fc65b0e013f161858fc498c312d472186fd0b4e16e463050bd8a7a13e2843c00501711d263a4813e83e3421c3a2407f83e201fa6e8cdd11f9d37ee28b8dfaa1770bcc18850b984f607da85bc19d1bb23d260e480330a2a05ea200c2350ca210020efc1df1e913d466dc90549bbb36e44138f510596381a415c19d1bba20ac3a78e06a16b14540e74ef587d23bd26e8c74b104a37427e7c4a51655377617584a50e6a36fc6ee4e078602381a18cd04d06322e4a5d0c2f9174137765478ddd0ded347e01d8d1e822f045c262826d1f9e0552859c219203542c62888670a15f0024006806a8cc3198427c50aba156118269ccc751826030465545e18bc234e2856c50302d942ae744805d00a20e42854c0050205429e12d803704b142963938750a14705247c550a180160014051509f898e0c040aa509d8cd612c4380505586024152468c359163d22fe45f88d0810b068c0498084a1371ca43a950998a2e172284bc5cd015607ea27bc4f709e61ada84ac73f0ea1424e28b85c282e703ec0b9825e8e2b133438a50919a7e03fc7c54c6583fa31940fc508f84ae42140bc4f8180a2)))) (q (q (ReplayFast.packedGroup 6 0x2f145c485010c762efc40888e316ca17ec05e85e503a215148b98b4491c718ec5df86eb1bbe140403888e318d22b2c1d68ead20f5238e009802102f206fc56548118cf622448838e508c77140403886ef0dd21bac837851b232217045658b65073a008419687950bd2030c5778c9f017a2d140e88b1c8c33287c30c85f70be218ec5b24619943e1864408910711c6245a408c1871122245a30cc1870c3213b450f85330cf601c435e881122ea1b842ab87ed0f2e288457ecbc7171246845804a21806e3b7a408c6bd0686061c30c84ed143e19ec2e6854d0a6601c437786e904aa441c5c48b0116e6140401285570fda1fac3cb879f065a0a2c1ce8b1b0b82017c5df83ad1596458c4088aa680df00b41c6806e943f061c5db46198dde1bb430c84f891c719ec728463ba3222efa30cc1870a3618645df85f1176d18660c3851f1122146c27d853300e218645d68b7d1776155c3f687eb0f2e1e7c8d0828b1e2e2bf45888ae701c201647cc8cdf084a40e454d46198af6061c28f889109f614cc03886190c761144471463b8dd22884536844914ba2edc5e3863b1eb522465db868b8d7e2f1a30cc51f09f6061c0388bb70af614cc37585570fd61e7c38c86290c321a2c48d4619943e40e41c68aa0830f0e2c59f88910c32061c1f848918a2a414403886ef05a61bb416484f916ca14fc0fc889116892cfe28a905117892bb650e85d3143122460ea889087a7159c27c407186b245840388e1b15d9061e1e6848b08f246448ac83d280e345840388359030e3d8c8be46138dbe118a1e6c48b08f20f3483783ca830f4584038917d0c263b3c0c34613830e14541ac8b3f0aee15d429c861320de34940df8b77070618825bbd16115db01c48be4613891611e45768b09079a184c1e94b3f830e11e42438b3f1a3e3d4a59fc2cf0cca1b7c12d4aed85a6122c23c85b707a218640e54187967e45840388359059e45dc54c8b911612347c70d8f6306c62bb45ce8187083610747aa825a967f01c48b08e6d06b2386c59f84e116ed39b68c08a9106ba2a325bbc07122c22cfc1ac82cf16ee2a441ae8e6d15192dde0389161167e0d64167836b06ca2ddc736cb091a3e3d8c0c38aed083610740b1831d04b52cfe73a8a9506ca2e32598c5531c35061e7c88b0880e30d640389121030d05d6169817502f6146c0e54553891611e4839915b07a101c68d8807106b20db42a9801d0d871af4589880f16621b0c35f918b23362f1a598c48108f21bbc24582d50a4239b45e44b138d7a1bb43758371233e2e1a1b8c6bd0d861afc5b4919b170500761a186ef09160b54240847917122c242908d1f101e386c7b181a916fe39b411d85230a860e742058b31003a2e8c5e1841b178218a432688090bd23a9c70a8b12803b203c291852106e215648bf85ef0bee00748398bbe86e3010470d839d161206a43f687eb0fee17a41b8859f8af617c42cf437186860dc45cf90731d690dc624084790dde122c16a85211cda0dc46d78ea71c2a2c42598cb31167e15ec2f890cd22fd154e038834306b22e247b1841b1729154613388c2830f01c48d7835915322a345848d1f1c363d8c0c384fd09fe15442a98a9b154216dc3328916830f01c45468521101e150c54f848108f21bbc24582d51cda2a8c29183591ec646bc54c8efd152a0dc40c38a9b0ff215ec3db862908362a8277ec3591ec6102c40785231a3e08ec2fa841b15421afc314864d10161fb42ac4187901e150c54f8e1b073a2c240d48521235e2a6416983711e06072c54d91851df901c637782d309161bb416a8481059211e416791b106d6061c5bf8e6d09f2150c038806100ba015c53f828d040229ec5418aa3153e09ac0ec896680e346c41b5835900e22a9a0c3d1b106ce0dac1ac818722422a520c3c51f0a3613b428082c9059e3a8c694803d00c2018c02b8a7f15062a6c5508a7b0a56466454f857b03b2061c55191a50506460a0c3c62904d613ac3b38186a3632edc8d7c5152179466637786eb0a8646648d4c6110bc9460e37686eb0a8e460a89dc01b19c52dfe37786ed227516763fb8b7f0b39451e21e91a895ff163c7774af19ec610748a3401d8dde1ba45ac801d16a52046021812d02562bc44088aff0d8615828d6cf9d235737a48ce51a98dda1bac2a482810d75468e37686eb2345469e2948f6b16e5468e2a486b09edf00dc7b74b4386d6441c5a091a516860d1c3f68797233a102c8d151a58dda1bac36b919ea3472c2c579824f00ea05240668aaea3430d74585519b8dda1ba48cd519f8a8e10e4358519d8a020dac7724eb596a63c4c75a8ba3171a3e4c5714f9180760b4c7c84b9589fa13fc5dd8ba506e22e52883c6ed0dd2094436e9106a337094488351998dde0b4c16486eb0a863e4c0fb85ec9f233e4481781caa32f03345ab4edb8c163b6a8cac6ed0dd61ac4359842504c239e238ec71d1f31464e3418bc89cf339e474150bd8dde1bb485e46b9806606fc35c51918c2e3b6a8c7c6ef09160b542408479170e39b45bb518d8a022e228c5c6e90d7a1afc5b8841b152546261d6832c96632cd45968b3106e22cea8c3c12b16213b6e37786e91db5461637786e90bde17c454d8edb83823b6a8c1c4390d7546061b2836b16ed45fe27e85f10ab145f65cc917b97120d7c5535179883e19ba791c40b08b5) (q (ReplayFast.packedGroup 6 0x28ba2fdc5330b1e2a341d285f30b9a162c1eb83cd0406187c478458f80ae337a2c6c48d20b2167a2b3c0411cf5158637786eb0a8646a22abc6bd23361a2a299c071175614241bb88da8a1300845cc44899c0246621e9c6ef0dd244c20c3c6ef05a60b2437585e5017a15140fb40a98dde1ba4872406f8dde1ba428d81c10b9101363cf85e91daa3a0c34786910e3224842c788f6804300845c4402d805a0f4c48b402d8aca13e2010c06f079a01c437786ed0dd21bac0168025009a14140108515030e0e9446c88f511ee0cb427c87950a46159c29c853b0aca23cc47885f30b1a2f0c33e871880430134016802501d601bc1e6807108f21ba424380210a3e108c054852909122e94207890d11da164c706448999c637a42b040a9973a2ec41d2840f11d900860268505005a009403783cd00e21bbc37686e90dd600840548b9d074a23d447b832d11e2163427c87950be6148c2f48baf0e3239f42a08b3917661a3476a40a98042013403783cd030e0e942fc88f0804301342c5802d004a01bc03885ef176e0084634862480431414294855b0fda1e5c6718021157901360378bab005a01bc1e68071009a02a424485570a12103c46e85c10a662eb22e0c6ef0dda1ba4837851b157e13e42b285c08aaf03ac23c8087074e053447680ef1075122603783cd009a02a4016852909120e9c59e88ed0bfe17d42078b5f17823b6c5dd4489805a01bc1e6804d015214a40388509081e23b41ef8e0c81531bb4374851f0cde1af436c8bb7169a155c5df404d805a03ac03783cd00e211e424384230a3e01340388489015217ea30cc61911ca1154470461988ae114c48a45fb9202115c46d44898892236a054c6bd015223ec3758683120902a628f80710dde1ba4054906f0b9207042448ac701a22d82244c6ed0dd63c648d186b116ae2ce42a08ccb175d02a63758bad1e3236ba026c40b0dde1ba42948e0d0bde17045df402d80de0f340c3802d074e23aa016c18716020954016840b00de0f3403880a9091201341d283290f2e1fb45db85618a5217e477c404d84aa02a4244840b00e20134510824f0a363ea45608bad037e2d645a487ed0fd61e5c3cf832f00023caa026c2550a1202a4205803700e217ec2b0906f1e7601322b0cb6d175a1b142948e0f0ac117ee2fd8b6d15362eb436291ac8bf701c48378a770bf62afa284cbbb20de2b12244c5010a122ec2054c037068618640548eeb0a2a01c424082c90dd60b3c243838f1a5e23a42448445050e237c45a81130d222c5a30cc51500e21bbc37686eb074a236447b8457089213e447988ef0a76464a2fdd1ab234d00b6016818780de2eaa010c021231100b65808187074a0e9c01685330aaf41bc56545338a2a01c437786ed158231a45ac84f90a7e14e459d8ccb177102a628a80a920de31a454d80d316b102a653b8ac120ca034c559402d874e0e9412a802d0a6601cc0548ab5158a2afc53b86c500862d6c7ce40a9a0de2db454d812b01522c42026c04d155914ce1d2802d006e01bc1a183910aae42bc081404d809a14ca2abc3a704aa00dc035803d029214ce55a8ac5157e1b142b0402d84aa01bc1a180710dd22884127851b1776155c0168390830f01bc1e688ea80df287c037818700e214cc1c68aa716e614a47b587eb0f3e192c5c4453389c214cc03886e90dd6239c47488e1092e0c04555406f943e46340c3806f0fda1fac3cb85e90f3e17ec5b88b830c962a8430c8b150f9e18ea325c529166d17ee29980710a3e17ec5c3879f0dde1bb427c85491d0a2cb22fdc2550a3e01c437686e90c9619bc205832f233a00942fd464b8d9e2f22037c529030e01c437686e9178e147c12a855d0d7a19bc2058b8916e62c04012832f0f2a17a40968aa70c322c6c3e7806f168918ee0378b40830f441c5e38533030e2f2213cc6ed0dd6152413c86b28bf7346c53e41878dae061c03886ed0dd617ec31d85290ffe1ac43598425087a09e43258b2d15e62c0c585804d1eb91ffe2a48b4500e2061c36b85fb0c76192e883804f00e23cac3d0879715f918ee5bd8afb16161e543cf863b0a923a1459c463b8dda1bac35886b3084a09e47418b388bf71b5c0388a21049e13b41578279232a2d122abc8e711ba1924452402d805a093c85781068a671ffc31d85fb0bde14cc0c38071220e0e345c4881115322a8428086bf0aae1fb43f587970f3e46841458a7d14fe28847b7840b0c9520462fd8b89030e2edc021853300e2140463388108fff18ec2fd8b89220e17bc299818700e21ffc30c8a1f0a02238c2058f6f167e2a8440887eb0f3e2bfa408c5ef00e220442ab4aff8a662bfa59fc40b0a0217bc29986bf081e155c3f5879f14fa2bfe81c84251e5d238e50f81870bde1ffc30c91070a6601c423c84870c96288421188dc8c97140403884ed0a3638c43258aa117762d047728de916a9192e28086290d7e155c3f6879710164674194864b15fe2a6a3ffcbb7090201c433d84870686111429985011022155c3f687eb0f2e1e7c14587ff09c23c8c8ce47ff80e629fa31dca1f171217ec5b980710a6617bc77c87eb0f3e0a2c280863b0ffe238c78b8b1b15de2a9c81c84250e391ffe30c87fe91c72f1458d8b450c22186464f8e188fff01bc581463b809e1ffa30cc02d071a39922fdc619030e01c437786eb176e) (ReplayFast.packedGroup 6 0x14fc0378b0903aa3e445ce401d80de00844078b09003a3e440268b9d0a720e1436f8e1b22da15da026c16300de0084584801d1f222e9c68f8251174a18a459a852116a6203c291823b00e213fc35f916f0fda1fac40585e90f3e19347898ea708162b8c5868f631ce20dcc54a8b8d20721094664401d82c6008468f8251065207540268381049e008468f825102c60ca40ea804d070201bc407832105aa15341a186c3172a007216ac02120e62efc0108d1f04a2058c19481d5009a2d14020832903aa13f42e6802107023d8c68f82d505922c2456780710dd21bac47388e910722f2425285570c323ca417d8fca809b0084839806f101e148c68f823b00e21ba43758ba5166a2cc42a98b9f174e13fc31483731f0a1afc5c6840b0c9a0134404432980420e1482d8b3083ab008468f82d505922c24567806f1eaa2e720b1c021101e14ec5db80211a3e09440b19073101e15040c38bc500420e0470d8d1f04a2203c2918b09035201c40ea8021070201c437488e6849f01cc55341d5873a2f1c5df84ff0af6167c3fa87f70e321fb431c848c830f01bc5d541638042203c2a0853b0a8e01bc58480711f222d4c5c68ba5166a2e745d184ff207501be010806f070e01ca04ac8cb052e22da037c06f004202548ad90731536033c5604095812a02a60698b64812b01bc54d8a8720de034453b406f80de2a9c010880f012a15042a2858f007601c479d82c909021bac1678487088a0a341c38186812b162c054809507ae0ca430f88fe812b0084054806f101e148c038854f235e14e429f809522be058a0c3ca15143a40b44e1416395222a1c54f8a830af607544008e84815300841eb8b3100de0e1c55340958bfa17cc5ab853916b901be1eb8021012a0e1403780a922b6154c12785f9176d02a6010880f030e151404a83730a4601c405485f909fa156c3f5879f01a62d3c7428b268153008404a8385015101be0108095070a162c1eb806f08a63e142a9862480df008404a858b07ae01bc22b8f850aa63952037c021012a01bc7908021012a0e142c583d71612347c7c2816322b618920b1c2d3039634fc10d8162830f008404a83850b160f5c0c3915b0aa60ca430d824e865317e42f98bae849f2b2c1d58a2c830f034c0108095070a0dcc5a78b5d16ae010c27e8b50812b00847b1848b0b160f5c70d9079166202540698af5024e2c1a04ac0210b160f5c598806f101e01c404a81870a7e187c0698b5d0be628620c3c2d3059207e43f380d301922b6204ac0210916162c1eb8e1b161211e41e880951662203c29c86251ba6061a037c02100de2c2424584790b160f5c1e8824f1ec6111c0ba424f804201bc2268b09091611e42c583d707a205d604e815c80df386c2248f84804314cc1eb83cd06521424010806f14f205d40f1824f01922b72127c3a511d505d6284806f1be2018c2a591af06520b2416783491c020d5c21d843908922c3c143812715f600dc1278f7102e90d26284806f16fe147c01083290a6601c42fc834922761e5c3f680d316be138c1a386c516c246945a343498a660ca40698b4a80df008428491af065214cc038806f015217e427e834916962cb40208567103207445b78b80869314cc0108071065214248d7806f015217e489d87970fda2d545938b43069102a60698b5680df14248d78bb700420ca429983d7079a01c437786eb0bf213f40378b2d0a5601045aa85670fd607442f4818501520eac55c8c690d7213b456e8b250bda2e02054c2610a1214cc1eb83cd00e21bac46c88f723062c4c5c388f30d221144477406f80e20ca401085330bf244ec3cb87ed16aa2d12010c3290a660f5c1e684e900422df41d38ac101a62d6435c80c915cd00862748509235e0ca429983d7079a01c4376906f0a3601bc05483d31fbe2dfc2a18021074e2afc5618ab3155e140459740218a12146c5bf853307ae0f3403791af065200840388b7b0bf6463c5a58b2d06e2010440344e98a1214cc1eb83cd05a60b242748b7d0bf6146c03785cd16fe2d2c0fc8b2d03aa224a274c4e90a1246bc194853307ae0f3431d8bad00de465c2e0463b8652006c284853307ae0f3403886eb0a02398c3ca87970bd21fb447b864b015218ec2f78fec8c971404284832900e2192c59d852b008245bc0c282610d0a460c6d7464b8a120ca40388b7f0a3e2eec1a38daf234a451c8c38b6c89d314cc1eb83cd00e22362194c021065246bc5cc43298a1214cc1eb83cd065213a42c78a9b151a41bc054863b14ee17bc2928b3c8c7714cc1eb83cd0dde1bb4837851b015213e42f785230a862cf456145fb8dde1bb45be8b810a3616762a184f889d30ca429983d7079a01c437782d30dda0b245d68b7b153241bc28d806f157e2dfc27c8b57074e2ce42a18baf03f207541be89748653163c2fd858b0a660f5c1e680710dde1bb454c8a9f151a13f42fc8543074a13e428f8aa10c76192c7bc87ed0fd61e5c4068ce3065200042ce84e90d162a0c73d81d116dd1a2e2a18df100c609841ab842508721a4c551464b953214ac54180631c0a1894478463b8d7e1b1455191a5151117ee29985f30b1e2a6454685250bf62a1c31d8b3d14ed18ee2998a8d074a17341eb83cd00e20b4c1648c690d7213b428f8a7b1542284431d835700c62a0c10090288c7710e42288aa30d7e))) (q (q (ReplayFast.packedGroup 6 0x74591913f087613b478d8761178e2c041a38e1d0599014e0398aa71c2a2c6c81f80210ec210742768e411d460f0457780c11595008604d8bc900b62e240298073154e02a406f8bb70042385458d40218a4e0074591850d004e13840938b0100421af42ae87ed0f2e1d6419681d302da02340d4823b02022b2a010c01d164614342318f0d08162f1c0108de9068d037e1bc905b15de031c5b240a980e62a9c5d580a9175601cc55380531712026c5e486ef0dc61ba437581231596239c474823d11b20e8c1d2839f177e070c81385c90b8e396443e913f0a2e182c5db8fe516362f1c5e288230c520d1c38287830fd6037c206842707f908f60298073154e048c565801d16462e24286802701362f24377848b08f21ba41ce83cb163e070c72c8797176e1fb42938d33068e17bc8498bc68247033c5d540539712014c5db836b049d014e00e8b2317121434013805b05a614f43fd86df1636014c55383691756409482d8bbf03922d94271875d0f36049c58084e10c26102c198839d075a2b2c0a480a480a714f45c4801d164611e4167848700ae3c447578b0104ba2f1c21180528137469402dcb7300e62a9c04d823f04ce2edc02d81231732110c53d4123803a2c8c281801906ca3a6c3f687590479016e00e8b2304ce2edc281809b047e016c5b98073154e2f2429382691c022e641b28e9b025604b43f58b1b16021e7c0708123207109a61338bc904d21b845db8b73003a2c8c0398aa7168a3ba4509876306d61d645c48e610f222c02134c267176e026c11f8073154e2dcc00e8b2304d22e646f8823f16e615445a242698a0600641b28e9b138a0a4c67242678136099c5e486d31439099e04d805b16e600745918073154e006413386d9178e3adc3ab85e91dd238ac5a2426796e6287c04d823f00e6007437786ed059e1ffc12c89a1132a099c1348b45163614fc89f84f91732144c8bd423f96e61af411f8a1d17921b043ff8bc6847f1af45b9801d0dda1ba437582cf176e1b147288bc70d6618ac2768a148137026c11f8b990a9601cc5538b73025644fc58d423f81361bbc3768281176e14fc11f84f885032dcc0398aa7050229ea11ec23d02d90a06294801d1646140c0398aa706ca026c02d8b730502394474d812d0fd62c043cf80e12072109408f409b84c22dcc00e8b2300e62a9c00c82c90dd60b3c5a282850506110c5cc8ed50ec61d6475b8bc7047a10f40b68f190a062eda02dcb73003a2c8c0398aa700320b2437582cf0d7609843b2805b168a0a0c08d806117323b543b187591d6e2f1c78c823d215a2eda02dc6bb00e62a9c37786ed00b6018c0c7818915de2e6427c823f176e0d9404d423f96e600745918073059e1444289912f178e45ec11f88a48ecb0b24167828500be0a1a35dcb7300e62a9c35d805f14f51aee53b8bc90d76460c5cc46bb94ee2f245a28b730dde1bac29b86bb0eca2c7469681d11636016457781d916522f1235dcb450a6e29dc5e48b73003a2c8c0398aa700321bb4375879b14fa2f1c75b87570bd22c746968b1b00b210f457786bb03b215045e24a7d8dd21bac367862b1d9228742058b89233a2eda53bcb45007a2dcc00e8b2300e62a9c00c8e870ec61d6475b8bc714fa01845cc8a77142529f65b98073154e29ee0958b1a94ef3b248bd47ff803a1bb437482cf0ffd287e00e8b230dda1ba411d823f178e1b6485847ff8a221ffc8584a1d8dda1bac8194a159d2a107c12b423d803a2c8c374823b047e08f45e38b010d9e3eaa509c2c9059e19ec1428e668d730a6c35c414181de050217fcd351b760bfa38ac3070e29061e0c3829f053623520c3c8a3054222b20b1c18702c525d628d9036922b002475448f18a1a009c38f48e5841a422a471c67b0a1517ee16c85fa91c3132c386483986161c4a40cc3010fba2ada406c303101920461518e26901f0c1410a8de2901b0a8c70b480b86022ada387c3070e1d20266fc806e900f1c9437b473d85a61cf23d5c36106da3072234c3fb01de11a43d5480198b20e9c66047ffa2f2095a1b8cd8d06e2366a3fec4c109a11fde6f3831e8feb454426b47cf857a0ad40d8473d803a072238cc3011f951b0e00e82d3042a0722274c21509d11ae68a28dbb20391a4e1f28a128d1f0d9460f468d828603bc39e468b822606ca189ce4f0625193607891648c970bf48a9463b892e455231cc2a9063d187e15190708c3316cc7fc45fd826a1cfc3c583128bf70a6c18945c19b8240722c7c2a30ff9163616f8d428acf12d47f04295845a0c2c74b411784520a5434481168aaf08b4151825a8aa708b41518303050514ce05581528a430c2c808451f87ba1352284c2db1a8513f610a8dd889d30c1473944e38356074a246d11310450f4e266848e879b130417c911e86e30d7c61d435786d630a21a4c35b18610d0e1b483631b0d0ca6108831685ab0bf488c42738a82182c771425184e63cda0eac4ed09e617120c3c0f101da20fa0b1c8ab01de20ca0afc5030ab501c61e48421029901be1748595092e1bda026c503169100ee6f98ff90956057a010c027065d00760108d1f059e00740c3838115e100760378bab0042007437786ed0a4239f45e28021101e00742a48bc900e2008468f8251007640bc1c08e1b073a013458481a90aae2f1c5df84ff0b190136010880f003a) (ReplayFast.packedGroup 6 0x8cc41042358d3208d414347fb842e37623fcc4970c86204c3c942778a22143c38040e984ee09bc0744663854a198a2e1c4af0b851ae616c86b88283127c0a0435786ce0d5a3f8c2c321711fae0158f3a8f8f0c0c4084295854a0a5203ec3bd00f90aee184910c82ff0aec0bf47b5826e38fa131c2b704c51ec609c8f9a8cc70c2433147af85323ec2122c13704891e962878a968f4700746da44e3899a38dc27184788f37133423c871089031334213c30704a908de24988f9093220f43b28481092241dc3cd84271ece119447f83e509ae1f446dc88271cae110c45c88951cb6241482a909f0e121c1c055810b0b9a19ec04284e31bb606240c580111ca608dc27c479b9ffe24043cd88fb20fe24123cdcfff12023d9c5458ff90f96162c2d388fb11fe22a444083e5022e083c45c87f50b9a166a31ac2350c69120624a88ea84ab120472442239bae16fc04e8d3104aa088a3c1c3e511fd1d9e17988e48d3b0c1c34e4765892e240a3aec19d1a310c4e18984d28eb71ba416b4757816632723a1c30d05ad1cae1718a848b3b08242ce470583863fe2204c4091f591b8e304861703f51b16059859c8d77438c5c746b389963fda2e0c2df053a17043c946819bda3c7a33fc4c11cad18be82a90970e1104fe044813e8c570fac3124613840e32922fdc4b9029917c62f686208b870fa46f5459f86ce34ca2c4c6910b1116766de83168b1308a486f4291852243ea23bc5a108ee1c4c2398df288ef0b146f984770b11166e3558e2e875b1aa41d641fd861206740fe813705ae08cc11a8fb3079516565e6914117962f840668c528ac315745fb8cf3025a330a2aec55d17da04ac668455d8252049c609455183fa40dc0fb44eba0fe27ba050c00b000a02821d7c4a301de050419187470e8a1ebc3de83af08de1042271c1a51cbd12761f084d6891304b40958cc489030b1c3884247848e0aba23cc6a90d4a13e2221c4c11b8d0c5616f8fd30629109e25c80fd200d103625f84930e4a1f120c2cdcf030a2ada1fec2f50bf50f4616b862f0df90f2e0ce81f71bb225d40e343c18996459a1dfc72b01b10eb6266870c874742240aa439f899612ac38882c70e250e0e089905c830b1ef43a8404180320104831818486f30d841f387b11e550d1e27982a5045a13d42768b8486632c247d083ce859b412487f8df3059316a427c42c78a8239346f942818d3e2b6a13cc05d06a109a62be859c84cf124c269424f8982447a11fc6b704ca1ac211ec03507920d0428e870080fb15fc03e839a83571854793415f8a4e13fc765404f8a6e013c5b18b5b02bd064620e87b482d710747124123892e12fc40340df80623bfa054c49d0f8d00be017833a81371e8c143819080b7016c04d89290b2624b204dc59b0b2a26a202dc9ab125e165c4db4053894a1d0a011caed12ed00860118bb700b61b7c0298023176e016c0108b9911b602a428984810dd6121c7b08bc901362c6c2228429122502a600e8b2305a61bac5c4835b1756416c6e58b6503922efc0d5888a80a7236c0118bb700422e6402d80530a76037a029c8db00462edc0108b9900b612042438053088a02a404dcf2d154e0d8c5d5905b07062d940668aca80a7016c0108b9900462edc46d80531792026c16482cf12221a1445e828d0a7e037e49e80a88137014c0118bb700422e6402d8ed3168a24443428ed50ec61d6446d8023176e00845cc809b01533a948bd409b80b600740548b2280a7008c5db84250136014c5e440a99e363c945e382cd1601026e37686eb0a761ac2029c6831201008e127805b00461b5c13c8b4500422e64294801d1646140c00c8365232a13b42a08bc5058e2eac0298d372071014e00e8b230dde1ba43d087a50eb21fc4719815f035217bc2f885c3177d008e0108b990902121c5e48073154e0d940118b1b088a10a446f402380422e640398aa706ca00745918019179214a4281854f0dd21bac0118b4501523a6c0af86bd1122026c2f7826100a63b5473c8bbf0ec61d9c341867f0eb213ac51385911c6502a61b2804318cd026e0108b9906ca007459180190a52140c375809b01be1a2405490391cd205aa06fce790d062722054c1a90a9e224435e8365003a2c8c00c85290a061ba4344868120721e843d287591dde1fc40b6859102be08ec5df85ef1bf5026e37486eb144e1a144e34053803a2c8c37786ed0dd2145c849866f0352102c20d8b211711008e00e8b230a0600845cc805b0dd609dc1b2852911d222d434886851d7a40e2010c05b0042008c5db853d1279008e010805300462eac1b68f5f154d008e02d8021003a2c8c28180a91602008c3ac87ed0eb61fe404d8bc909122f1409183c101be2b2a091c527003a2c8c281854f0dde1ba482088910ab245fc2f78f7b177d037e00e8b230a060e741df8bbf035a167a054c01d1646140c010848b08f21d8420e84ed0a3239045df839d01522b2c1e881ad1d1e3a8c3ad8aef0ff2167c0618bc50ac22d92054c021083a390402983c117560db455380571e09014e00e8b230a06008404d8bc900b6122c23c805301522c6c06f802316021d8420e85191c820f447638f0502922a9c03a80191f1d037e3ab87590bd21fb47538347168a2f1c28e8b7e8047007459180230dda1ba40b682cd04762f1c36e8e928153008404d8bc900b6)) (q (ReplayFast.packedGroup 6 0x1a43e887d51b721cfc099844302222232061c8a511d2239c20688dc80db313c0368be7019a315a036cc4f018e030c5ea40239efa133c5918a130046278c04e845107ea0f8403649e39efa2c8c50980230896133c51c8af507e602ec2c78b1d163d008e7be8b2314262cbc7be82031646284c34e84cf15ea0fcc05d8cb71046135c3eb8451165a1ccc4f180229663077444c4b239efa2c8c04e8d311662067410a9009166b071c28d8a2096632c8c597c0bb013a2cb6267845100e60fd41f080c0964b43848438106964704dc7be869d099e2c8c0ce8215060a432c57a83f3164a2eac57482d721f2356461d90d7018e319465b8de122012ca68298f068a37072c28d81c69647133c57a83f301762c8c65b406d9ab2435c57d806d196d2c9e0c4811b1e1d2c9651c8af51efa0c1410a819d0d3a130426a87d11b72381c72b89dc9647208c05984c1130e25945488978963f130426a87d11b72259a58ecaf5016607746518497092a082c51f49679cae259a58bc7d11b72110a58ac0e5078d2c4e2668ff69623188c31085631fbd292623a8b9a85e308441048898828f2934524814713a90bbe17782f112cd2c3e25a9128961b178427146ad8d5a0a22585c0b312e12c1e6ac8ca501923032506cd7519ae04b461d4a07a1fa1d0a4cacf631faa07323a1c6eb033a1d0a4c7c897121a0b544844583816625fa1f0c3e507c22862040c583010120864ca8821131e26fa502d0670e2526564108994933b046c08c8010932b0a8414d899493370a5c4ec498f853e263a4ccc999133628343248a049333281c4ce864113312c0e46a8299116508e611c84f503292c0609b82d71e7a06742f648218532208257fc22d051916ae2de85ab09f12a5e54b80ba95fb17b430e4afb95f6032c0618c8095f737bc6ac4af587ca0f7451640a7996e369c6cd80a71a91008e05e80231b4d2bce0948d7495e30074811468f9b120d5c3478d8295df133c1fb8693018102a607880a895db125c2498a4a818330ec65b80c1190128461f083dd14210106286804095cf00ac2fd4ae3820e004404885fa95bb001c08385fa95b3295c0a389da84472a5c11145bb8b7619d256ac2330eb52b3e0ce8217038d2b2e1ee8a2e958f09440c58fdf0d852b1671685fa958709441258b6703f12b063e5845c957f1aac5404abd8972213255cc00d000a041a3f9c7f30bb61c3a55ac12719a5175625c85d49547087c8654a6996ce1882079c3d901e5013e013850d009d278e0438aa2937b06246ed44778bbe11dc7fb847315021a6c34a8955201e42fa4aac7f3229d1b1624984951469059e10486c482cb05940b3871e8bab26f418681370dd23efc4aa8b051ff2193c32d81d50bc2175433c80e3047244d42fd4955960a4304630864f12a926f687f82cd209225562f0869b229d254e0788130882719140788412922702342cb81b0859316ec1644911941628244de48bd94d2299c4f1472f8e5e2552342c8bd12221a14489493581423a22397c9530d0a24d2131d06d20990776260872f0885054613181510cf61d4c6dc88e10ede1e1c2e681dc84c70bcc14b811102a21d4c3a88db90ede1df43c382628fc301cc61d45998af614b431485990fc1092e3768e2882f70c34375819d1a62027409b824b039a13c4636803702f5092e09b809d1a620b5c12581cc95673d1408f4aaf9026188a2d2c2190b16005c2879009033a0ed440785a50a7e391427c86ed04a12ab610d9070875f022c1ec83ae954f01a48774aa380d241d2550c0d118ad2a7e2b2818f0a992a662db809d1de92a5e10b875c857302747c441dd85720772509c21514252a5619984608ff30a7c3fc423f98da08fa548c2e507b52a3610d8638950f125c88b4a83822222f253fc085002129f633d8a7b901a450c3e34a7785323ee250fc69b11c128768028e568e4b1c943c94a159e2a37b41334a138552406a319c19d061a177c10b8a811bc6319431985491fbe1fea4e4c21b2195271e356880c938b15ac31244b18962394c38046658cca155a31ac6e10ad218d427c44018ca21b842b4840109f126a625886fc8807100c11849a18bae11da4cfc2f30f111e4629d89770ae110863c88ad5084217ea049c093013200424bbc5110a1e44ca3c8c0390f223f54899468186ee118a335c3ff09661124335909d01fe34fc77b842288430f2489943ad9ff22c142d08e530bb60eb2136c4970d021e4a131c26304d908f625c823d0bf600e421083410a3244ca4bac2150b1d24f615088b4925f0d3c1a884ed000a0cf2496ce411f0e3b72472c34f1f822392494c33b0672001469448e58bb6238246fc0351db911c6256813709922c147fc85170b4211e447085db201e4034316807d07360f542fd441188e210422fec0f10bf90e7e186839e8f7f1efc0a148d9827a056a45ac2df203922461508788862b084418a487d86160e7a411c0b313051f1613580408f0b052487a8106837334fc07f90910372095a236c4b31bfa108a054c7c50152208c236878504cd2176255884d8dba1bf2410c293052e266a409c05d103d204601890cf0205095618384b504a90c562c98314900f201c07680f110b9201e42680ef133d012e0258ed88fff395c6dd8db0862b128418a427f898209ee1f2916a81bb188c2be8624808b09fc13d82d68007037402280028d33) (ReplayFast.packedGroup 6 0x10ec7874481897212020eec1dd12f2445c24b849103ba3df427785870a2a0f9423287dd1b8d14462888a308b0f36dc51644ef9efa077488b8497092612442778a291462081c22587cb017628bc4d180b3053e329418e8cb28a370ba450a4515947e120452045119ffe28a2277ca311f862502274c98d1fca249a23bc495086e3f942064437a2aa276a206d15512650fde5298fe512910e6e52c89b51fe6296a1a5c34b07350f2e2b286228717083c2cb808d0f9d07761ee8895092a07721a6c67d011a083c2cb81af11e20ec21a5c58705ad0d1e1078912864f0d3454f432588ee1752187c4f30fe506e616581b885db0c0c740428b85f60a2a16ec02311f50b461848346859314042cf42bb8e7a379a145c1150b1109ce16f82dd10cd09460768dc4848f403437e4213892a124c51b41cf864e0c9438f41c98ba627f20bec02919c100ce0be8037006617ea014c02915cd01ee083807b0bf506ee10a8305063e0674123419f802e224c168418f9c362bac0e4418192ee15ba053c5350f89008e7be84cf0046029c0c7818113c6067a0c0cf7d014e08544c783052012063c0ce8023099e09440ae81bb055e2b1c0118f7d014e40240c78215060a263c0ce8251099e05740dd82af04c209cc05585ef03a20c3c0d4880f0bba2d9c7ef851b0d8642dc0438e8904ea189401e805d00b20f5c1f783590e6e084c3b985e90f3e06046a38d4f051633aa0ddd009060a08540ce8b75039e06ec5b38c65159d09ce80483b50bba0c1410a819d04a20f2c7ef82af0d86379a128c24b18da0aba0c7cf7d014e402410a819d099e063c123c15d03ff34c404e8b34833f40241828215076a13a42a28693033a411c0ae82bb048e34c20c7cf7d014e085426783f315ea0c140ba818f18de30ec7468e8919ae01648694175833a414c0ba418f814e3df426783f3042a1c6a0bac19d165210320afc6e91ff212e40cf40dd8bae2012053c0bb02be029c06e818f071a133c0ba848c831f01cc0afc0bb01ba029c267817500d903760538f7d04362a2c1fb40c3956a33f2053cf7d03fe030c2c784cf02ba03747f8802311ce057c0398359014e4184176415f80463df40ff80c30b1e03747f888e70176133c0ae871b07e60fbc830844902bd030e164835903fe037405380c31a360e3c31140c3899e05747be80dd03fe0b241ac80a720c202ec4c78ff11c321c6c03683d704e60c0c4b48989063e0d2c0328251031e0e2c0614273889209ca053c0bb099e0fcc57a871b091a3c1c02b8055014d0b2603981ff099e0fbc05d871a84e728e446e87fc84df02cc4c241ff81763df410d8af5099e0fcc65b81cb816622520cfc3d10591037605d80dc82e335246cd8d0f0fb236aa06ec2731efa0374770853902e2163c72d85ed0342072a0b8c0dd0a723b8413980231efa05c4306819f0bda13bc2ba838f0e35073e39e87f6833f0c1c83885d70f362bbc28a8511055e3ef40a4819e82e3263c0ff40dd839e01cc1c6827302e2396c05e8f7d099e057483090ed0b1e008c31280dd0b62150433886a507ba23aa0e7c1711cb602f47be84cf04e60574181831f21da073c1f786090e7a01b44b48989069601942a2826f1601073e31285950b6240dc1348969131201920b8c273131e008c7be84cf03fe05c421b81cf02ba01cc0119061071a112406e8a9311ce1a965088da31b561afc6d441cf899e05740118f7d04e6263c0ff90610e360f5c17641719efa008c139898f03fe133c37584cd060e41c438885db0bae1e6c15786a51fbe05c40e7815d08621ed20ffc0bd0dd60c1c18f81ff055e06848254805860e1e6a21bc8050a8210da46ec7d11b72110c46e4a11a23628423aec30304951c6e86c8b0701a6032c5f3448d95f61d745508ca484e73df410d8023099e02f41f984cd060e1c440ff827309de1c6c0ae8af51ff232dc6d18823091a112451041ff817a419c0ff43cb860a08541da84e9079606244b441fd842a13a40c481fc931f005c55888938b16417a246ca39091a28421e9c6eb07a5123624682371662263c0ee8893113a164c7354aef8a1e42d2565c4731d7d2a362668fc48af3110c44c44f189e215e2510c765142215562aa88da9423077444d49e3952e05724c4c11b12d305744b0cfb302921a6608c869891cf0f745198acb0fdf126c4e5411d9d56028408e47758166261a3afc0b31311072e7a481ca823b433c08e475d95f632da349c6ed0b561cf2011c0231f05157610a819d1f8e13f2206ccdf038d0fde3c182ec844b13b411242ed8eca077444a41bd82721d7a011c4511efa008c0de84b9160a2a2c7ff9061099e0fdc34986dd063e0b1417680731c46052489c855d049d06f62288f7d00463efc7ff8ff9038617ec54590611e1608545928aee80471144011415f9472077458f40dd8c4603742f640c385960b4c0de8b010c39008e7be80230436133c0618ecd151a02ec1628d1907de284403990d8818701cc7be80230436030c18f82c51a32284426783ef216602ec86c40c388963df4011821b00e627242f7869d061e06a4267840d03a21d741f78a11018601a460582130dba1b5c36f8775186e30e461987ef02bd10361478f7d043610342db8d311a320ae451081a11dd613b457e440d942228e420648dd89ae1f446dc84c11cae25844b480a912d9103626080c309a2))))) (q (q (q (ReplayFast.packedGroup 6 0x206c23b4175800623ec24a83dd097a13443e88db91a46261c3e6892482df046c1ee84cf02de05d40cb83f302ba12e45828ff9064a1b3c426858b01761c3c8388cb70b9a080c3fa8822832f133c0ba81a9060e0f74001815d04b22c147fc824507e611742308e2d0836102c1ac85fb1b1a09345908d3a82eb41840ae416f82360c1c1ee8003099e3e0c09b839b02de0e2c0ce82152012432c1f98175024230ec637871b0dae01a46328e89032e01740b8416f8006046c7c181370736125416e83dd097a13443e987ad060e1bac267834d071606741178215201205bc15d87a3038e162c0438a9d02ea0ec406d83f30e360c84855438b82363e0c09b839b05ba12541ee84bd09a21f446dc8d230d162ccc15a882307b6261a1a6c38b02363e0c09b839b092a0b741ee84bd09a21f446dc86eb16662e8405581fd13ae0d3421b43939a460e4c4c3439b892a0b741ee84bd09a21f446dc821b0736101c1c5861f0765101e4e483b39a46259a1cdc6330e850e2e24a82dd07ba12f426887d11b720e2c24a83dd097a13443e98dbf0fa236e41c9cd2312ca3fcc4c2438b9a46261a1a6c495097a0f6c15a868a85a33fe425c86fd0a2e0c3c80a42598006133c25c90710dfa3fe40e18ac4847f150411f422b87b625320f6c22b0f71068e40a90c9020d052e0de810682373df400181a311f6046c0f6814b000623ec24a83b3092a0a9c859834c8297052c00188fb023607b624a84bd07ba13443e9876912360b44445414b83da000c47d811b099e2b041ee8495097a13443e98dbf0296455410c858f096507b600188fb023607b412c42d187161a2a12cc495097a0f7426887d30ed2246c44588b1041e165c04682e11b661a2a0f6cf83000623ec08d81ed0bde2c147fc86370b160f7424a84bd09a21f5439f87270fa61eb4445891f1162023414f8113218e0ec436386cb208603c43438e0c83db125425e83dd09a21f4c6df839a8237000c7c188fb092a046c12c81ed1426000c1a688fa83db12541d9849505a21ba40f642d1897a22c448d8a91124109664e483b28237125408d83b300060e4c47d411b80063e0c47d849502360ecc37488fb092a07b625e84d30fa236e40f6834c8237000c12c82d1092a12f453789b9152229cc374811a84b3125412c8393092a0ece8aa88c6872725d41a6c119113d0966830825905a322c4136892084b3086c83084bd09a61f4c6df8a7313720b9437b858b0e7a046e08d915513d9046e25e84d30fa236e408d81ed966602ac0fe41cf8006073a0eec0f11da1073e0a388fa835f1a4421641a3800623ec24a8146829712540a5417394121a0c4df414b823213a20a3c3010d15046e4c58a6b02330bf4345410f8d460c2409b82a505a208b434b85ed164e38ec27c81190cc642140b9801104b2068c578410989324552082c51510c1040624984970a2103d64c8840710a5000e00188ea81470a4c4a940278a32147437d4003899e0584260849507ba13543eb8729000613340ee80270146165c10790830c01028e01180031cb6130424a83dd09aa1f446dc8e571265009e2668ff7092a13041ee84d51cb6167a001c00315ea24140518003092a130426a87d11b7241540568827213e043408787071cae1f5c39487330fa61eb43b486bd084a03d404688ff0b2e083c1d88605035e2a9c27380270e4103d6011888081471624267816100063e0c48283dd0fa2209c6dc802303ba133c84f90550e121c1c08580ab0b9a19ec1f980a3097203d46ed880d0312423438d80c118760c74080812b018503d629687d11b724154056909f021a043c2608e570fa6167c2e783dd0f5a1da44ec834d1265028e26080230b8e0f7426783f31b4a028c3e685971231028e4a685931291000e24a84c10a3e000c7c181dd099e05843e98dbf0046086485990cb157a11da001c589099e000c0b0406d86123a02001c3dd1f061f446dc84c11cae077400180a313ba12e46f985a10b5a162c85986fd0dd2086418284c10fa236e43e981370b1e2b0c16580f520160424036828d0216046c0a9908d01561b8c38d406d8432163c3dd87ad092a06240f6908d00da021c1d9846f14b226d42098a4c81eb0864182911108da1774357828d03f6042c29940a3897237cc2d085ad0b1642cc10c87d11b72130472b87d30f5a209c0118495213e415431787090e0e042c087810d015a11b429680a3028e2764206867d011a0ecc1d88393039d028e05680ab097237cc2c586fd0b1e06247d78675211a189c036808702020ecc1d88ccf0726031c4788c008007077410c87d11b72130472b87d31b7e3e0c0118495000612cc2c785e91241000e0ee8219060a1f446dc87d31b7e209c01184cf213e415431787071c0e042c33d81a3020a052c23b80ad01560434085813d0b1e06242e5908d00da040433980a3199e004c01a80c7184e31246008bef081e0904001873901e9052e23a8473029611143408afa820b07743e88219060a381c0d281a3104e36e431781ef0fa636fc23b90b30316062408244b393de1f3449c446d8f9644440c582ae820b0ffc2598dfd0d320534008803508da112436d909902090f2e2ee83ca8bdb0a9469545e99fca25743c989308bab1304326459f8fa236e472b89d68b13130424a84d28b0f044417c8250811f2be4047876a8a2b213c326885289df) (q (ReplayFast.packedGroup 6 0xe2e1f289ae81871224061412997fa306c0948bee849f12141c54143849e050a1c5c4af152a108a1a6c3e9138905d60ba858505d90cae0b9891085330a6482743278f721edc3bb83950f010c4e35e872f0d1224e20d7c1af13d50c4634f86790dc2175c2ed865085f7304c60a8367181d0af60708e7e81eb448c07a428b86021a0c1c1408f85ce023a051c28b022a028a0eac1d500ed0aee4bb881c85230a444d485a70b7219542f0859a8523331c4d484b10cce178c2cd427184e2169c2dc8b0d08f2195c2014271896a1c046638b0f0cd2178c27142658ee23a62126d0c118c213cc2f18954806712e47f3803284931c4c3888f8d0a82419c35b8431202508ae2b48b6683fb177c540869b1d71077e2b485b10c4906e63558ada833f441479a41978cae403a092c5db143d045e1d68470820b1a4414841019fa237d428b84ab0dd20c1410a819d2012067c3ad83d102b209242a88935220a157207acf85039902fe0ce830915a901ee7fc85ad20c212e44d081370dd60c2c03d822b0249016e02d80bf0006133c3e58f831f7e117202dc05b0236272c31d88f4817f016c0e78003099e03d447d8101017e0484089816105a22bd41f98d0e817f040400180f500b6046c26784b911f61bf409081131ff211742308e2d0816106c1ac85fb198a34141268025065633a43ce8723055e02fc67e4101800623ec02d811b020a272c0809154820b065c188811722aa125c52140f5820a03d2084c39b08ce4552082c05b0006048408d8109037212f40898fff00ea33141da8104837304244e789a70baa3ffc51a4109837212f408481df22ca2bdc42941099322042442741df81da214c08b88648373218c4d384c115ed065e4c8863b135503d602d811b000610640cb8f1f0fa61cd48aa80f4832f28ec4e78863057a269a03dc9a1048e13b41d9405b9efa073c02d8f83026e09940cb807b03470a8c34f90cb0cf2077c2c2817480f7073c7c1805b054604dc1328003099e01ea0cbc05b05463e0c09b81cf04ca000c26782a500f706e422e405b9efa016c7c181cf099e01ec57a83f30346065c26b87d11b72073c0898ab71a1e0bf40fe8fff064a25ea0d1c1cf1f06016c03d81971f06073c57a84d70fa236e426783f30006044c08c8d0f03fa1af40d1834c83fb065c59980ab0972073c37e8df30a2e046c00184cf1c5a17ec4bc838b226a428408f407b897208ac03d405b9f06073c08d800304e2016c51582fb0006046c0e78f8304e228ac02d8f1f0fa236e408d914513e1016e47d83a10dd6016c865867920ae2bd425e8119146228b44bc916b03fa21fa02dcf1f0fa636fc3e88db90dd61a2c08c8b33056a02ac15d88f50dee09b402d81fd12c50aee5218a3d12fa01bc0fe894284e3073c08d800304e20c4c15d82fb892e447435c89aa85773c7c3e88db905761a7c54082fa85770ec415d826d228a265a189ca3b13ea269c24b82df05e6130414d831284e33e0c0e7811b0006133c0cb8327074209c2193c2a721660c9a138cf1f0fa636fc3e88db9166602ac1388392876b03b407789a48767176c2cd43b1a28a27e217dd145023225ba15dd14513ed09c610c85df0575084e17e90f6839f046c0e788f6835f12fc17d8691035e119c55541cf839e09c40cb811b0426202c1f287dc8427051c83f82131ffe28f20e7c11b039e0e8624b8a3084e3046c13888f687370be43448aba84e30e841cd849308ce12447c1811b0006133c1d88fe120022694362823d0226202c1808abb1b721a443c389cd07fa09c44f943b18006046c47d907f11e50e861cd8497074106be5708115035d0e8608d88f48737073c08d88f6868f36e48a2431193a209b44e9422f9f6a08ba127c24f0e810afe10c858e848b0a6c16c8310828309140a083a707421042127c7c11b9909163a082450e89068e47d84b9084e12ec26887d11b722ccc0558113049e0bf41838ff9160a145c2d4838b068e261415f859b1f7e3ffc82490cb054e15cc7bb82890bf624540d1438b826e1d0c87483b4869b3fa47cf867908e6196c7738df280f73fe42d689a120c204dc18386eb0b36176c3d89111201e1d740d3800700f50d1e25e84d10fa236e41d94327860e1bac34f8679054e27241938e9d0bae176c3d88401122a047c08390a102990c9e183869f0cf23fa415390cb0bae176c307861108fa0a2411a84010c6a29e42af8e7d08b614741c841258b36176c3d89111201e092c0928add034d0af62608586854b1a7c33c8e3d054a175c2ed840108b50aee40d907084e340542b18ff909723ffc86582a706061a84305861708b60c9c84682598722152c14482850466047a122c7bd08d108be32f8aa9054a08b476b40a38ef6028a115c9a1157e16b46f94175a0ce179c2a287c682df0a8c3d3411b899e058424a819707ba12f426887d11b72046c00184cf02de05d411583070dd60fcc0ae822f17522c147fc85170b8a16042be82d70e1e1b3c71684f719ae09c4579422f860e1bac1f9815d1752343c5828ff90242145c2e285810afa0b5c13e870e845705745828d23166602ac44a85df1502086485986d103f5065e00188fa82eb05bc0ba800311f612541ee84bd09a21f4c6df87690d160af415a83f7068e08aa0bac16f000623ec08d81750bbe0864859849507ba12f426887d31b7e1f446dc8b330156) (ReplayFast.packedGroup 6 0x261a133c26714ae09c624b811884cf0a7c13680b319660c74309894c84a7081c22180b305fa0992127c20b041e21d211ac679054e432c307831083270c1c0d9869d0cf23fa4153869f2196175c308860b0c1e11f431a82351e82116c22081931e9a436c19a4247842e378a0b9c173141e1a244e042359c2e08d433b85a30a3a2b2a0fdc5db0c4507be0e48a0283db1c0c19540f59f0e03d20b9c42502e5045e30c811683af127c82241398c0e169205fc139017d06ce276830e835f0c2456141a38f0a01d20afc13702bd063637683d082f3255c80f895882eb256c80f895e804f3d9c013833880df062c037417187ca20220a6c4b91ff216841234093812605320abc3e514a1053e20a83c4808b133c0b08045000604c602d84cf0375043e85085fa808b011402d406f9f962aac0eb90c5036501960c58afe808b3df40228003057e019424b84c109a61f4c6df8f83008a08ec0018ecd099e01bc08780ff026223ec34582b50dee1bd42c58637049e170c2304131a2aa2c4c4ee410f892e455426084cf0262043c4f6413196261172087c9e10a3624e2037c49722aa0864182893313b2125c26084d30fa2209c383867d0fa636fc8aa86e505d24524091863f0b22209c6dc83011c0e427c38487070332043429681ed0efd01960228f8300ca0a8c1169091008a3e0c03284c11ece000c0378aed09a501be15182190c3e3d9c3e88ddd1241019625b800304323b3426780651fee2c4c23e846108ba0ccc12b80ff222901967b380031d9a019403781af11f611244ed867f021e36e451287d10939043e24d8a5a80cb124c032406f94c6277c24d8a6480cb13047b384d322aa1f444f7882715b101167be8f8302620194267810f11f6044c0378157092e051c3458f1f22aa0ad43e887d313ae1f046df8ae5008a1bd45308637029d055e0ab81a315ca115c4eb8a230cfe1d3424e4157899e051c8aa8a71008a275a037cf83021e23ec0328157092e051c3458f1f22aa0ad43e887d30f8236fc03786f50c6e05c4572893282e3044c2678933008a155c4a888e314f5055e0988902829f142c53e8556821f3e0c09880650006112c087814f02e2125c0ab827f126505c657689db02af04441f283cc8263016c2b3806580ca016a057c4d90bc90196267815d00ca34fc07f816102620c747c5822d0f96055c05788fa82af133c22482a48263133c0ae80651a7e05842c78003208e03fc0ab86eb026205c447d4157899e058403287cb02ae23ec2c781718f9602ba0abc4cf08920fd41f080730aee35646d18c3b22ae1d942fb8719041e222a098c4af07fe13341e990dd072e19b432c84790bc21c52032c4cf08ba000c267816100ca396c1388130829f2bb40ba40af8eca1e0c08980ae82631d943c184d70fa21f4c6dc8dbf098202bc098815705f2275c43c806f118904c60a788810736240a057c3cd11710196267816100ca02ba07bc683118d01960018065060a133c098822d0546057485184b71e02053407b8171050610f43e3417183c6062453f41319f0612dc0bc86fd0c6e1e0c0b884d680cb163c03280ab09821e0c26b87d11b72395c82a88c680cb000c182831f0b1e01947db81fb034a133c0ae8003026205e63b29155117105c63ea8727053104c625b8e430dfa091c129818d0bf642341e1871a80cb000c182831f099e0574823817100ca07bc26088f904ce1f44703891b124209fc445406580060c140fb81a505960c7c267815d208e05c40428f01051e0d346ef85e502f2150c762825d01d6130447c82670faa1cfc09a813100ce042c032434d860a07dc0d28a930bc905c625b84cf0dd2390c37e82c70b72195c1298269206e17ec1e183bd0866118c1ac878302e10a664808905053222e2081c1bd02050c4e6d68d9f0852344a094c20d1109030e0618128854b01cc1fa83e11419095e1f483cb0b460d3453441b58d060c4a024c2a11335000e0018f7d112a016c02485670232125c24981b506060e8c3328a4a836b044c212812101761d5a022c6eb054a0112024c42505fa044c08c8467157619ec0248303045a0a8c1d1880d0f8e245402f811f0272163c12b801d036a423a024c2fd156e36e43e884d707ae044c08c8467157619ec249849700b610942678121076a3d9c1d98049035f0f6c0d78a7287b704242754049860e2c64387871108c2176c23f85c31cba168c0248c6c876b0bf455b8db90fa2135c08c8497076a1f2c1ed810907ca29b21edc3e513cd0ed621280ae8767298c08489de876333bc18e8cfc83b73b040ed43a381d60bf425e84250232044c23383a315760a3c33d8e172286389a08dc39d0235000e00188fa875b2b4c4a7439b892e13040d984d302161f4c4e38dbf00de05d68aa89d680073df444a8175112a0e6c0018f670982371c6dc87d10743445c24b849d0892286a1cdc89500063d9c1ca4249840e3a620bac17504910e565769116849302ec267824908920f841fa80b3196d09261cd839482eb133c0ae866b02ea445c2498a471b6e29320bac003099e05740ba84b7208e133434e830704910e6e24b82fd05aa208c0eb439585fa130405981571b721f441338a4a852b188431185630b45068e24b849314bd011614a8fe90a42068c241804487273d9c02d42a59cb60a92084c113021105d609b86eb02ea2a3204dc09b0aa5))) (q (q (ReplayFast.packedGroup 6 0x99c48e426d8c86191452f41fd894a07f2133c6f1015a242c32488ac84cb06a412a808910b10976286816c83b7076c1b88349184d095e6af8d6906be304a0c6c6fd1be606342dd42558116023442242539a2630fc0938cda849f35c41278d7f0bf235e2127cd71049e17d46bb424f8be635c2126c5d3120909261be8f5880930124581424384ba08b41584237883a0af20f7c1ef0d1e0d5c3d540f78d1203da11acd631ade0e9c63c417582ea386a111c51d1efd07be34781ef06d20d6c61541ef98420d8c6c24045808a07bc4b941ed853e443a0d0c4cb058a06740d08a051f2905ce0f681731415087e7258ec30781084e8b49001020d07f6180915282ab131c180878f02a902d60ac80b483bb0bf405982651a45076e03384e106860dc20e7cd4719d610a46a740af9c0602ba0e4c5130a3218920ddc3891cdd019618486af00c906ce05982fd1b2a1db4124400380060de20d2c003117d064e0018906830b000c1f3417b8006285a09fc2e7027d054614b811105e60824059815082f3217c1ec885a82eb114c7c2405385ea014a0b8c19d21ce37620b2c5ab02f5051e3548fa6828303bc24f83fb098a0502098c383030a1b0488741238a1e3cfa08dc6ed0dde13e2086c4ab059904261868f94816330246a880cf18d502b6056890d0c8622aa056c6410c8a22ba054c2091ed1021625c8137160a3fe4805807d0109024e00188fc810b18b4807406f85ca1b9411482c11c3d01160e4897080073e0c02280031151016e108891a800701bc09881090152125c0a388fb000623e4225849722aa2762001c05b00063df4037813102120864865890080df000c1c989028007000c17280a9092e04c425f84d302461f4c6df86f50c8e18f403784bf09a61f444138db90dce046c82a909f0e121c1c056810d0a5a15ec193406f826205d4001c06f0262024c00189d7010a126c5284003812601bc00180859ffe294a001c06f012604c40588003039e016c04287d1093a112450c40b1812604c447d907f122d024e04983e509ae1f446dc867f1171024e02d806f0006073c1f284d70fa204c40588085904e36e425b9055213e1c2438380ab0216173433d8085137a37f434c809281630f94098881911f501be098817105ba23fc09883010006073c02d83e509ae1f443e98db9104e1de482a909f0cfe1c2438380b1015a04342e885cf110205944818c61046e01bc45c416591f20b840788901053e19f43228165048505c60a3881909260f944844157909a0a22098c0031209046604e82230b7e13f2084c497097e1c9202dcf83112a016c47d84431b721f440ab83a102e1016e17e815702e2130402d8109088602cc3a987511b721dbc3e187d1093a05e481684570232044c2338497085604c449f41798006115c1388a268213055c0844175892e051a084c4430eaa20bc084902d1b721f4424e87510f861d4c3b780b305fa130400181190226119c24b842b026205d2084c4431b721f4424e87510f861d4c3b780b305fa130400181190226119c24b842b14e6257c0848131840e066c0ed405b884a04c47be81791392048402d8a97206105e621281710262133c02d8a9908c105c644a839502af016c7b38131912a05c422181311b6e445c0ab8db90fa2135c527844907c105c60988db7222e125c529805b08861d5441781311b6e445c0ab82fd1f9205c432e8a5082e304c48168db7222e055c2338fff088636e43e8849d0eaa20bc3a887c30ea61dbc05982fd0982000c0bc8113040e066c0ed842a82af124c52341318006069452a4023822623ea001cf7d000604c4022815703263e0c0b8838b00b6008c26b87d11b7219fc4c9415780b606cc7c18003049a064c0dd815709ae008c3e88db90cfe27620ddc05b03663e0c24088fb02262a2c0c9829f021206ec09089d71266083c1d841bb80b606cc0118f828367016c00184cf037605c62608171120609ec4404171832623fa011c48100060c94267829108b9000e01188950006064c02d804504aa133447d838b09ae084c3e840238006016c25a86fd0c6e09542668a8b032602ec0118fff11f62a8c090817113ae0f9481881dd12fd05c61498115109a33f2011c23b00b6008c0018e430b72169c2c58a8b0326087c83882af0b3617341f2824f0fe9008e02d823b0006390c2dc85a71516064c10f9071055e166c2e6888504a62262001c023112a000c0c98a87034a26da011c171004623ec0d98497023222520d9c02311f612f40fe8db90fa208dc269417184ce1a7447d81b3092e08d424b84bd02e20b54492423583263c7c3e88db90af106ce0d983e509ae1f446dc81fd8886261a0d9c19314a506961f28b1709ad064e12b83070366064c54085df04323f8c85981fd0d2a1b540d284f90c3a16bc02d41939f06095c34e88fb05a2133c05d805b032604848188894832708d40c942578726095c7c18023155a086c267805b1a6216dc15c8eeb0c4a0fa42304257808a09b485982af04da2c4c02d82191502133c353825708c109b60228267112a09b47f885cd04a624aa136c8fb04e226ca133c30704ce396c7f884cd0b9a1c4433d826d0ff2130413f8a1d12d509fe2608253143a24da136c2671cb60c1c26687110cf609fc3ba826c84ff130450e89ea84db396c02280bb053e0abc6594267817623ec133898504da) (ReplayFast.packedGroup 6 0x2f6c5f2824117ad03b60768b3280df024c0ac8219028a3d9c049806f02a6113c47d813f04b625b4140898c827f086c0a28f67012601bc22788fb1a4603b63a78735108203b409f888882a70514049844f00de3d9c10d821911f6054c0ac884082a7227417b80ed05c608a4325888908d609ea037c1fd02fe066c049844f02a623ec05986bb00de056441a417f8126113c0a988fb098a024c10c888d0b0e0564418415383fa024c140815902fe07742528d950e8236e40a28f67089e23ec26282190226054c12d875e83bb05147b38093089e23ec10c825b109505fe04982a7060607f417286e5028a113c47d83eb0432080c0cd82fd01662adc0ee874f0ea6089c2e687170ede2b7c30d817f0ada1f9c039806917cd07f6049844f11f6086c10c82c30502056442281fd094a192a0fec1fd124d0b0e049844f11f6086c10c833b12461314161433b8126113c47d821b06750b0e2c382c286771314128c2fd02260944161c159108906ce10c80ba828b086c15280a511d608640a280bb03660aa672580928367072c12a85cd0c16184462a8c530752225441e81b31101051610d88eb054a086412a8895107a241444084a320da0512152c1590125096e405874f0e6a056410d8219113a20c45c78874816b086c10c80b481cb0aa410d863905863c245568ecd0126056422c845509ba1384152833b06860394311825b0ca609a4160425b8552024c22a82a5089e13840ac825b0dc201cc854854104630d540ae40e58db21b4c2b1825b214e3f7c072823086870b0c68e862510221b6412d433b81c616dc26c85630be1046e2ec811a866b02ec5f343338f0e4492197c41b02b908fe11f8712865b234c105888e86570d642ad432786b20cba192c35906590c8e1ac8344863f0dbc46d431186d6236a187c3d911b50bee1f188da85d30da446d42e186ce236a16ec36511b50b561b188da85a30d8446d42cd86be236a15fc35d11b50ae61ad88da85470db446d400186c2000204dc2a3013509fe10b827e83bb081c0ee406f85f201ba027c361009d048e30381228377144c0dd429b9fa2024a0a3c4cd028d0a668b480928237046c75d427785360a5c450422382ba1134223833883df01647fe41db8696123a034c06911b503360658bd8816302c4066912a810b05747c9862280b734e40f78bdf18a100b6255827709b62c1436c82b9005a0dec29e856f029a021402d41d597d22fb40658bd680b70dec29e8edd15720d4a016c2b9160a1b647fc8159095609dc26d84e10dd2076c226838f057e23ec31b881d0ae21b340ea900b0e1a153c111802d00b62b3426189170ffe36dc4618dc91135016e48f914505424294365402d80b60bd42b884f309ea0bc41088299021e00b215fcff90c2a15940a681870566306c6ba80d31aa9076e15c823d09c2236c03981da85732c147fc84db0dd2107c20b807d1db907b646d8187056601cc0f64299809237240c34285a0160d4a132c54b0a7e0572111c8d511ae0a2c46741f387563d1a0c2ce2104460cf2000c18500061ecc00081f2845f16bc13285a2836b1ad41178173041a06d44434265823643c212ccc251b16034c6ab425798f603446b940cd81a6033463a422f9ae6034c60c41ef819203145e741ed84ae400c60783631ab905ee06580d118a1058e11a8c71074a31d20aec39103de236a092c32311b5043e26186831059041620a8a4881e703b40f640e79cb623ea071c5b70c55028e83f88fa80e3209c80f844711f500ce049885d0065002e1a8800b001a1022019c03300c3138404940338126115422c802700c217bc049844f024211640398fcd22d20afc37486bd00e223ec7b3815b026e2c1401990150db2148c0928623043a03cc0718e1101ce028c0348d3b18060bec6198bf70a060a62079c0730ac2028c073c9c3119223a408288a481470f64034809505f501c6030809308aa113c7e691690dfe3d9c0ac8121014a01d403888f7114e23b447780a3116d01c60b1807102262a0a038c8011985018615e85b30b6a018415f85ad0b422de4038822f202a158c07385fb226a043c5828159089e1b74270811f01e5039e11782bd0b6a01842d685a100e240542b1810f02b22de415f80e7089e138474880f38c460a240c5821c81cf0af403085ad160a193c3ed406180e211541178075057a16b42d0807102ba16cc2da845516f208bc0bd902b014a1164227912300e603cc865831b09c201840f78265100e3172030ca7905120a1403080e7023d05ee15c821902b5057615e85a10b6a16cc83482b881e7162c03980a500ea03cc0b18c5b17d601a413240f381e6229c41988ab075e2292079c29b119220dc43d88cb01e6233a038c15d057a058415385ad0b422de486586150dc2193c80786f9045e16d430b831b1ffe16cc15f8071021e423412c8451059a152c0f7817a859b13bc2a6425984b2116a15fc093057e181c36c8f7e858b32fc66180cb190d0afe15f860b1be90afe15f844f08b23d3c22a86250b66448c160c8db00e607ba15fc609057b37d404942b9a196056a132c26510850a967b1914a853f111c19d42999d623dca04dc22d0606026a148c05d1ee909b64d7826d14da192452e427f83be2d9c588408381060b5a087cfff0c322ae4087427b8112066c3a4427194de299c4f241b5836a1cba056c0ad04cf)) (q (ReplayFast.packedGroup 6 0x114c40a41dd856235520edc05d1c15031e0ed80c7019233320edcc8b01a63222066c0cd17e1038e7d1905480ff038c03f41b989c205720dac2551282022442f40e585f2339a045c089011628bc4a0803301ca28c47e789a283671acc04941a582b209ba0cbc111221105a628181688327103c18f417b894e114c20e84150836449a0b1c08303b5002e00584f5069d047e05090d1023d058617d830f145904960928c7e80ff01fc6c641598eea2c2c3c4858281db14d4076414d85d231120a5c29d203a17043c384651a41051612182b28267046c60d8d7505aa0a8c6b583751af904a6099812905d20b8460a41339abe304c1888d6c8253303c1518d608237306c6b382e91ae9045668682e91a05040e8a282df1b720cca07bcfc11e9e3e946ed40e381c60ae416a8c2681c730c41748d868107020c24740b5816a22f206fc0f70d09026e11a81f302c5025611f8710810b01a4099407f98760b346cd4079833a0c246e4814a80cb15546d1405387da024a026c10b00ca0532009c01309c20582009c1610026026c03c80531e0e013403f405380a6021403c805100a6116404d88fb0026012404a407980a611340298079010b116415840798026014c03c845911f60124042401380a61164158801300f201246ba409b889a014a009c15900260c340ce82030135004e02980df1e66072c22c82b10092004c65540df8176064a04ac6b501ee32c40658d72810b1ad407b8d7280ff012415888fb0d6a03dc12b401380920ac4009807980fe01e4029407f81a6306a009c0d10026014a03cc1a508b20122026c45900a5004e1c7838706fa01e40bd8c7118e631dc3f1805119be1404009802b18c6316c02687ed0f2e1d6419380f1215901e61be8387071e032c7c08f07194e32a4656803d0a5217fc2808b5b0655014e1018073012a01e4034807f0326021402980b118263e1c60782e1057230546f28c1080a7014c18780e280a7037c15882ab053201e403480951196014c139868d1075038e039807f00d230ea029c0df0562021404a807300a6040a06fc093010a01cc03f819300f201a449680df183e1f945fb80e3024a044445d40e3822222da06fc07901330c3c4754085812601cc03f819300f201a404a820308aa0ac40588c1305f60c3c51684470132303c04288130572304204cc1c91c1101fe27083ef00f3058404a8073040601e40948145033a13840ad81ff013a02c203cc07304060fac0c980791f2601fc2278aae80ff01cc1f5819300f20174101809505623a24058407981c6056403983eb032612a404a820300f2162c2d785b3002e01fc15881b50162132477b83bd20de08bc27a84470cde037c0cb825f015901fe101807301c619841f58193036601e408a80730326080c2c580170cc20aac36f862300fe07d4636407987d6080c03c82b10dbe189203cc0e302b201cc1f58193012a080c0588079022a06d4264815b0132111c315912d149202dc0f7853b09e215d208ac073012a113c09088fb00d2442a071c203012a01cc1f580e3055602c404e815a81c70fac10180e322da14e408a857505621e9208ac20307d645b4071853900e6064c22781df11f606e408a90210235045622788fb00d201cc1f58193012a1fa40ee81151165077636f8bf2837301a404a82092042046c446811502660d1c39d411b83ea046a0d9c295045606ca04ac8cd0412083410881a5052e408443c888d1182138402481b7033a01a40398203032630ec13f830f18da02540fa916c836f09dc4598293114506ce042862303922d9a066c0cd17ed066e0338192832f080c12c819701a60b346cc4197985e0ae461b419384061c6a0bfc197053505de0dc85d7107105be311862501c63d3c891815c82b304a4359866082a720a40ae414585e20cb2096c26d0422266205ac271016a1a0c4f441298252083c108887a825304a446940f781ee230c348891e80a700cc101820d0412064c4418897121a20fc7a5890f00a6021c0458c6f07d623b2081c8cf04222422076c04b04d63bc2075c005067d035616c85fc816b1a24138409b9baa4062037c06f0432072a037c09300de1134039821900d20cd2037c8fb054a024c101811316661d4c399806f02420c7418d809b010e02d406a8ad1192601a40968453190e00c40db8102813708640a2809311f6044c037812107d6086c0d98c99189a033c5ec833100e6011c6ff837d070e0e3c6478c97192a013c64d406f828a3d9c47d8b330e9e1cd4152806f0436086407680eb227a026c0a940eb81da05147b388fb16661d4439f874f0e6a044c152806f01260fac10d82190176326462680cf025e2f64075833102b103b60a28f6711f62ccc3a78735054a01bc04983eb0436086448a813f0fce3cec53a80ed09163a2c176815281db051404983eb054a01bc7b3821b01da37dc11b815982de054e4198877171e22ba09fc915227a2aca076cb091eda41bc6fb406f863a086410d809300de23ec076813f112a1aec0ac883c827f1314128887480df03b4037823b028a024c7b38219088e05642e58075089a02ec03981530c86072c09f415381260514226807304323d9c0378159017608ec22380750b96099c137813f97ca32340968cae81db08ec152806f028a086c04983eb02ee3d9c10c80bb0eea03b447d84470b9601d4226807300d2) (ReplayFast.packedGroup 6 0x74414802b00220654270826480572dac54482cd16d100460498309095a00348468007033a04dc0de80791f66006401b81cd09c23e5c094400d8126004455c82a5000e018c006802b02d6114c02d402b8126004422a8ab88023001c02a805f054a062415580c28013024c00382a5095a002476e8d3121d60044226844f09c20a7c0f640119be2018c4b04009812600242238ab88013024c0048007054a12b409b908d1f66006410b81e1089e024c0ce82b3002208e40c58447020e389401b81cd00ee061c226802a803306740ff80fd03450046159819d05ae061c5b940098126001c09b8009001a101407c80e1003211340084019812613242a4854b088900460ca802100f1002e2708152800f024c270803b000e0a940ce80110016208415680411a6200f404982ad089a0062020c007054a002c1568821002200ec77d80b0807b063c08d400b802200f4005819d013a071c01b81fe8017024c0ce803d003a115455c844f054a1164008803b001601fc049881f06aa05bc1128efb1bb100f60498007089e048422c8455002200ec698803d0dbe05bc0b090d4807b024c22780198242030a008c0930076001c15282ab0022113c09080c30126001c008845908aa0a940db82ab0076067455c801d003204a200ec09308b211540208039013a265200cc093089e1164767881f00fd00460498019000e085c0088577054a114c0db82ab00763dc463e40198126001c10b80110aee113409082a5055600ec061401181260a9400381b7055600ec00884530265004604982a5000e06dc15582170076002c0ce81a903a2006400e8d1f038206fc1e78edd01362ae41ea8037145a004412781e9037900662e580ad1a4e305c6bd8d45003217ac298403b8126002c00381a9095a04dc03990af202e423422c844d071a114c1be8387071e00f402888fb1e16172c76e8059037e011c01d8a070d6900ee0e8803a80b3024c256807308a63c2c00584590b960a9422688fb211a014401e838f070e0df41c68007202e06740d481d120a6016418680470d6a00ea02cc093055a208476e81c50c4a01640898cec80b3172c096811319f1015e6808d07057e343201dc313039e14ac0c187630eb2074c0b48cd50482364a014c0571ee9002e003800b007600a404380928053024c01482a5055a20841cf8fcd11f60164039806b08a62ae43828edc80b31ad40908091024205cc05a8113042233b201dc2a50016046402c8093026e00ec229823d005a06e4049403b812600ec02dc4e103d901660498059001612b402d845320161bf2048c11319f5016e04982a500b21134005839f000e11ec156882100b6037c0098d5280b70a9402c800b000e0ddc1568821033a3fe40af81c303ce016a02cc093000e0a9400582ad104204647e6803b00b206040f94059812600ec15688211f9a14f40f9403b812608f4574818480571384094400b8412024c015810d09e6046480086e9095a04dc22784db001500ae0498119200208f47e88fcd08b21b641f882c0800f024c0ce8309000e04640159001021a08f401d8029220a080429c8543037100ee049802b000e043435090011ff202fc184819d095a084c5718edd038607dc02c81568057024c00380bf061204dc0ce875b054a00ac0488edd1f6601643f881c3007502460498309026e0674003802b017e3f342568091057608047cc8447031902460158007054a061c159819d0612024404987eb09c2064422981288123024c2568137031900ae0498007061206742568137005643ac07e818c8057024c0038fcd054a0acc1448791033a0c24256802b0fc60b1c100402b812612b409b84e11fa2057c0c68547065d001e0498007054a00ac0c382b31dba024425690eb026e02ac06b899d0d59035e04980071dba04dc15284ad21d6024401582b3030e02ac3a188fb20fa024c13e8ada8157024c0ce830904962dcc16b82330156035c79d8f99183632cc270915c81af0c2414480c30d621f8c10c40ab812626740618087889a01ca015c093089e024c14080071a623b74043819d06120a9447d802b024642dc10182170a9e077c07a80d7015608042e688ff0c06040c40141238356048c0fc40f581ea089e1ef88fe805700ac10dc0730413116404941df8e62040e6dc91452186235a015c0071a620674020802a81eb28c408189f08083024c22a845901e900ae04980071dba1384049815d08b200ac02e80f680570c240ce81371f6608cc01082d6800f024c0038041000a00ac01c81df03de1b7c270845906a205720f7c44f0125077e04980390056077c227891483bf00141448f0f0d4202de04984e10da611641184041861204dc02080b704110106049813703be010400341df8126001c1848455059e205436b828c81b7115404940b781261154003404188aa01e2003c093026e0674184824b04c20a940d481df000e001407e8097006e00ac01c81ef039a01042de80b70402036c13481b88083172c1598225030e01dc0568d451a4e359460b8d7b0a56010210cc5410401082603c8815059e0a0a0ffc19d1f8e37620fec453012507d6223809283bf024c15282b3026e0674184824b1df607bc0ef8283059e01e42238187056641f447d41f387e204a20f7c24716ce16c43fd41df812620543f582a5030e0acc0ef857709c2107409441df8126)))) (q (q (ReplayFast.packedGroup 6 0x8743cc8cf703522e5a066c023007a02dc2b580df008204840d9805300de02ec1c780cd0336072c64840238082008a06ac0c1018a03245ea40b780a61894020806f014a0af405b409984de1dd42c68b0a811f3fac0b1408b8f12296a036c033022d013625284a3146100ce026803302b5019e0bf82bc806703e4037803300ce01b41878a31011628bc6e889a30b1e1fba045ca310d7a023c3a7873501162a3a047c06f1ff6432c4e5406d80ce00cc07c810500de0c0455b874f0ea21d5439a877d105e0824036904d1f9228ba036ca3114ae2a1439582b713661ebc2c789da80cf0c040268179008221ac4058755105e3f24104886e8067013407c803300ce05e4437804110d60a2c0fe886880cf007407c8fc300660c0437380671282252c1878041128e050407989450f9624aa033c0f9009a0af42d6858b0dd201bc1eb8067216601b407c803307ae0abc0bf83cb013101b6037898f035e06644758af9011e1d040658f5080cf00740498fc3036a01bc05d859500ce072c173905501c61d3c1038735150a25e2026c0f900da02940fa80410602131c1528069061e27c45148a2f0542035424d81670f1205544d189cb12f20134518406d854a23ec03680a520fe27fa036c8fb098604dc07c85ef05ea029408991450e9e36e43aa87691b7e1e1c4178fdd145e046452b86e900b23fe44a5858b011a083416d8ad7040a06c41228049130a066403689b08233128417f90f31fae3a842cc8fda822b01540ad4105808223ea07cc22711d503ae29385591cee012a06dc0611b45029603080a50dbe08240f780db01f2041408a8da318760c440758d8c822b043407580fc821b0ba41708c3e81fb309c1518d8e81f3029410480610dbe03e2052c0fd021a029207ec0fd041238d2082c1ef0491030e68782e11a25029610481ef01fa030c08a824900c2029207ec2090186018410d807e80af015c08280fd19fd045e1878a3281f301cc08440c38436030c030811704120422061c0db1d9e06ec07c80c2822f07bc06d820901d504560f78209229904360f780228207040c685410585c20ae468440f983de245410480db225a03e207ec0fd00ad03e603080f91c6a3cb408440f99c6a03e408282b905c2367a07cce35003f363400f8da2814b03e408a831105463402049cf671f860292008c09303ea07f48a681fd00c20044070c07300fd024e0fe806100e600440fa815d11f601a47d2811301f100460fe80730126018400c810d002201a407087e0802307f403786250392188c2c58ef7002e1654882833d00221bb45b380ba821b024c00c806108360a6c0fe807301b615dc2898eed00de13cc29c853f0c423bdc2ca810d066e421c09c85c8821b162c00b8f6500220b4c7fa80ba81270184049841d0836036c0ad8d31161205140864109822e041e083810905aa30fa08bcda31b360b7461d4093883a106c0fe80db1c360514049410985a2041a049c1fd00e6036c0498108821b07f406d841b083a01cc08681331a3e3f64024410d80e6097c084c187026504166c68d8705a2363a05bc903119a23ec2c68900803f0afc6cd4015806a3d948968105078d00160308005002a30b461a82d11879005600a82a305aa367200acda105ba365a002c00500c205346d24005800a007c08681091b2202dc7008d4b177a38d474f8d111b5e012c3b18759022e011c21781f5024e0f1c7b18cd9190634f43b0801509f613b40b6835304762ae208bce351a2203ac20e812719b102de07b8d90800b364449780b7000a0d4c27681f5067104365d68b7d0a2642f2084c01f184630f407bc513229a384c00281f5067d007e0348c2301ee07d449480f703ea3d8c5ff850308762fec21c8daf085e07bc023842515362ef41e38bd31c02007c602804b0ec61d640b6823b01da310c764828481db1afc07640f79052301407580db0836310c13c8be31c6a3a7c7a78bfb1b5e310413586bf03b2276407b898481d70d441a784ed01d500be1c3802e820f367c1518c3081db18a407641039a0a0ae4687410180ce4354151825281fb0b4468140f997ee2fd41708bf881eb093447f40e9816625e2070c2fb11fd024e0bd809281bf05dc049407180e2024a016c02d0125035e6fb8092817f088c04940b7853e024a05ac175012502c60d08092815f087c04940ab82a2024a04ec1090125026e0808092812f2384049409191ca024a043c87d012501e61cf809280ef045c049406b9f2a024a031c3c10125017e76e809280b72b6c04940599f9a024a02ac6ff0125011e264809280831134049403d8996024a01dc4df012500de26e8092805712b4049401d8956024a00cc4db012500460a78fd4801b024c25485391dc213642f3400b812612a429c80ae8013024c76788df2259001e04984ad026e06741528007001a42340048edd1a6243ac7d9800b061208cc16b848701d22dcc0c3809308b20082005c093032a13b42708265067a114c1a04009854a002c1598009001a3a4447d818720f9002e04984ad001a42340048007033a004422c801d0dbe002a008c093000e0a9400881b703160c24004800d1d2212b4846819d08aa116400e8019059e02dc14340198126001c0048829061212b4006908d033a04dc03c81bd012e00dc00c81cd09c23e5c0ae4011812612b4006908d0012001c0ce845508b2) (q (ReplayFast.packedGroup 6 0xe0018da300163b3c86a400b80fe3a7c6d5914d03ea38046a48e131b1a006c000812b21aa012c08d8ab90ec63bac11d875904ba34ea001c0a500060016004857680070ba407e80031e620402001c2e901fa029400080031e4a0402001cbb50212008402381f5087210bc1e38f631b5a0f146428d411c0200146a68507035a029a000c00100c2343a000c0011a0a000c005800d1a160b548af8bfc801b002c001800101ee3412005c0030002341468982a305a22ff47af8d0a800700040018d048003002c000832107ae0ba4081837f17f9002e0078bfd00020dec68580a50046345c0218017073a000419083d70012002c006809d004a33a446887950f3e0c8c064853701a6327467581e319dd00960118d170e16440c0004023802e0e74000852f166e034c06787a119de317c3cb915911a233a2007c38f0003005c1eb80c31a260c840008c5f079e035c06780d1018a0e645fe8cef193a41ac1be8051017233a468581e3009e33aa000c3d7018601046898501000217e42ff85f51a2a33bc68b81c3001e331401281e519d62d8c6858291005232740648bfc801f05240fe8031001e027a000c3d70186344c1908017073a01040008bfd02ba006c0648c9d0522345c29282c88003005c1ce8d1307ae030c1be80011a15005e00480f880070e1c5fe83731a16010c1c08d0f070a344c00b839d019e317c0118d150bf2000a00bc38717fa005c00c803706e6342c02183851a260e0468781fd00822c6458d80b519d2140c0648b51193a345c040848f17fa033c0698c5f199e00d40f5834121c245c200bc3811a1e005c06780c918be3a3464e4017807200641c08d0f03fa2c6458d80cf18be052458a40138f7e075a004c009120a0044009806f012a1af403080170552018c22f80dd1d3e0724070401593aa1e244ed40138022009c0048015140606cc4b8801300d2025435e845f1cb601244dd82f70056215c30c81a501ca42540cb402b802a025435e80091406004c22f8e5b009227ec01380690d1a0bac7b38a00802b009c01581b300260254150815b0c3202ec00a8e9f0122016c04b81f505de3d0c034815917cd0056015801300e600ac0d9806102b6004c01e86eb005a025c084813700c23b8403f8ecf002a017a016c02b036601840ad8027012a0a84009867b005a153c03f86c91d9e205c698872d0cc20c5a016c06100260422015c15b012a002415080270c32296c03e806b03ea23ea013c09502b600b401581f511f600bc013808e805f01840ad81b3017600b401581fd03ea024447d8095004e01a4017858d0ee900be5f38cb7196a0b447528cb8805b01840048a0313e2004c0d9830f01760262015c15b012a1af4150802b002606cc22f80bb00ee396c177806902b201740178be680570254150815b00122934179808b004f002404a8059004e004c0208a03129e142447d4027960a01640308137012a1af4013807b00ee0244016812111f6117c089841b00ad009e0348009012a280c519806d129e0a8404682db041a0efc85d4009812a028c0048061008201a4013801d00b23d9c0498033036a01cc5e840278012056c037804100d201840fa8027012a1af424d80ad0b1e172c03a8067005502b64ea87df13b501d64d687df136500ae6d48c491ab6067c0658cbc804f002404a86bd098e00ac0fa8869004e21c43208a7710aa056c037858f00ea172c66e8850804f002403081f510d2010400e80591ece024c013803310be06d4092402b8012025483f886a80130a9404a8009003f07d40514009919a0bd404a82a100c2007c83f88fb008201a405680b300ba01cc0158041004204dc0048107086a076c1dd80d517cd0176030802b008202cc010813700e601fc613811b021a10ec21a8e1303b61c6c5f3860f00ba0562059c0610fc102b6030809520fe23ec020806900661f8200fc8cd05ea0254150813700c21864582823d005a00cc31b810f11f60104034801f02fa30ea04ccb0b196d02560528900811f01f4041d07f140501f683f858d14b501ae4cf8a4c80bb02947008e9f00ba376c15840678c8a190c525405393fe126c4dd4023879207f477b4013814a005c02982b30366004c05d80230c16014c0528017030e07f403380590cc2072c6504067830e172c0568d808027005c0d9801301060872009c03d1072014c0528017030e004c6aa4053802e008c052807d00ce020c029906f1fde03ec02f4067836600f42d785b701be0874330804903b9014e029807d005604dc0208017004607f40d980a5010608740358067005a07ea035c03d0dd640f4759902700d61adc1858839045a1ec40474083808223ec0d980bb002e008c01e80a500b216c406f812100920ac40898099192501ae02d806b056244da03ec15b002f01bc03e861f0552176c2eb80230b16005c0318307036600f437580a5008200dc04a86b7059618c404181630b6e069a03ec1b30176018c33d80230b1601bc00b82a5007a07f43758053016e010401b88fb0166391c1fc848f00fa1232059c58301de03c40598846816f06cc05d81fd054a01d4029806f018e075402088fb022613941624023807a02dc2b580df014a008c147804900de41c2011c03d016e15ac06f8041024206cc05280530bde008c06682b119ea33cc1c2838f19e22fcc069850500360e9467683250c1e) (ReplayFast.packedGroup 5 0x2e2c5254019812a1d1c3a58733104a00641758f15006e1f244a24019805a008c4a6401191b2015400c8003021600443a087451b721cfc84f806d149900460008011213e1d4c3a887330e7e01b401b8945004701a417d8089041e036200cc8d900aa010400c8095149a41fc5224019812a003447d4011875a2932002c0a5000a036a000cf1d027a000408a80190096004403388948023004400b80611b4d0066000802b1199000604a8011009a00640008023060a067410a80251056126c70389db0e8225d459589b2804b009c52d83191465008e011802d00ca296a011c025004600c41318026804b0c640328a328003004400c813d008e000200cc00b13e20c645004001814a02ec008813d02b60c1c03182a900a2017c012802900760444000811d0072006201dc9cb00660c644ed40199c7210fc80b80bf159200ec00c40259cb623ec0898001023e016c13e830b1cb6017437582d709ca0092023c05d0552018c18386eb2012085402c898f008d01966db806e802302540328a8b005a1f7c008803680cb025403a8065008223ec00688f880cb0254052806480eb029404a81fd00cb018400282fb00c901ce085808480df02544c3907f0fbe26040fa897e80d701ac0fa803680db01a4077812e804b04ec6e98ac880130024012400f8012003a035c009149d019e00480f480bf0024779405d801202c2022c009008900a6004802880b300240b840578012208a028c00920cd006600c9012809f0024110404b801202f200dc1210035011e13a80a117b9010e09b8dc9000d00fe7dd9144807b01040014039801240d201bc009148d00d60048948806700244eb40318012260a017c00910d900b60048a5280572a2c04d4029814a02ba013c00914a9009617991451b721e1c56b832912b1008e0048a2c8037006c47d401d8e3a018400e80d50182033c5f3401d81aa315a00dc1130001004e15083170f1a1e2c3d4873f0e4e01a417d8555026a064c365400f960a3fe428b81370006007437481f5087610cc210857f0b8a0edc1de807f1e72017a006c4c5022603bc24f8131056a004c0f886c10285002e00489fc800701cc03080010006153c084800b001e30ec1708c270a9e0424052800d08be109421c8c4b1c020d4c6038ec901da3122007c00106220a8c6c68e9f1b56003c01f8da8801f0a8c00680a508be109470080ed1a9100360fa834e8017000c2a78109000213b40058311054636343b081008017153c08485470a96150c0108c3b154a311c6038c4b05c217d4613800b189213fc35f80ea801713b427a80a5083619bc22f8339003a0af41dc8434800702940018005187d))) (q (q (ReplayFast.packedGroup 4 0xac42440058012001404a88fb0036003e04a82a1042200fa004c0950012001447d84c50031002604a800511f601e4004907f004d002604a800511f641fc00480790002001447d84c50dd221cc501804304221ffc4ee4009812a001447d893b20fe0a8403c8008800b02540ad800500f2004c01a893b129e0a8410883290f0e01c40078944802701e43748043000e19ac0098905014a025424d805313aa08440074013812a009c24d8032800b025400284c700260066005805700620a842ce4013812a36dc4b882a104220ca43c3807112fe003e0208012800b02ec00780051276013c0548924801f002c01380311cb602ac0194005812a2a2c00b80410aaa0012001c0030032025401180410002003c42b802f041a07d40098868801f008c02081a9001d008e04a88fb003e006e04180870035007e2848094803302540018a0105b6350c008c8fb008202540168211002607d452540038002003400c8011012a000415282bd10e600bc001858b041e155417d810b0c0a426c84f4019812a00040068019054a21cc434828b02090076000801080330254000800d054a007c4394011854a21c2006c2a500aa21c2000c00d000204f40fe81f5000604fc7ab801c801b02540008011004600945698019001a0412012c0950fbe2532011c037128a) (ReplayFast.packedGroup 3 0xc37582a5000a06740218007061a012463688cd05e6003c18a88fb028e059404a82f30f1207d45144005814a0a940018009000a01240068b0b12e226ec105811101ca1d3c3a987511b7e1ca439f877d0022370c6984011812a005c4f885931726128430286f3056e4202006c0a500920024001800f116a0c5447d87871b72003407480e51395003604a80a5009200243788d31001a07d40ac400d812a0b7c37880e50296005407f8992800b02541528009000600146dc8787127a0a94466400985e60bf44b84005956e039a001c005000600b4500800f0021001600e800380060004002800d054a21cc01788451b6e)) (q (ReplayFast.packedGroup 2 0xe04a8003000a00d40058767003e0a84003400580122332001c001107a0a9404a80050006002c179858d112201aa002c0050012003405d804b054a2c2c0228cba801b0a940528095000a00240418a0311f6014c02180410041002604a80030542003c45a800791f61e2c39f804100e600f2002c0a5026e) (ReplayFast.packedGroup 0 0xc00082a51079))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23799 : (runProg 6 (evenMask 217) (s23799,get4 s23799 0) p23799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h20 h39 h64 h72 h76 h79 h80 h84 h94 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s23799 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1200,(R (R Z5730 u39 39) u103 103),Z1200,Z1200⟩,⟨(R u109 Z2115 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2864 u64 64)⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1406,Z5978,Z1406,Z1406⟩,⟨(R u109 Z2320 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3003⟩,⟨⟨(R Z506 u76 76),(R (R (R (R Z5394 u20 20) u39 39) u84 84) u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z6232 u64 64) u128 128),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2525 49),Z7354,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3209 u94 94)⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z5560 u39 39) u103 103),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u108 Z1855 108),Z6556,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2714 113),(R (R Z7731 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1251 u72 72),Z5783,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2182,Z6842,Z2182,Z2182⟩,(R Z2890 u128 128)⟩,⟨⟨(R Z295 u72 72),(R (R Z5340 u20 20) u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u12 Z1432 12),Z6020,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2337 45),Z7107,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3034⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z5417 u20 20) u84 84),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1712,Z6366,Z1712,Z1712⟩,⟨(R u113 Z2558 113),Z7513,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3327⟩,⟨⟨(R u93 Z1077 93),Z5614,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1928,Z6614,Z1928,Z1928⟩,⟨Z2762,Z7803,Z2762,Z2762⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5086 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1327,Z5813,Z1327,Z1327⟩,⟨Z2233,Z6874,Z2233,Z2233⟩,Z2958⟩,⟨⟨(R u8 Z354 8),(R (R Z5359 u20 20) u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6084,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z7178,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3056⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z5473 u39 39) u103 103),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R Z1763 u97 97),Z6440,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2612 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3451⟩,⟨⟨Z1134,Z5662,Z1134,Z1134⟩,⟨Z1963,Z6692,Z1963,Z1963⟩,Z2781,Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5158,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1360,Z5849,Z1360,Z1360⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6947,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,Z2986⟩,⟨⟨(R u65 Z434 65),(R (R Z5377 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1505 29),Z6138,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z7308,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z5509,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨Z1824,Z6488,Z1824,Z1824⟩,⟨(R Z2654 u20 20),Z7691,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3498⟩,⟨⟨Z1179,Z5692,Z1179,Z1179⟩,⟨(R u8 Z2048 8),Z6740,(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z2828,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3842,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u8 Z1209 8),Z5740,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2133 u97 97),Z6818,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2869⟩,⟨⟨(R u8 Z261 8),(R (R Z5325 u20 20) u84 84),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1410,Z5988,Z1410,Z1410⟩,⟨(R u109 Z2324 109),Z7041,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3009⟩,⟨⟨(R Z511 u76 76),(R (R Z5399 u20 20) u84 84),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1590 93),Z6254,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),Z7364,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3235 u64 64)⟩,⟨⟨Z979,(R (R Z5565 u39 39) u103 103),Z979,Z979⟩,⟨Z1860,(R (R Z6568 u64 64) u128 128),Z1860,Z1860⟩,⟨Z2731,Z7742,Z2731,Z2731⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1255 29),(R (R Z5789 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,Z6848,Z2209,Z2209⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z299 u72 72),(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1452,Z6030,Z1452,Z1452⟩,⟨(R u109 Z2357 109),Z7119,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3042⟩,⟨⟨(R u12 Z568 12),Z5434,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R Z1733 u33 33),Z6408,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2578 49),(R (R Z7521 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3335⟩,⟨⟨Z1095,Z5621,Z1095,Z1095⟩,⟨Z1938,(R (R Z6626 u64 64) u128 128),Z1938,Z1938⟩,⟨Z2769,(R (R Z7816 u64 64) u128 128),Z2769,Z2769⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5107 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1337,(R (R Z5820 u39 39) u103 103),Z1337,Z1337⟩,⟨(R u108 Z2270 108),(R (R Z6882 u64 64) u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z2965⟩,⟨⟨(R u8 Z360 8),(R (R Z5363 u20 20) u84 84),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1492 93),(R (R Z6098 u64 64) u128 128),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),Z7206,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R u80 Z708 80),(R (R Z5484 u39 39) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6454,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2616 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3456⟩,⟨⟨(R Z1143 u94 94),Z5671,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1969,(R (R Z6712 u64 64) u128 128),Z1969,Z1969⟩,Z2785,Z3735⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R Z5165 u39 39) u103 103),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1370,Z5859,Z1370,Z1370⟩,⟨(R u45 Z2299 45),(R (R Z6958 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2990⟩,⟨⟨Z455,(R (R Z5381 u20 20) u84 84),Z455,Z455⟩,⟨(R u29 Z1509 29),Z6154,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2499 49),(R (R Z7319 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z5525,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1831,Z6496,Z1831,Z1831⟩,⟨Z2665,Z7697,Z2665,Z2665⟩,Z3528⟩,⟨⟨Z1183,Z5704,Z1183,Z1183⟩,⟨Z2068,Z6752,Z2068,Z2068⟩,(R Z2837 u103 103),Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3857,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u8 Z1221 8),(R (R Z5753 u39 39) u103 103),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2158 u44 44),Z6830,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z2876⟩,⟨⟨Z281,(R (R Z5330 u20 20) u84 84),Z281,Z281⟩,⟨Z1414,Z5996,Z1414,Z1414⟩,⟨Z2329,Z7056,Z2329,Z2329⟩,Z3018⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5405 u20 20) u84 84),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z1627 u16 16),Z6276,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2550 113),Z7383,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z5589,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1867,Z6580,Z1867,Z1867⟩,⟨Z2743,(R (R Z7762 u64 64) u128 128),Z2743,Z2743⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5074 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1287 93),(R (R Z5794 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2218 108),(R (R Z6855 u64 64) u128 128),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u15 (R u8 Z305 8) 15),(R (R Z5351 u20 20) u84 84),(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨(R (R Z1464 u76 76) u84 84),Z6054,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2361 109),Z7126,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3046⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z5442,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R Z1737 u33 33),Z6416,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2588 49),Z7527,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3392⟩,⟨⟨Z1119,(R (R Z5629 u39 39) u103 103),Z1119,Z1119⟩,⟨Z1947,Z6664,Z1947,Z1947⟩,Z2773,Z3689⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5119 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1348,(R (R Z5832 u39 39) u103 103),Z1348,Z1348⟩,⟨(R u108 Z2276 108),Z6890,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z2975⟩,⟨⟨(R u8 Z369 8),(R (R Z5368 u20 20) u84 84),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u93 Z1496 93),Z6108,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z7240,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3082⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z5493,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6462,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2640,Z7635,Z2640,Z2640⟩,Z3463⟩,⟨⟨Z1148,Z5677,Z1148,Z1148⟩,⟨Z1974,Z6723,Z1974,Z1974⟩,Z2792,Z3758⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5170 u39 39) u103 103),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1390,Z5871,Z1390,Z1390⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6982,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z2994⟩,⟨⟨(R u12 Z475 12),(R (R Z5386 u20 20) u84 84),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1555 29),Z6172,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),Z7343,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3158⟩,⟨⟨Z927,(R (R Z5534 u39 39) u103 103),Z927,Z927⟩,⟨Z1845,Z6524,Z1845,Z1845⟩,⟨(R Z2676 u84 84),Z7708,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3542⟩,⟨⟨Z1190,(R (R Z5717 u39 39) u103 103),Z1190,Z1190⟩,⟨(R (R Z2079 u72 72) u103 103),Z6767,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2841,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1236,(R (R Z5764 u39 39) u103 103),Z1236,Z1236⟩,⟨(R u108 Z2174 108),Z6837,(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z2885⟩,⟨⟨Z291,(R (R Z5336 u20 20) u84 84),Z291,Z291⟩,⟨(R u12 Z1423 12),Z6008,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2333 45),Z7060,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3029⟩,⟨⟨Z554,(R (R Z5413 u20 20) u84 84),Z554,Z554⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z6290 u64 64) u128 128),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z7492,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3318⟩,⟨⟨Z1042,Z5601,Z1042,Z1042⟩,⟨(R u109 Z1906 109),(R (R Z6600 u64 64) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2751,Z7773,Z2751,Z2751⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5078 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1304 u81 81),Z5800,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u108 Z2223 108),Z6861,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z2947⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1470 29),Z6064,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2365 109),(R (R Z7162 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3050⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5453,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1759 u97 97),Z6428,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2602 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3412⟩,⟨⟨Z1127,Z5651,Z1127,Z1127⟩,⟨Z1956,Z6676,Z1956,Z1956⟩,Z2777,Z3703⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5148,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1355 u94 94),(R (R Z5836 u39 39) u103 103),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2285 108),Z6901,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z2982⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z5373 u20 20) u84 84),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u29 Z1501 29),Z6124,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z7278,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,(R u108 Z3092 108)⟩,⟨⟨(R u80 Z819 80),Z5505,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1818,Z6476,Z1818,Z1818⟩,⟨(R Z2650 u20 20),(R (R Z7666 u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3489⟩,⟨⟨Z1167,(R (R Z5684 u39 39) u103 103),Z1167,Z1167⟩,⟨(R u8 Z2043 8),Z6732,(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z2817,Z3762⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5315 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1395,Z5958,Z1395,Z1395⟩,⟨(R u109 Z2316 109),Z6987,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z2998⟩,⟨⟨Z492,(R (R (R (R Z5390 u20 20) u39 39) u84 84) u103 103),Z492,Z492⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6202,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7350,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3201⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5551 u39 39) u103 103),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1850,Z6538,Z1850,Z1850⟩,⟨(R Z2680 u84 84),Z7719,(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3564⟩,⟨⟨Z1196,Z5723,Z1196,Z1196⟩,⟨Z2083,Z6773,Z2083,Z2083⟩,Z2852,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3826,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1201,(R (R Z5731 u39 39) u103 103),Z1201,Z1201⟩,⟨(R u109 Z2121 109),Z6810,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2865 u64 64)⟩,⟨⟨(R u65 Z239 65),(R (R Z5320 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1407,Z5980,Z1407,Z1407⟩,⟨(R u109 Z2321 109),Z7022,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3005⟩,⟨⟨(R Z507 u76 76),(R (R (R (R Z5395 u20 20) u39 39) u84 84) u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1580 93),Z6244,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),Z7356,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3211⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z5562 u39 39) u103 103),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1856,Z6560,Z1856,Z1856⟩,⟨(R u113 Z2719 113),Z7733,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5784,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2187,Z6843,Z2187,Z2187⟩,(R Z2891 u128 128)⟩,⟨⟨(R Z296 u72 72),(R (R Z5341 u20 20) u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1440,Z6024,Z1440,Z1440⟩,⟨(R u45 Z2338 45),Z7110,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3035⟩,⟨⟨(R Z562 u76 76),Z5419,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1723,(R (R Z6400 u64 64) u128 128),Z1723,Z1723⟩,⟨Z2575,Z7516,Z2575,Z2575⟩,Z3328⟩,⟨⟨(R u93 Z1082 93),(R (R Z5617 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1935,Z6616,Z1935,Z1935⟩,⟨Z2763,(R (R Z7807 u64 64) u128 128),Z2763,Z2763⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5092,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1333,Z5814,Z1333,Z1333⟩,⟨Z2235,Z6875,Z2235,Z2235⟩,Z2959⟩,⟨⟨(R u8 Z356 8),(R (R Z5360 u20 20) u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 Z1489 93),Z6088,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),Z7180,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3061⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5478,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1765,Z6444,Z1765,Z1765⟩,⟨(R u113 Z2613 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3452⟩,⟨⟨Z1137,(R (R Z5664 u39 39) u103 103),Z1137,Z1137⟩,⟨Z1966,Z6696,Z1966,Z1966⟩,Z2782,Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5159,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1362,Z5850,Z1362,Z1362⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6948,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z2987⟩,⟨⟨(R u65 Z440 65),(R (R Z5378 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1506 29),Z6140,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),Z7310,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3105⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5512,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1825,(R (R Z6490 u64 64) u128 128),Z1825,Z1825⟩,⟨Z2659,Z7692,Z2659,Z2659⟩,Z3500⟩,⟨⟨Z1180,Z5694,Z1180,Z1180⟩,⟨(R u8 Z2049 8),Z6743,(R u8 Z2049 8),(R u8 Z2049 8)⟩,Z2831,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3843,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u8 Z1211 8),Z5742,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2136,Z6821,Z2136,Z2136⟩,Z2870⟩,⟨⟨(R u8 Z262 8),(R (R Z5326 u20 20) u84 84),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1411,Z5990,Z1411,Z1411⟩,⟨(R u109 Z2325 109),Z7045,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3011⟩,⟨⟨Z512,(R (R Z5400 u20 20) u84 84),Z512,Z512⟩,⟨(R u93 Z1592 93),Z6262,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),(R (R Z7369 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3255⟩,⟨⟨Z980,Z5585,Z980,Z980⟩,⟨(R u108 Z1861 108),Z6570,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2734,Z7745,Z2734,Z2734⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1278 u17 17),(R (R Z5790 u39 39) u103 103),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R Z2211 u44 44),Z6850,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u113 Z2921 113)⟩,⟨⟨Z300,(R (R Z5345 u20 20) u84 84),Z300,Z300⟩,⟨(R (R Z1460 u76 76) u84 84),Z6034,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2358 109),Z7120,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3043⟩,⟨⟨(R u12 Z573 12),(R (R Z5435 u39 39) u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R Z1734 u33 33),Z6410,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2579 49),Z7522,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3337⟩,⟨⟨Z1108,Z5623,Z1108,Z1108⟩,⟨Z1940,(R (R Z6628 u64 64) u128 128),Z1940,Z1940⟩,⟨Z2770,(R (R Z7817 u64 64) u128 128),Z2770,Z2770⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5114,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1341,(R (R Z5821 u39 39) u103 103),Z1341,Z1341⟩,⟨(R u108 Z2271 108),(R (R Z6883 u64 64) u128 128),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z2967⟩,⟨⟨(R u8 Z363 8),(R (R Z5364 u20 20) u84 84),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u93 Z1493 93),(R (R Z6100 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),Z7209,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R u80 Z712 80),(R (R Z5485 u39 39) u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1800,Z6456,Z1800,Z1800⟩,⟨(R u113 Z2617 113),Z7618,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3458⟩,⟨⟨(R Z1145 u94 94),(R (R Z5672 u39 39) u103 103),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1971,Z6713,Z1971,Z1971⟩,Z2786,Z3737⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z5166 u39 39) u103 103),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1380,Z5861,Z1380,Z1380⟩,⟨(R u45 Z2300 45),Z6971,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2991⟩,⟨⟨Z459,(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103),Z459,Z459⟩,⟨(R u29 Z1510 29),Z6156,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7331 u64 64) u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5529,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1834,Z6500,Z1834,Z1834⟩,⟨Z2666,(R (R Z7704 u64 64) u128 128),Z2666,Z2666⟩,Z3531⟩,⟨⟨Z1184,Z5705,Z1184,Z1184⟩,⟨Z2070,Z6753,Z2070,Z2070⟩,(R Z2838 u103 103),Z3793⟩⟩⟩,⟨⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨(R Z1223 u20 20),Z5757,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z2159 u44 44),Z6831,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2878⟩,⟨⟨Z282,(R (R Z5331 u20 20) u84 84),Z282,Z282⟩,⟨(R u12 Z1416 12),Z5998,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2330 45),Z7057,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3023⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5407 u20 20) u84 84),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6280,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7387 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R Z5590 u39 39) u103 103),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u45 Z1879 45),Z6586,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2748,(R (R Z7767 u64 64) u128 128),Z2748,Z2748⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5075 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1292 93),(R (R Z5795 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2219 108),Z6857,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u15 (R u8 Z308 8) 15),(R (R Z5352 u20 20) u84 84),(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R (R Z1465 u76 76) u84 84),Z6056,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2362 109),(R (R Z7127 u64 64) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3047⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z5446 u39 39) u103 103),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1749,Z6418,Z1749,Z1749⟩,⟨(R u49 Z2589 49),Z7533,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3395⟩,⟨⟨Z1121,(R (R Z5630 u39 39) u103 103),Z1121,Z1121⟩,⟨Z1948,Z6668,Z1948,Z1948⟩,Z2774,Z3690⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5129,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1349,(R (R Z5833 u39 39) u103 103),Z1349,Z1349⟩,⟨(R u108 Z2279 108),Z6893,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z2976⟩,⟨⟨(R u8 Z372 8),(R (R Z5369 u20 20) u84 84),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u93 Z1497 93),Z6114,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7247 u64 64) u128 128),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,(R u108 Z3086 108)⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z5496,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6464,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2642,Z7641,Z2642,Z2642⟩,Z3464⟩,⟨⟨Z1154,Z5678,Z1154,Z1154⟩,⟨Z1975,Z6726,Z1975,Z1975⟩,Z2796,Z3759⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z5171 u39 39) u103 103),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1391,Z5872,Z1391,Z1391⟩,⟨(R u109 Z2313 109),Z6983,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2995⟩,⟨⟨Z478,(R (R Z5387 u20 20) u84 84),Z478,Z478⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6184,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2511 113),Z7345,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3179 u64 64)⟩,⟨⟨Z929,Z5541,Z929,Z929⟩,⟨(R u108 Z1846 108),(R (R Z6532 u64 64) u128 128),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2677 u84 84),Z7710,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3545⟩,⟨⟨Z1193,Z5718,Z1193,Z1193⟩,⟨(R (R Z2080 u72 72) u103 103),Z6768,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2843,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1242,(R (R Z5766 u39 39) u103 103),Z1242,Z1242⟩,⟨(R u108 Z2176 108),(R (R Z6838 u64 64) u128 128),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R Z2887 u128 128)⟩,⟨⟨Z292,(R (R Z5337 u20 20) u84 84),Z292,Z292⟩,⟨(R u12 Z1425 12),Z6012,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2334 45),Z7062,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3030⟩,⟨⟨Z558,(R (R Z5414 u20 20) u84 84),Z558,Z558⟩,⟨(R u80 Z1640 80),(R (R Z6292 u64 64) u128 128),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2555 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3319⟩,⟨⟨(R u29 Z1044 29),Z5605,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6606,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2754,(R (R Z7775 u64 64) u128 128),Z2754,Z2754⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5079 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1307,Z5805,Z1307,Z1307⟩,⟨(R u108 Z2224 108),(R (R Z6862 u64 64) u128 128),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z2952⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z5356 u20 20) u84 84),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1473 29),Z6070,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,(R (R Z7169 u64 64) u128 128),Z2382,Z2382⟩,Z3051⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5456 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1760 u97 97),Z6432,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2603 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3432⟩,⟨⟨Z1128,(R (R Z5655 u39 39) u103 103),Z1128,Z1128⟩,⟨Z1957,Z6680,Z1957,Z1957⟩,Z2778,Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5149 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1356 u94 94),(R (R Z5837 u39 39) u103 103),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6906,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,Z2983⟩,⟨⟨Z406,(R (R (R (R Z5374 u20 20) u39 39) u84 84) u103 103),Z406,Z406⟩,⟨(R u29 Z1502 29),Z6130,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z7282 u64 64) u128 128),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3093⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z5506,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨Z1819,Z6478,Z1819,Z1819⟩,⟨(R Z2651 u20 20),(R (R Z7686 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3491⟩,⟨⟨Z1169,(R (R Z5685 u39 39) u103 103),Z1169,Z1169⟩,⟨Z2044,Z6734,Z2044,Z2044⟩,Z2818,Z3763⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5316 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1400,Z5960,Z1400,Z1400⟩,⟨(R u109 Z2317 109),Z6990,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z2999⟩,⟨⟨Z502,(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103),Z502,Z502⟩,⟨(R u29 Z1566 29),Z6212,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,Z7351,Z2522,Z2522⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5552,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u108 Z1852 108),Z6548,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2682 49),Z7720,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3572⟩,⟨⟨Z1197,(R (R Z5725 u39 39) u103 103),Z1197,Z1197⟩,⟨(R u45 Z2084 45),Z6774,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2853,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1203,Z5735,Z1203,Z1203⟩,⟨(R u109 Z2122 109),Z6813,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2866 u64 64)⟩,⟨⟨Z244,(R (R Z5323 u20 20) u84 84),Z244,Z244⟩,⟨Z1408,Z5982,Z1408,Z1408⟩,⟨(R u109 Z2322 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3006⟩,⟨⟨(R Z508 u76 76),(R (R (R (R Z5396 u20 20) u39 39) u84 84) u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1581 93),Z6246,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),(R (R Z7361 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3228⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5563 u39 39) u103 103),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u108 Z1858 108),Z6562,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2720 113),Z7735,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5786,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2189,Z6845,Z2189,Z2189⟩,(R Z2892 u128 128)⟩,⟨⟨(R Z297 u72 72),(R (R Z5342 u20 20) u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1443,(R (R Z6026 u64 64) u128 128),Z1443,Z1443⟩,⟨(R u45 Z2339 45),(R (R Z7117 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3037⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z5423 u39 39) u103 103),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1729,Z6402,Z1729,Z1729⟩,⟨(R u49 Z2576 49),Z7517,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3331⟩,⟨⟨(R u93 Z1083 93),Z5618,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1936,Z6620,Z1936,Z1936⟩,⟨Z2764,(R (R Z7811 u64 64) u128 128),Z2764,Z2764⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5094 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1335,(R (R Z5817 u39 39) u103 103),Z1335,Z1335⟩,⟨Z2241,(R (R Z6877 u64 64) u128 128),Z2241,Z2241⟩,Z2962⟩,⟨⟨(R u8 Z357 8),(R (R Z5361 u20 20) u84 84),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1490 93),Z6092,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z7187 u64 64) u128 128),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3067⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z5481 u39 39) u103 103),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z6448 u64 64) u128 128),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2614 113),Z7585,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3454⟩,⟨⟨Z1140,Z5669,Z1140,Z1140⟩,⟨Z1967,(R (R Z6700 u64 64) u128 128),Z1967,Z1967⟩,Z2783,Z3722⟩⟩,⟨⟨⟨Z139,Z5162,Z139,Z139⟩,⟨Z1368,Z5852,Z1368,Z1368⟩,⟨(R u45 Z2297 45),Z6950,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2988⟩,⟨⟨(R u65 Z441 65),(R (R Z5379 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1507 29),Z6146,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2491 49),Z7311,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z900,(R (R Z5513 u39 39) u103 103),Z900,Z900⟩,⟨Z1828,(R (R Z6492 u64 64) u128 128),Z1828,Z1828⟩,⟨Z2660,Z7694,Z2660,Z2660⟩,Z3505⟩,⟨⟨Z1181,Z5702,Z1181,Z1181⟩,⟨(R u8 Z2050 8),Z6745,(R u8 Z2050 8),(R u8 Z2050 8)⟩,(R Z2834 u103 103),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3850,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u8 Z1215 8),Z5750,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2144,(R (R Z6828 u64 64) u128 128),Z2144,Z2144⟩,Z2872⟩,⟨⟨(R u8 Z263 8),(R (R Z5328 u20 20) u84 84),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1412,Z5992,Z1412,Z1412⟩,⟨(R u109 Z2326 109),Z7050,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3012⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z5401 u20 20) u84 84),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1594 93),Z6264,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),Z7371,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3258 u128 128)⟩,⟨⟨Z981,Z5586,Z981,Z981⟩,⟨(R u108 Z1862 108),Z6572,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2736,(R (R Z7747 u64 64) u128 128),Z2736,Z2736⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1281 93),(R (R Z5792 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2212 u44 44),Z6851,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u15 (R u8 Z302 8) 15),(R (R Z5349 u20 20) u84 84),(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨(R Z1462 u76 76),Z6040,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2359 109),Z7122,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3044⟩,⟨⟨(R u12 Z579 12),Z5439,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1735 u33 33),Z6412,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2586 49),Z7525,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3339⟩,⟨⟨Z1114,(R (R Z5625 u39 39) u103 103),Z1114,Z1114⟩,⟨Z1943,Z6656,Z1943,Z1943⟩,⟨Z2771,(R (R Z7842 u64 64) u128 128),Z2771,Z2771⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5117,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1343,(R (R Z5822 u39 39) u103 103),Z1343,Z1343⟩,⟨(R u108 Z2273 108),Z6885,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z2970⟩,⟨⟨(R u8 Z365 8),(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u93 Z1494 93),Z6102,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2420 109),Z7230,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3080⟩,⟨⟨(R Z722 u94 94),(R (R Z5486 u39 39) u103 103),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1801,Z6458,Z1801,Z1801⟩,⟨Z2626,(R (R Z7622 u64 64) u128 128),Z2626,Z2626⟩,Z3460⟩,⟨⟨(R Z1146 u94 94),Z5673,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1972,Z6719,Z1972,Z1972⟩,Z2787,Z3739⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z5168 u39 39) u103 103),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1383,Z5869,Z1383,Z1383⟩,⟨(R u45 Z2302 45),Z6974,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z2992⟩,⟨⟨(R u12 Z471 12),(R (R Z5383 u20 20) u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1553,(R (R Z6166 u64 64) u128 128),Z1553,Z1553⟩,⟨(R u113 Z2506 113),Z7332,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5530,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1837,Z6516,Z1837,Z1837⟩,⟨Z2671,Z7706,Z2671,Z2671⟩,Z3536⟩,⟨⟨Z1186,Z5706,Z1186,Z1186⟩,⟨Z2073,Z6756,Z2073,Z2073⟩,(R Z2839 u103 103),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1229,(R (R Z5762 u39 39) u103 103),Z1229,Z1229⟩,⟨(R u108 Z2164 108),Z6833,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z2879⟩,⟨⟨Z283,(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103),Z283,Z283⟩,⟨Z1417,Z6000,Z1417,Z1417⟩,⟨(R u45 Z2331 45),Z7058,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3026⟩,⟨⟨(R u12 Z522 12),(R (R Z5409 u20 20) u84 84),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6284,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7391 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3263⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z5595,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1894 u33 33) u39 39),Z6592,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2749,Z7770,Z2749,Z2749⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5076 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1293 93),Z5796,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2220 108),Z6858,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z2942⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z5353 u20 20) u84 84),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 Z1468 29),Z6060,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),(R (R Z7144 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3048⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z5448,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1750,Z6420,Z1750,Z1750⟩,⟨(R u49 Z2590 49),Z7534,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3397⟩,⟨⟨Z1122,(R (R Z5631 u39 39) u103 103),Z1122,Z1122⟩,⟨Z1950,(R (R Z6670 u64 64) u128 128),Z1950,Z1950⟩,Z2775,Z3691⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5130 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1353,(R (R Z5834 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u108 Z2280 108),Z6896,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z2978⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z5370 u20 20) u84 84),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u93 Z1498 93),Z6118,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7256 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3087⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z5498,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R Z1815 u97 97),Z6470,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2645,(R (R Z7642 u64 64) u128 128),Z2645,Z2645⟩,Z3465⟩,⟨⟨Z1155,(R (R Z5680 u39 39) u103 103),Z1155,Z1155⟩,⟨Z1976,(R (R Z6730 u64 64) u128 128),Z1976,Z1976⟩,(R Z2810 u39 39),Z3760⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z5313 u20 20) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1393,Z5954,Z1393,Z1393⟩,⟨(R u109 Z2314 109),Z6984,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2996⟩,⟨⟨Z484,(R (R Z5388 u20 20) u84 84),Z484,Z484⟩,⟨(R u29 Z1557 29),Z6188,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2512 113),Z7348,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5542,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1847,Z6534,Z1847,Z1847⟩,⟨(R Z2678 u84 84),(R (R Z7711 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3547⟩,⟨⟨Z1194,Z5719,Z1194,Z1194⟩,⟨(R (R Z2081 u72 72) u103 103),Z6769,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z2846,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5767 u39 39) u103 103),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u108 Z2177 108),Z6839,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R Z2888 u128 128)⟩,⟨⟨Z293,(R (R Z5338 u20 20) u84 84),Z293,Z293⟩,⟨Z1426,Z6014,Z1426,Z1426⟩,⟨(R u45 Z2335 45),(R (R Z7067 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3031⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z5415 u20 20) u84 84),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u80 Z1649 80),Z6354,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2556 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3320⟩,⟨⟨(R u93 Z1070 93),Z5606,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,Z6608,Z1924,Z1924⟩,⟨Z2755,Z7782,Z2755,Z2755⟩,Z3641⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5080 u20 20) u39 39) u84 84) u103 103),Z88,Z88⟩,⟨Z1321,Z5811,Z1321,Z1321⟩,⟨(R u108 Z2225 108),Z6869,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z2953⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z5357 u20 20) u84 84),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1474 29),Z6072,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),(R (R Z7171 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3052⟩,⟨⟨Z671,Z5464,Z671,Z671⟩,⟨(R Z1761 u97 97),Z6434,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2604 113),Z7552,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3433⟩,⟨⟨Z1131,Z5657,Z1131,Z1131⟩,⟨Z1960,(R (R Z6686 u64 64) u128 128),Z1960,Z1960⟩,Z2779,Z3710⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5150,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1358 u94 94),Z5847,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z6916 u64 64) u128 128),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z2984⟩,⟨⟨(R u1 Z408 1),(R (R Z5375 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1503 29),Z6132,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R (R Z7291 u64 64) u128 128),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z5507,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨Z1821,Z6480,Z1821,Z1821⟩,⟨(R Z2652 u20 20),Z7688,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3495⟩,⟨⟨Z1172,(R (R Z5686 u39 39) u103 103),Z1172,Z1172⟩,⟨(R u8 Z2045 8),Z6736,(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z2820,Z3764⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5317 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1402,Z5964,Z1402,Z1402⟩,⟨(R u109 Z2318 109),(R (R Z6991 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3000⟩,⟨⟨Z503,(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103),Z503,Z503⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6216,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2523 49),(R (R Z7352 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R Z934 u81 81),Z5556,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u108 Z1853 108),Z6552,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2708 113),(R (R Z7722 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3575⟩,⟨⟨Z1198,(R (R Z5728 u39 39) u103 103),Z1198,Z1198⟩,⟨(R Z2107 u33 33),(R (R Z6778 u64 64) u128 128),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z2856,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u8 Z1204 8),Z5736,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u109 Z2128 109),(R (R Z6817 u64 64) u128 128),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2867⟩,⟨⟨Z247,(R (R Z5324 u20 20) u84 84),Z247,Z247⟩,⟨Z1409,Z5984,Z1409,Z1409⟩,⟨(R u109 Z2323 109),Z7037,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3007⟩,⟨⟨(R Z509 u76 76),(R (R Z5398 u20 20) u84 84),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1583 93),Z6248,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2529 49),Z7362,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z962 u17 17),(R (R Z5564 u39 39) u103 103),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u108 Z1859 108),Z6564,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2726 113),(R (R Z7740 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1254,Z5788,Z1254,Z1254⟩,⟨Z2205,(R (R Z6847 u64 64) u128 128),Z2205,Z2205⟩,Z2893⟩,⟨⟨Z298,(R (R Z5343 u20 20) u84 84),Z298,Z298⟩,⟨Z1446,(R (R Z6028 u64 64) u128 128),Z1446,Z1446⟩,⟨(R u109 Z2356 109),Z7118,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3038⟩,⟨⟨(R u12 Z567 12),Z5430,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1730,Z6404,Z1730,Z1730⟩,⟨(R u49 Z2577 49),Z7519,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3333⟩,⟨⟨(R Z1091 u81 81),Z5619,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1937,Z6624,Z1937,Z1937⟩,⟨Z2768,(R (R Z7814 u64 64) u128 128),Z2768,Z2768⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5102,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1336,(R (R Z5819 u39 39) u103 103),Z1336,Z1336⟩,⟨(R u108 Z2269 108),(R (R Z6880 u64 64) u128 128),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z2964⟩,⟨⟨(R u8 Z359 8),(R (R Z5362 u20 20) u84 84),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u93 Z1491 93),Z6096,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z7204,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R Z696 u13 13),(R (R Z5482 u39 39) u103 103),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R Z1789 u33 33),Z6452,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2615 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3455⟩,⟨⟨(R Z1142 u94 94),Z5670,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1968,(R (R Z6708 u64 64) u128 128),Z1968,Z1968⟩,Z2784,Z3733⟩⟩,⟨⟨⟨Z141,Z5163,Z141,Z141⟩,⟨Z1369,Z5857,Z1369,Z1369⟩,⟨(R u45 Z2298 45),Z6953,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2989⟩,⟨⟨(R u65 Z446 65),(R (R Z5380 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1508 29),Z6152,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2492 49),Z7314,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z901,(R (R Z5524 u39 39) u103 103),Z901,Z901⟩,⟨Z1830,Z6494,Z1830,Z1830⟩,⟨Z2662,(R (R Z7696 u64 64) u128 128),Z2662,Z2662⟩,Z3506⟩,⟨⟨Z1182,Z5703,Z1182,Z1182⟩,⟨(R Z2051 u39 39),(R (R Z6747 u64 64) u128 128),(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R Z2836 u103 103),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u8 Z1217 8),Z5751,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2156,Z6829,Z2156,Z2156⟩,Z2873⟩,⟨⟨Z267,(R (R Z5329 u20 20) u84 84),Z267,Z267⟩,⟨Z1413,Z5994,Z1413,Z1413⟩,⟨(R u109 Z2328 109),Z7055,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3015⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z5402 u20 20) u84 84),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1606,Z6272,Z1606,Z1606⟩,⟨(R u113 Z2549 113),(R (R Z7376 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3259 u128 128)⟩,⟨⟨Z982,Z5587,Z982,Z982⟩,⟨(R u108 Z1864 108),Z6578,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2742,(R (R Z7758 u64 64) u128 128),Z2742,Z2742⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1286 93),(R (R Z5793 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2217 108),Z6853,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u8 Z303 8),(R (R Z5350 u20 20) u84 84),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R (R Z1463 u76 76) u84 84),Z6052,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2360 109),Z7125,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3045⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z5441,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R Z1736 u33 33),Z6414,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2587 49),Z7526,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3341⟩,⟨⟨Z1118,(R (R Z5628 u39 39) u103 103),Z1118,Z1118⟩,⟨Z1946,Z6660,Z1946,Z1946⟩,⟨Z2772,(R (R Z7848 u64 64) u128 128),Z2772,Z2772⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5118,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1347,(R (R Z5824 u39 39) u103 103),Z1347,Z1347⟩,⟨(R u108 Z2274 108),Z6889,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z2973⟩,⟨⟨(R u8 Z366 8),(R (R Z5366 u20 20) u84 84),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1495 93),Z6106,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R (R Z7237 u64 64) u128 128),Z2435,Z2435⟩,(R u108 Z3081 108)⟩,⟨⟨(R u15 Z741 15),(R (R Z5487 u39 39) u103 103),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6460,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2628,(R (R Z7632 u64 64) u128 128),Z2628,Z2628⟩,Z3462⟩,⟨⟨(R Z1147 u94 94),Z5674,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1973,Z6720,Z1973,Z1973⟩,Z2789,Z3756⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5169 u39 39) u103 103),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1388,Z5870,Z1388,Z1388⟩,⟨(R u45 Z2306 45),(R (R Z6981 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2993⟩,⟨⟨(R u12 Z472 12),(R (R Z5384 u20 20) u84 84),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1554 29),(R (R Z6168 u64 64) u128 128),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),(R (R Z7342 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z926,Z5533,Z926,Z926⟩,⟨(R Z1844 u44 44),Z6520,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2675,Z7707,Z2675,Z2675⟩,Z3540⟩,⟨⟨Z1187,Z5707,Z1187,Z1187⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6763 u64 64) u128 128),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2840,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1231,(R (R Z5763 u39 39) u103 103),Z1231,Z1231⟩,⟨(R u108 Z2165 108),Z6836,(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z2882⟩,⟨⟨Z290,(R (R Z5333 u20 20) u84 84),Z290,Z290⟩,⟨(R u12 Z1419 12),Z6006,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2332 45),Z7059,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3028⟩,⟨⟨(R u15 Z531 15),(R (R Z5412 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6288,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7394 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3317⟩,⟨⟨(R Z988 u81 81),Z5599,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u109 Z1905 109),(R (R Z6598 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2750,Z7771,Z2750,Z2750⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5077 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1299 93),Z5798,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2222 108),Z6860,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z2946⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z5354 u20 20) u84 84),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1469 29),Z6062,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2364 109),(R (R Z7151 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3049⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5451,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1756,Z6426,Z1756,Z1756⟩,⟨(R u49 Z2591 49),Z7537,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3399⟩,⟨⟨Z1124,Z5648,Z1124,Z1124⟩,⟨Z1953,(R (R Z6672 u64 64) u128 128),Z1953,Z1953⟩,Z2776,Z3697⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5140 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1354 u94 94),(R (R Z5835 u39 39) u103 103),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2282 108),(R (R Z6900 u64 64) u128 128),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z2979⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z5372 u20 20) u84 84),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R u93 Z1499 93) u94 94),Z6122,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7271 u64 64) u128 128),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,(R u108 Z3088 108)⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z5503,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6472,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2649,Z7649,Z2649,Z2649⟩,Z3488⟩,⟨⟨Z1158,(R (R Z5683 u39 39) u103 103),Z1158,Z1158⟩,⟨Z2030,Z6731,Z2030,Z2030⟩,Z2815,Z3761⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5314 u20 20) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1394,Z5956,Z1394,Z1394⟩,⟨(R u109 Z2315 109),Z6986,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2997⟩,⟨⟨Z491,(R (R Z5389 u20 20) u84 84),Z491,Z491⟩,⟨(R u29 Z1564 29),Z6194,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z7349,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5543 u39 39) u103 103),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u108 Z1849 108),Z6536,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2679 u84 84),Z7718,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3559⟩,⟨⟨Z1195,Z5722,Z1195,Z1195⟩,⟨(R Z2082 u72 72),Z6771,(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z2847,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5775,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u108 Z2178 108),Z6840,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z2889⟩,⟨⟨(R Z294 u72 72),(R (R Z5339 u20 20) u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u12 Z1429 12),Z6016,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2336 45),(R (R Z7094 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3032⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z5416 u20 20) u84 84),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6362,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u113 Z2557 113),Z7512,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3325⟩,⟨⟨(R u93 Z1076 93),Z5610,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1925,Z6612,Z1925,Z1925⟩,⟨Z2757,(R (R Z7786 u64 64) u128 128),Z2757,Z2757⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5081 u20 20) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1322,Z5812,Z1322,Z1322⟩,⟨Z2231,(R (R Z6873 u64 64) u128 128),Z2231,Z2231⟩,Z2957⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z5358 u20 20) u84 84),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1477 29),Z6080,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),Z7176,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3054⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5471,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R Z1762 u97 97),Z6436,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2605 113),Z7554,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3434⟩,⟨⟨Z1133,Z5660,Z1133,Z1133⟩,⟨Z1962,(R (R Z6688 u64 64) u128 128),Z1962,Z1962⟩,Z2780,Z3715⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5157 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1359 u94 94),Z5848,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u108 (R Z2292 u76 76) 108),(R (R Z6931 u64 64) u128 128),(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,Z2985⟩,⟨⟨(R u1 Z421 1),(R (R Z5376 u20 20) u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1504 29),Z6134,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2476 80),Z7307,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R u108 Z3098 108)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z5508,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨Z1822,Z6484,Z1822,Z1822⟩,⟨(R Z2653 u20 20),Z7689,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3496⟩,⟨⟨Z1175,Z5691,Z1175,Z1175⟩,⟨(R u8 Z2046 8),Z6737,(R u8 Z2046 8),(R u8 Z2046 8)⟩,Z2822,Z3765⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5318 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1403,Z5968,Z1403,Z1403⟩,⟨(R u109 Z2319 109),Z6993,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3002⟩,⟨⟨Z504,(R (R (R (R Z5393 u20 20) u39 39) u84 84) u103 103),Z504,Z504⟩,⟨(R u29 Z1568 29),Z6228,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),Z7353,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨Z936,(R (R Z5559 u39 39) u103 103),Z936,Z936⟩,⟨Z1854,Z6554,Z1854,Z1854⟩,⟨(R u113 Z2713 113),Z7723,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3589⟩,⟨⟨Z1199,(R (R Z5729 u39 39) u103 103),Z1199,Z1199⟩,⟨(R u109 Z2110 109),Z6801,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2859,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23799 ok23799)
