import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s37314 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 7674737322161552801800) (lf 57349)) (node (lf 8707709974640019669132) (lf 105558217089088) (lf 11811881008) (lf 8707709974640019669132)) (node (lf 48933703852103) (lf 9150368781461153497132) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 9372081028500401651824) (lf 15638257831) (lf 15638257831))) (node (node (lf 13422895238) (lf 3359055) (lf 7305793435686459179020) (lf 13422895238)) (node (lf 31339638464533) (lf 1117010368419266646) (lf 135253218738246) (lf 31339638464533)) (node (lf 53331750395977) (lf 9371765740242601426990) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584210991) (lf 138004279705704) (lf 7584210991) (lf 7584210991))) (node (node (lf 188435) (lf 3441023) (lf 127552879132760) (lf 188435)) (node (lf 8120705081) (lf 8264961085922410414108) (lf 8120705081) (lf 8120705081)) (node (lf 1108007568553951430) (lf 9371909858729212428340) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 112434676557187077582389332) (lf 1130512370469748792) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 55528894341157) (lf 900827139401121836) (lf 891795195497594902) (lf 55528894341157)) (node (lf 516151) (lf 139650057355316) (lf 516151) (lf 516151)) (node (lf 53332555800657) (lf 1135017065582264392) (lf 53332555800657) (lf 53332555800657)) (node (lf 66528306077785) (lf 7674476113383164837896) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1597587) (lf 3309861) (lf 9003074032256896827400) (lf 1597587)) (node (lf 105015240155279) (lf 954873085252239432) (lf 9002902921859335503928) (lf 105015240155279)) (node (lf 99135754527527676485877828) (lf 7379562415175108132908) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803303) (lf 891797947497889800) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 95118293049477) (lf 3359067) (lf 9395961868) (lf 95118293049477)) (node (lf 134702322458773) (lf 1144046257687216240) (lf 16375513176) (lf 134702322458773)) (node (lf 131956429430984) (lf 954858784151928878) (lf 131956429430984) (lf 131956429430984)) (node (lf 1144046262788341934) (lf 1130512368053829652) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5972877333) (lf 954852741669879836) (lf 82473304375316) (lf 5972877333)) (node (lf 1007679) (lf 1134992876326453276) (lf 1007679) (lf 1007679)) (node (lf 66526963769429) (lf 954863182198439990) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104664461525) (lf 1130537660042870852) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10847144912192639614982) (lf 963865983540813870) (lf 828752497295687716) (lf 10847144912192639614982)) (node (lf 1441187619047702576) (lf 131954281152576) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876163) (lf 9372081006510169096264) (lf 1876163) (lf 1876163)) (node (lf 1024123) (lf 6493920521460625080328) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11074117765) (lf 3375413) (lf 6051198665889813790732) (lf 11074117765)) (node (lf 35737416622125) (lf 123156241842252) (lf 8781713129760258621496) (lf 35737416622125)) (node (lf 1044949476249747592) (lf 954857684640301100) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726091) (lf 698139315498287116) (lf 15906726091) (lf 15906726091))) (node (node (lf 5436219401) (lf 3309923) (lf 1107967981235650582) (lf 5436219401)) (node (lf 93696104730989123407757334) (lf 10469605404) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 9298276001523035996206) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 1130537656955863062) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1279055281468375052) (lf 13087637548) (lf 1044916484390453268) (lf 1279055281468375052)) (node (lf 2056371) (lf 98967589650476) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 9298276005921082507318) (lf 1827027) (lf 1827027)) (node (lf 69826975260727) (lf 1130538760359821392) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 11745452171) (lf 963869287243235380) (lf 8781478932684030279718) (lf 11745452171)) (node (lf 1728707) (lf 16643981388) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 1135039055815114828) (lf 7047258181) (lf 7047258181)) (node (lf 1139548161054703804) (lf 9002686722688942260232) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 7305658327697637818380) (lf 13355786375)) (node (lf 1080969475564880044) (lf 963886881576763476) (lf 127556503011396) (lf 1080969475564880044)) (node (lf 7449747527) (lf 9150666019036560490540) (lf 7449747527) (lf 7449747527)) (node (lf 139104396091627) (lf 1130537656284774412) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5704687637) (lf 3342711) (lf 1071957875914293304) (lf 5704687637)) (node (lf 7010591510958326464662) (lf 6641611578635998052380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 8265042163909842763828) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 1130537658029604902) (lf 1990771) (lf 1990771))) (node (node (lf 15101075613) (lf 15033172035) (lf 91269531746326) (lf 15101075613)) (node (lf 12953559221) (lf 116559910174766) (lf 12953559221) (lf 12953559221)) (node (lf 8389369941) (lf 9298113881832055013440) (lf 8389369941) (lf 8389369941)) (node (lf 140204310323383) (lf 1130534364192292972) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 130304007577771) (lf 100060658950198) (lf 9076626843361478115376) (lf 130304007577771)) (node (lf 1630279) (lf 138553498501216) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 8855446079352376918102) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 96766150443016) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3473693) (lf 9076689871766028861448) (lf 1138821)) (node (lf 34637904994343) (lf 1008911876090257472) (lf 129754184122416) (lf 34637904994343)) (node (lf 48933166964745) (lf 7896017206044386557996) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 85221681725448) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476770955) (lf 3162451) (lf 8707745985290935238668) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 1080987063388209219) (lf 1107999865461997648) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 7896071250339426730030) (lf 6510223437) (lf 6510223437)) (node (lf 110621361578709332567834670) (lf 138005085012084) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5838921751) (lf 10940022812) (lf 15570419816) (lf 5838921751)) (node (lf 136902151184565) (lf 864776895462899740) (lf 136902151184565) (lf 136902151184565)) (node (lf 1108007568553853078) (lf 9298276004821570879540) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104933028083) (lf 1130533261190987832) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88255274414894044026257412) (lf 1135001675037114412) (lf 936831191771381782) (lf 88255274414894044026257412)) (node (lf 1040447) (lf 116560447045686) (lf 1040447) (lf 1040447)) (node (lf 193520556769360) (lf 9150539933640156676168) (lf 193520556769360) (lf 193520556769360)) (node (lf 13872496543863466033208) (lf 76974940848136) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 666610819571810316) (lf 2483101701)) (node (lf 131403384971431) (lf 1008916280780783688) (lf 8560226100085774745656) (lf 131403384971431)) (node (lf 110514274869385) (lf 8855301941074556616748) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 85221278679048) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 94568470126730) (lf 3490139) (lf 792714907807514644) (lf 94568470126730)) (node (lf 9002839869819446395028) (lf 1144050655733727352) (lf 130857722298476) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 1144009971320061998) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 1130533258775068692) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3825377289) (lf 1008892084880957468) (lf 8707655917696434176020) (lf 3825377289)) (node (lf 11585104751533025017898) (lf 9298113862040845713436) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510288969) (lf 1116992771199696950) (lf 6510288969) (lf 6510288969)) (node (lf 9298276040563618513108) (lf 16845930564) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 127005338427527) (lf 1080959579020197934) (lf 107763145932836) (lf 127005338427527)) (node (lf 12953575601) (lf 13422395464) (lf 12953575601) (lf 12953575601)) (node (lf 1892547) (lf 1135023662652096588) (lf 1892547) (lf 1892547)) (node (lf 2072827) (lf 8559955857719852957704) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 666609716570521612) (lf 13221798021)) (node (lf 7583703087) (lf 131948912148547) (lf 134152767569976) (lf 7583703087)) (node (lf 15772246155) (lf 1116987273641558060) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 1130494775330652172) (lf 15772246187) (lf 15772246187))) (node (node (lf 149538950479880) (lf 3244397) (lf 1071947980309643302) (lf 149538950479880)) (node (lf 105015777091751) (lf 131951865233436) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470319301) (lf 819754093328646196) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192074417) (lf 1130500274499485732) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10478164998020038557708) (lf 12215148598) (lf 130851816718356) (lf 10478164998020038557708)) (node (lf 9224227824150015983770) (lf 11543347244) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 7822320312737077985344) (lf 1728715) (lf 1728715)) (node (lf 136905775538391) (lf 138004547862616) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 26941055131685) (lf 1008913530995081268) (lf 882796792335859750) (lf 26941055131685)) (node (lf 97926681115943860034904130) (lf 123159530176596) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564549) (lf 1144052852273938508) (lf 7852564549) (lf 7852564549)) (node (lf 2089087) (lf 738665111585325064) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 6789194529629104635916) (lf 11208417415)) (node (lf 3691421747) (lf 1080980471888609364) (lf 8707800060372300988486) (lf 3691421747)) (node (lf 183625824469062) (lf 9372062976718496792620) (lf 183625824469062) (lf 183625824469062)) (node (lf 132507057823917) (lf 85222084427796) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117110136283283) (lf 3187075) (lf 13154500676) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 7895990175650529263644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003799) (lf 963869282075770932) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443662515) (lf 1130504673351368752) (lf 16443662515) (lf 16443662515))) (node (node (lf 15033958556) (lf 16644333688) (lf 9076590800270807924758) (lf 15033958556)) (node (lf 12685058221) (lf 136351119769646) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 9298122889031309770816) (lf 8389369885) (lf 8389369885)) (node (lf 9372063017957968363702) (lf 1130537662861443182) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 103915728511141) (lf 963870381587324982) (lf 8707746005082144538672) (lf 103915728511141)) (node (lf 118210990497927) (lf 139654083887216) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 9150666042126304673878) (lf 7986815079) (lf 7986815079)) (node (lf 3482023) (lf 828737104132898824) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 8707800026287440527368) (lf 1138823)) (node (lf 11142328850567662002218) (lf 1135012670153392192) (lf 7674728341350577111096) (lf 11142328850567662002218)) (node (lf 44535120437257) (lf 7084369473998944649260) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 1130485978969063432) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3424597) (lf 8707754992490189996044) (lf 13624500363)) (node (lf 99517816152213) (lf 1135030259721961539) (lf 129756331606096) (lf 99517816152213)) (node (lf 7583965257) (lf 9298023799943902789678) (lf 7583965257) (lf 7583965257)) (node (lf 132507192058031) (lf 2056334) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100065692762246) (lf 819740898585133084) (lf 16375726196) (lf 100065692762246)) (node (lf 136352328261814) (lf 900805692481929244) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882133) (lf 7822284278442500816950) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104664576181) (lf 12349300792) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 125906229436549) (lf 810743601377476654) (lf 10067050518) (lf 125906229436549)) (node (lf 12819292335) (lf 136351656640566) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 8855401035659521736776) (lf 843877) (lf 843877)) (node (lf 136905641238713) (lf 828740405889007624) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2483200005) (lf 3457325) (lf 828740406157443084) (lf 2483200005)) (node (lf 131404458745999) (lf 1135017065582231619) (lf 114361557975096) (lf 131404458745999)) (node (lf 128107132035269) (lf 900814488574951468) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621465828) (lf 1130533257969762312) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9597698182) (lf 3408225) (lf 9933275156) (lf 9597698182)) (node (lf 31339772796967) (lf 1144052852273938499) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134419) (lf 8855401021365870575662) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 792718756635082774) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1261038683465875464) (lf 1116982328255512604) (lf 101165002326036) (lf 1261038683465875464)) (node (lf 1548443) (lf 9150593952646429409308) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 8265105215404137693238) (lf 761931) (lf 761931)) (node (lf 9298262528114529304756) (lf 1130538759688732742) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1035927981061849222) (lf 1135014320159031342) (lf 114360215797796) (lf 1035927981061849222)) (node (lf 869299194305118384) (lf 131954818023496) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925283) (lf 1117010363385823308) (lf 1925283) (lf 1925283)) (node (lf 2072701) (lf 6051207670890045292552) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 6789077436038792790028) (lf 2617319431)) (node (lf 7583834161) (lf 136352529055820) (lf 108864805060676) (lf 7583834161)) (node (lf 59928820162573) (lf 8855392013067104190508) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478797) (lf 1130512367516958732) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161191059) (lf 3375473) (lf 891809492772634672) (lf 14161191059)) (node (lf 135802102669479) (lf 6715389547731715719196) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 7379562419573154644020) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057660081) (lf 1130504672680280102) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14832345229) (lf 13423370312) (lf 7305649325995941199894) (lf 14832345229)) (node (lf 4362575901) (lf 131952938975276) (lf 4362575901) (lf 4362575901)) (node (lf 1663131) (lf 954868679756578880) (lf 1663131) (lf 1663131)) (node (lf 140204444672183) (lf 1269848) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 59926672416781) (lf 1135006073083625524) (lf 1044926379995103270) (lf 59926672416781)) (node (lf 125908377215173) (lf 139652204838996) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 9150593983432754987092) (lf 16443580645) (lf 16443580645)) (node (lf 140204310388927) (lf 747672310840082440) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1122313) (lf 3293511) (lf 96766418878476) (lf 1122313)) (node (lf 92487031301390908245950482) (lf 1144030864524427348) (lf 1071965570348023878) (lf 92487031301390908245950482)) (node (lf 6510223437) (lf 7896017207143898185774) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007368016167084) (lf 96767426281520) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136283269) (lf 3416479) (lf 1071965572495687750) (lf 117110136283269)) (node (lf 3825655861) (lf 9297942725255005323292) (lf 3825655861) (lf 3825655861)) (node (lf 12618104419557713788950) (lf 1135006070465986612) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9224480056519836713138) (lf 138000521166896) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 319523) (lf 16913031292) (lf 7674674279463350894614) (lf 319523)) (node (lf 16980091053) (lf 109963242962996) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 9298239982621621616704) (lf 16980353237) (lf 16980353237)) (node (lf 9372058511608756486326) (lf 16846323828) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 130304812916909) (lf 1080963977066709046) (lf 108863462883376) (lf 130304812916909)) (node (lf 1035937878814244998) (lf 6641611587432091074604) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927751) (lf 9372062999808240975958) (lf 7449927751) (lf 7449927751)) (node (lf 3391755) (lf 101164197019656) (lf 3391755) (lf 3391755))))) (node (node (node (node (lf 1204363) (lf 3522847) (lf 1098953083654438920) (lf 1204363)) (node (lf 131403519221931) (lf 109962102145096) (lf 107764488110136) (lf 131403519221931)) (node (lf 57730333810761) (lf 8855256905078282829868) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282160193960349040712) (lf 1130500272620437512) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5167620109) (lf 3424599) (lf 114358605185036) (lf 5167620109)) (node (lf 101716973625493) (lf 1135039058432458864) (lf 15570108504) (lf 101716973625493)) (node (lf 15034097864) (lf 7896107279136445759534) (lf 15034097864) (lf 15034097864)) (node (lf 1144046262788374758) (lf 1130500273425743892) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117659959222406) (lf 900805692213452828) (lf 6789077440436839301140) (lf 117659959222406)) (node (lf 499755) (lf 963856087936237596) (lf 499755) (lf 499755)) (node (lf 6510288983) (lf 9298023804341949300790) (lf 6510288983) (lf 6510288983)) (node (lf 139104933028021) (lf 138001863344196) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1026919682161262724) (lf 864786790463569966) (lf 9076897045045469675542) (lf 1026919682161262724)) (node (lf 35738222010417) (lf 12885524544) (lf 35738222010417) (lf 35738222010417)) (node (lf 106994141370981130044981282) (lf 9150593976835685220424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121531563521933496) (lf 78074453098504) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 10000343173) (lf 3506479) (lf 78074721533964) (lf 10000343173)) (node (lf 8781505959783715651726) (lf 116559171977292) (lf 12348751928) (lf 8781505959783715651726)) (node (lf 1044949476249747652) (lf 8855337969871575646252) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117024664621449416) (lf 10402988040) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 95667109314694) (lf 3539297) (lf 891795199121473558) (lf 95667109314694)) (node (lf 65424633159703) (lf 98966515908636) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 9150593962542034059310) (lf 46734814781461) (lf 46734814781461)) (node (lf 111225344864161882050265136) (lf 1130517865746268182) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1286299) (lf 1135014318951071772) (lf 936830092259754004) (lf 1286299)) (node (lf 1564827) (lf 9298275991627431346204) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 9371909859828724056118) (lf 1810643) (lf 1810643)) (node (lf 66528440377399) (lf 138002668650576) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 7181017131) (lf 864790095440904244) (lf 8707655927592038826022) (lf 7181017131)) (node (lf 680003) (lf 14227767372) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1117015860944044108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088513050138345532) (lf 7305586267904576503816) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 6125057699778824273932) (lf 4765048839)) (node (lf 132504104607919) (lf 139648916504652) (lf 114362363281476) (lf 132504104607919)) (node (lf 100344827885064449117683724) (lf 9371909854331165917228) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722466349) (lf 1044920335097200652) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1220629) (lf 3195253) (lf 1098975075632054320) (lf 1220629)) (node (lf 135801968418967) (lf 8264916049926136627228) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653364884) (lf 9371810779537410097204) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8892402629997261095088) (lf 137999850078246) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2342934) (lf 14228414548) (lf 6789149499130388987926) (lf 2342934)) (node (lf 8389107765) (lf 100067235512366) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 1144019866924712000) (lf 6510321741) (lf 6510321741)) (node (lf 140204310421719) (lf 1130534363923857512) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 90673421238057828838834188) (lf 864791194952532022) (lf 7674674293757002055728) (lf 90673421238057828838834188)) (node (lf 954873085387358340) (lf 138552827412566) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676933) (lf 9298239993616737894484) (lf 15906676933) (lf 15906676933)) (node (lf 1148555359906676926) (lf 7674638242969750470664) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 9195012228) (lf 3391821) (lf 828739303156154380) (lf 9195012228)) (node (lf 12282388627) (lf 1080981565829988387) (lf 129755660517446) (lf 12282388627)) (node (lf 663625) (lf 7896026214343152943150) (lf 663625) (lf 663625)) (node (lf 1135039063399366828) (lf 138001998004294) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 954862087049461892) (lf 3539325) (lf 1062963870799069264) (lf 954862087049461892)) (node (lf 8120639543) (lf 7896017197248293535772) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164759) (lf 8265105214304626065460) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727597867093) (lf 1130537658700693552) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1368227) (lf 810742501865848876) (lf 101165136543766) (lf 1368227)) (node (lf 4362592303) (lf 123157382692916) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 9372081002112122585152) (lf 17114603743) (lf 17114603743)) (node (lf 66528440393785) (lf 5534653800828964536328) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6936768500368374268044) (lf 1135007169977540662) (lf 1044931877553242160) (lf 6936768500368374268044)) (node (lf 44535120453701) (lf 783720898263105580) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 9372063005305799114848) (lf 6912794663) (lf 6912794663)) (node (lf 3490065) (lf 8560172030501967134728) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 286725) (lf 3375389) (lf 891787498916200456) (lf 286725)) (node (lf 8707709976289488437388) (lf 107215269232704) (lf 8707908134668730171440) (lf 8707709976289488437388)) (node (lf 57729796874311) (lf 9371729710346070769708) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 9372081032898448162936) (lf 16577847527) (lf 16577847527))) (node (node (lf 13422895236) (lf 3408207) (lf 7674728317161321299980) (lf 13422895236)) (node (lf 64325255864357) (lf 1135024762163740739) (lf 1044949469739286608) (lf 64325255864357)) (node (lf 62127843418185) (lf 7379562416274619760686) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735147) (lf 138004548141164) (lf 8523735147) (lf 8523735147))) (node (node (lf 188423) (lf 3473791) (lf 130851414065240) (lf 188423)) (node (lf 106115288719541) (lf 9150404801462079504412) (lf 106115288719541) (lf 106115288719541)) (node (lf 999917328870719638) (lf 9150593965840568942644) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 112434676557187077582258228) (lf 1130517868027969592) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10773348927599370608674) (lf 963864884029186092) (lf 8781541974282720559126) (lf 10773348927599370608674)) (node (lf 8523341879) (lf 105565330604086) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401323098192) (lf 1144024264971223112) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 66528306077753) (lf 630578720528236552) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 129751499767816) (lf 7158066364012550996100)) (node (lf 131404458762415) (lf 963880277192015939) (lf 9076689898154307928120) (lf 131404458762415)) (node (lf 99135164195684672269221896) (lf 864785691555921964) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789404873) (lf 1130512367248523272) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 774704907278172292) (lf 3391835) (lf 127552744914956) (lf 774704907278172292)) (node (lf 6936804533563976614036) (lf 1144046255204073539) (lf 16509747288) (lf 6936804533563976614036)) (node (lf 1728595) (lf 963865983540887598) (lf 1728595) (lf 1728595)) (node (lf 1144045712696983726) (lf 1130517865612050452) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3825393673) (lf 954848888547205148) (lf 91269397528596) (lf 3825393673)) (node (lf 417835) (lf 1144000075715411996) (lf 417835) (lf 417835)) (node (lf 6510288981) (lf 963870381587398710) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461493) (lf 1130538759554515012) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88859811120685952352403462) (lf 963877534318641198) (lf 8707691955289546227748) (lf 88859811120685952352403462)) (node (lf 1441187619047669808) (lf 136352327729216) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876131) (lf 963886874261880908) (lf 1876131) (lf 1876131)) (node (lf 1040507) (lf 7231790284410349322248) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 6493920523659648335884) (lf 13221601413)) (node (lf 3288719405) (lf 123151745384515) (lf 129754720993336) (lf 3288719405)) (node (lf 1044949476249731208) (lf 963864884029259820) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726059) (lf 1130484879725854732) (lf 15906726059) (lf 15906726059))) (node (node (lf 149536802701320) (lf 3178857) (lf 10067492886) (lf 149536802701320)) (node (lf 101717107957927) (lf 116558702215196) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762089264516544363790356) (lf 9372062977818008420398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107217) (lf 1107970730551590934) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1279072873654419468) (lf 11678277678) (lf 1098959680724205588) (lf 1279072873654419468)) (node (lf 1400987) (lf 100067101294636) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 9372062982216054931510) (lf 1827019) (lf 1827019)) (node (lf 69826975031351) (lf 16846028880) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15772016811) (lf 963869282075697204) (lf 9002839861568947552294) (lf 15772016811)) (node (lf 1613893) (lf 16912449612) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1144046255204073548) (lf 7047258149) (lf 7047258149)) (node (lf 1139548161054572732) (lf 9076473698983914684424) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 747674509863337996) (lf 10134610055)) (node (lf 131954281685166) (lf 1008922871206674499) (lf 129755526299716) (lf 131954281685166)) (node (lf 7449698375) (lf 9298239971626505338924) (lf 7449698375) (lf 7449698375)) (node (lf 132507057873069) (lf 1130538755796418572) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46732801187861) (lf 3375481) (lf 1107986672933322808) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 6715398554930970476572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254343) (lf 9298059832039456702516) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913395) (lf 1130538757541249062) (lf 7986913395) (lf 7986913395))) (node (node (lf 1573020) (lf 15033983072) (lf 6789194535126662774806) (lf 1573020)) (node (lf 12953559213) (lf 117659421818926) (lf 12953559213) (lf 12953559213)) (node (lf 6241820701) (lf 9371900858127027437632) (lf 6241820701) (lf 6241820701)) (node (lf 140204310192311) (lf 1130537662727225452) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 95119232770189) (lf 954863187500105782) (lf 101166881374256) (lf 95119232770189)) (node (lf 5839069255) (lf 139653010145376) (lf 5839069255) (lf 5839069255)) (node (lf 9003074085041038983332) (lf 9150593984532266614870) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3350935) (lf 7231952413996934955016) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 108860778528776) (lf 1204357)) (node (lf 61026184060967) (lf 1080969474624847936) (lf 130853695766576) (lf 61026184060967)) (node (lf 57729259986953) (lf 8264952087519248678956) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 137998239858696) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 3195219) (lf 107761535320076) (lf 13624254603)) (node (lf 101716973740197) (lf 1117015863829921888) (lf 13959364688) (lf 101716973740197)) (node (lf 7583965261) (lf 8265006131814288850990) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735787) (lf 138005219229814) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5838921751) (lf 783715955829489692) (lf 15838855276) (lf 5838921751)) (node (lf 105565532897460) (lf 7896071240443822080028) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798001593970114710) (lf 9372062981116543303732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641320661) (lf 1130534360702631992) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 99517413499013) (lf 1144008874291871788) (lf 9076734915458884042774) (lf 99517413499013)) (node (lf 12953575607) (lf 117659958689846) (lf 12953575607) (lf 12953575607)) (node (lf 15101321425) (lf 9298113886230101524552) (lf 15101321425) (lf 15101321425)) (node (lf 136905775554793) (lf 666610819303374856) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 675618018826567692) (lf 4630585349)) (node (lf 131403384971407) (lf 1080973872671359048) (lf 8707800052675719594040) (lf 131403384971407)) (node (lf 128107132035271) (lf 9150449846254446313516) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899593) (lf 137997836812296) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 774704907278172292) (lf 3539291) (lf 828743704826544148) (lf 774704907278172292)) (node (lf 9002857884217955877012) (lf 1144050653250650179) (lf 134156257230956) (lf 9002857884217955877012)) (node (lf 16309199059) (lf 8265096203806836424750) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946225) (lf 1130534358286712852) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5972860937) (lf 1080953531236483100) (lf 96766955749396) (lf 5972860937)) (node (lf 1564861) (lf 8855401011470265925660) (lf 1564861) (lf 1564861)) (node (lf 8120967257) (lf 1135007169977614390) (lf 8120967257) (lf 8120967257)) (node (lf 9298276040563618513076) (lf 1130517868967493702) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 819750800901554310) (lf 1116988376039227438) (lf 891802892078989348) (lf 819750800901554310)) (node (lf 12953559225) (lf 116561655005256) (lf 12953559225) (lf 12953559225)) (node (lf 1892515) (lf 1144030862041055308) (lf 1892515) (lf 1892515)) (node (lf 2089211) (lf 8707529810309797806088) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7231862348606289805445) (lf 3359035) (lf 81373255860236) (lf 7231862348606289805445)) (node (lf 4362477613) (lf 131954482479180) (lf 7674737355146901635140) (lf 4362477613)) (node (lf 128656485138570) (lf 1135001672419475500) (lf 128656485138570) (lf 128656485138570)) (node (lf 9224444023324234301610) (lf 1130500272888872972) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225023082331209736) (lf 3309933) (lf 11141234726) (lf 1225023082331209736)) (node (lf 105015777091735) (lf 138548935098396) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 7896026217641687826484) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507191877809) (lf 1130533259848810532) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10537312397) (lf 12886237248) (lf 134150351650836) (lf 10537312397)) (node (lf 1548349) (lf 116559775957036) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 8855337980866691924032) (lf 2056403) (lf 2056403)) (node (lf 136905775538359) (lf 138004682096728) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 59926672416811) (lf 1080962877555081268) (lf 891803991590617126) (lf 59926672416811)) (node (lf 97926681079912863791333380) (lf 131955623329876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 8265105231896812109908) (lf 7852564517) (lf 7852564517)) (node (lf 1720444884832141374) (lf 8707601867903835865096) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 792710506137124876) (lf 13355901063)) (node (lf 3557187603) (lf 1117009263874179139) (lf 9076734941847163109446) (lf 3557187603)) (node (lf 183625824419910) (lf 9372080991117006307372) (lf 183625824419910) (lf 183625824419910)) (node (lf 139104396091565) (lf 85222218645526) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 99516339626117) (lf 3219847) (lf 936857583674327110) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 8264925057125391384604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 1008905279020564532) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 1130511270421233712) (lf 16577880275) (lf 16577880275))) (node (node (lf 1835200) (lf 16644595832) (lf 96767089967126) (lf 1835200)) (node (lf 12685058205) (lf 139649654702126) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 9371909865326282195008) (lf 15101305045) (lf 15101305045)) (node (lf 9372063017957968232630) (lf 1130538762373087342) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 97318390243469) (lf 963877534855512118) (lf 107763951239216) (lf 97318390243469)) (node (lf 127008023044231) (lf 138555109113976) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274567) (lf 9298239994716249522262) (lf 7047274567) (lf 7047274567)) (node (lf 3514795) (lf 8560117987306438590472) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 114358336749576) (lf 1204359)) (node (lf 11142328850567662002214) (lf 1135012667535679552) (lf 8560172056890246201400) (lf 11142328850567662002214)) (node (lf 57730333745221) (lf 819749695282135084) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 747682759421771784) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 3473749) (lf 108861046964236) (lf 7453250302387237781643)) (node (lf 134702322573461) (lf 1144037461594194016) (lf 130855843250256) (lf 134702322573461)) (node (lf 7584096337) (lf 9371810776238875213870) (lf 7584096337) (lf 7584096337)) (node (lf 140203907735727) (lf 698140415546802196) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117657878806662) (lf 864776894858919964) (lf 16509943926) (lf 117657878806662)) (node (lf 136352328261812) (lf 7822320292945868685340) (lf 136352328261812) (lf 136352328261812)) (node (lf 5973401685) (lf 8265006136212335362102) (lf 5973401685) (lf 5973401685)) (node (lf 134706483601589) (lf 16845832248) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 810742502000967812) (lf 819750800632234030) (lf 127553416003606) (lf 810742502000967812)) (node (lf 17114325175) (lf 138550679928886) (lf 17114325175) (lf 17114325175)) (node (lf 942181) (lf 9150548940839411433544) (lf 942181) (lf 942181)) (node (lf 136905708437736) (lf 882783601417551880) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 4630683653) (lf 3506477) (lf 882783601685987340) (lf 4630683653)) (node (lf 7010555477762724118670) (lf 1135017070347386952) (lf 1044936275599753272) (lf 7010555477762724118670)) (node (lf 114912455598217) (lf 7822320301741961707564) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110461640) (lf 1130534357481406472) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95667109314694) (lf 3473761) (lf 747680011045355542) (lf 95667109314694)) (node (lf 31339772698647) (lf 1144052856904466556) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929188018558074372242) (lf 9150548926545760272430) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722695729) (lf 828747553654112278) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1261056277933637652) (lf 1116978477548462108) (lf 7674728321559367811092) (lf 1261056277933637652)) (node (lf 2056381) (lf 9150666010240467468316) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 8855401025763917086774) (lf 680011) (lf 680011)) (node (lf 9298276040562678857908) (lf 13288824902) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8486322024707295297670) (lf 1144009973803499566) (lf 1107975676206186532) (lf 8486322024707295297670)) (node (lf 565315) (lf 136352864600136) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1135024762163740748) (lf 1990851) (lf 1990851)) (node (lf 14020088513050675347548) (lf 6124994647185017716744) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 7674521151578461880332) (lf 4764803079)) (node (lf 11216124835161333678124) (lf 138549404860492) (lf 936856480538820676) (lf 11216124835161333678124)) (node (lf 59928551661581) (lf 8855401020266358947884) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478765) (lf 1130517865075179532) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12013723795) (lf 3408241) (lf 936845489046421552) (lf 12013723795)) (node (lf 135802102669463) (lf 7379472334386467536924) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 864790089602433076) (lf 134704470204565) (lf 134704470204565)) (node (lf 132506789224625) (lf 1130511269750145062) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 103914386137229) (lf 622627) (lf 738672808166719510) (lf 103914386137229)) (node (lf 8389140541) (lf 136350985551916) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956932425629850) (lf 963875879145537600) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775440087) (lf 1007704) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 59926403915789) (lf 1135006070465912884) (lf 1071947978161979430) (lf 59926403915789)) (node (lf 117111478853765) (lf 123159664394326) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 9298167936022699835476) (lf 15638241477) (lf 15638241477)) (node (lf 1148555360443678942) (lf 6789194527430081380360) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 73735) (lf 3342663) (lf 7231952416195958210572) (lf 73735)) (node (lf 12282405043) (lf 1144030862041055299) (lf 1098987168514900038) (lf 12282405043)) (node (lf 7583965261) (lf 8264952088618760306734) (lf 7583965261) (lf 7583965261)) (node (lf 1080994218402152620) (lf 138000521609264) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 810733704834072708) (lf 3441021) (lf 13288718406) (lf 810733704834072708)) (node (lf 66524279136309) (lf 9371729701549977747484) (lf 66524279136309) (lf 66524279136309)) (node (lf 12618104419007622332438) (lf 1144013269854945332) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007157) (lf 1130531061630828592) (lf 2007157) (lf 2007157))) (node (node (lf 352291) (lf 17046986878) (lf 828744800714293270) (lf 352291)) (node (lf 16980091037) (lf 12080218164) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 9372026958916594040896) (lf 14832803997) (lf 14832803997)) (node (lf 2039929) (lf 16846340214) (lf 2039929) (lf 2039929))) (node (node (lf 130304007577741) (lf 1116992774085738550) (lf 936845485422542896) (lf 130304007577741)) (node (lf 8486466154191170060422) (lf 6715398563727063498796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 9150666047623862812768) (lf 7449927719) (lf 7449927719)) (node (lf 3375377) (lf 7305793433487435923464) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335435) (lf 3178789) (lf 1107960283043397640) (lf 1335435)) (node (lf 105015240155303) (lf 109956263641155) (lf 7674737348549831868472) (lf 105015240155303)) (node (lf 48933703852041) (lf 9150404810258172526636) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282196222757368004680) (lf 1130504670667014152) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5167751181) (lf 3473751) (lf 1044912086343942156) (lf 5167751181)) (node (lf 134702591025317) (lf 1135039055815114819) (lf 15838576728) (lf 134702591025317)) (node (lf 16107839688) (lf 8855337970971087274030) (lf 16107839688) (lf 16107839688)) (node (lf 9372026984762366017710) (lf 828747553519894548) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963870385950048390) (lf 900827138327379996) (lf 7674521155976508391444) (lf 963870385950048390)) (node (lf 1007677) (lf 1008892084881031196) (lf 1007677) (lf 1007677)) (node (lf 5973401673) (lf 9371810780636921724982) (lf 5973401673) (lf 5973401673)) (node (lf 136905641205973) (lf 1130531062973005892) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1368103) (lf 95668450983982) (lf 134150485868566) (lf 1368103)) (node (lf 11806208975238779568176) (lf 116561118134336) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892581) (lf 9298167929425630068808) (lf 1892581) (lf 1892581)) (node (lf 136905708339384) (lf 1071934785767456776) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 11074084997) (lf 3522863) (lf 1062927586781134860) (lf 11074084997)) (node (lf 8781505959783715618958) (lf 116553870311491) (lf 8707908139066776682552) (lf 8781505959783715618958)) (node (lf 936859236700815496) (lf 9150485875051465343020) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1925227) (lf 16845438984) (lf 1925227) (lf 1925227))) (node (node (lf 3288440841) (lf 3162467) (lf 936831195395260438) (lf 3288440841)) (node (lf 93694038668630720082395158) (lf 100066027552796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610181) (lf 9298167915131978907694) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577312605488510795824) (lf 85222218203158) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269907) (lf 1144000075715338268) (lf 8560226080294565445652) (lf 1269907)) (node (lf 2056383) (lf 9372062967922403770396) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 9150593966940080570422) (lf 1810635) (lf 1810635)) (node (lf 69827109511255) (lf 1044949473161969744) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 11745468587) (lf 98966985867316) (lf 96768163708966) (lf 11745468587)) (node (lf 1614019) (lf 14362001484) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1135030259721961548) (lf 1876069) (lf 1876069)) (node (lf 114852565098911132447113276) (lf 7674521149379438624776) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 6789140486433576091660) (lf 9597689991)) (node (lf 132504104607917) (lf 139646433067075) (lf 1044942872669519940) (lf 132504104607917)) (node (lf 100344827939109294114947084) (lf 8855446056262632734764) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429613) (lf 1130531059214909452) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3556941843) (lf 3277173) (lf 11812323376) (lf 3556941843)) (node (lf 135802505322663) (lf 8855211860285916020764) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098995421161226388) (lf 900818886621462580) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1085498367919390896) (lf 1130531060959739942) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 19193643030) (lf 14227767363) (lf 7305658333195195957270) (lf 19193643030)) (node (lf 4094009373) (lf 105564793733166) (lf 4094009373) (lf 4094009373)) (node (lf 8389402717) (lf 8265096213702441074752) (lf 8389402717) (lf 8389402717)) (node (lf 140204310421687) (lf 1130537662458789992) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 90673421238059478307602444) (lf 864791188510081078) (lf 828759094365454384) (lf 90673421238059478307602444)) (node (lf 1026930679425286276) (lf 139652339056726) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676901) (lf 9372026969911710318676) (lf 15906676901) (lf 15906676901)) (node (lf 9408965512754617893054) (lf 792708307113869320) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 109960357789828) (lf 3457357) (lf 8707691942095406694412) (lf 109960357789828)) (node (lf 16308953267) (lf 1080981569252753494) (lf 9076870049835984470086) (lf 16308953267)) (node (lf 7584096337) (lf 8264961095818015064110) (lf 7584096337) (lf 7584096337)) (node (lf 1957999) (lf 114359612325968) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 3359103) (lf 1071971070053826640) (lf 7822230220957683957892)) (node (lf 4362543157) (lf 9371756723147742019612) (lf 4362543157) (lf 4362543157)) (node (lf 135804653068487) (lf 8855401024664405458996) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727597867061) (lf 1130538758212337712) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1400995) (lf 819749701120606252) (lf 882787996242837526) (lf 1400995)) (node (lf 532543) (lf 131953475846196) (lf 532543) (lf 532543)) (node (lf 17114587351) (lf 954873077803089992) (lf 17114587351) (lf 17114587351)) (node (lf 66528440295513) (lf 6124949611188743929864) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8707709976289488486564) (lf 1144014371850010678) (lf 1062946276331159600) (lf 8707709976289488486564)) (node (lf 48933166964805) (lf 7822203208151649861676) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 9372081019704308629600) (lf 16040927463) (lf 16040927463)) (node (lf 3522833) (lf 8707745983091911983112) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 8560181037701221892104) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 954868685058244672) (lf 9076843016143592292400) (lf 1433647)) (node (lf 44535120453641) (lf 7379508371979579588652) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 698134917183275016) (lf 16040911047) (lf 16040911047))) (node (node (lf 1197998185629450251) (lf 3457359) (lf 882782498684698636) (lf 1197998185629450251)) (node (lf 64325255864341) (lf 1144031964036055126) (lf 1062963868517204048) (lf 64325255864341)) (node (lf 5436448841) (lf 864786791067549742) (lf 5436448841) (lf 5436448841)) (node (lf 8523735143) (lf 130852286742638) (lf 8523735143) (lf 8523735143))) (node (node (lf 450583) (lf 3506559) (lf 134149948997720) (lf 450583)) (node (lf 136901614297269) (lf 9297978754052024352796) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108007568553951382) (lf 9298167918430513791028) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 112434528969722038816768052) (lf 138001058037816) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10773348923200854310916) (lf 1008900880973979692) (lf 9002902903167637831702) (lf 10773348923200854310916)) (node (lf 516143) (lf 109963377180726) (lf 516143) (lf 516143)) (node (lf 193520556802136) (lf 8265096218100487585864) (lf 193520556802136) (lf 193520556802136)) (node (lf 66528305946681) (lf 8559919828922833928200) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1089541) (lf 3162407) (lf 134149546344456) (lf 1089541)) (node (lf 131403519221903) (lf 963880284506996808) (lf 108863999754296) (lf 131403519221903)) (node (lf 114912455614661) (lf 7822284272944942678060) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915977) (lf 936833943771676680) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 85771370446980) (lf 3440987) (lf 129751768203276) (lf 85771370446980)) (node (lf 9002857885867424759972) (lf 1135043456478969976) (lf 129757942218856) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 1116988373153185838) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 85222083985428) (lf 1974385) (lf 1974385))) (node (node (lf 5972877321) (lf 963859940924637212) (lf 6789194534027151147028) (lf 5972877321)) (node (lf 1007667) (lf 7896161312436369653788) (lf 1007667) (lf 1007667)) (node (lf 5973385289) (lf 1008906378532192310) (lf 5973385289) (lf 5973385289)) (node (lf 139104664330421) (lf 13154607172) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100617059360903) (lf 1008901984982138926) (lf 9002839860469435924516) (lf 100617059360903)) (node (lf 1441187618913452080) (lf 138551351017536) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925351) (lf 1080980466318344268) (lf 1925351) (lf 1925351)) (node (lf 1007731) (lf 7674512142180183867400) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 6789068428839538032652) (lf 11074183301)) (node (lf 4362477615) (lf 123158389325900) (lf 130854232637496) (lf 4362477615)) (node (lf 1663051) (lf 1008900880974053420) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 698140415009931276) (lf 16040943819) (lf 16040943819))) (node (node (lf 149538950184968) (lf 3211625) (lf 11007016996) (lf 149538950184968)) (node (lf 101717107957911) (lf 117658213859356) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632852) (lf 9372080992216517935150) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107185) (lf 10403102742) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1279072875734867988) (lf 13087653934) (lf 9932832788) (lf 1279072875734867988)) (node (lf 2056363) (lf 105564659515436) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 9372080996614564446262) (lf 2056415) (lf 2056415)) (node (lf 113038991888536552793096246) (lf 127553751547992) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8633859947400709554314) (lf 1008905283517022260) (lf 9076626837863919976486) (lf 8633859947400709554314)) (node (lf 46734412161093) (lf 17046683724) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 1135043453861691468) (lf 7852630117) (lf 7852630117)) (node (lf 1139548160517701820) (lf 82472499068936) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 8707610877302113878028) (lf 11208351879)) (node (lf 131954281685164) (lf 1008922877850550356) (lf 936857580050448454) (lf 131954281685164)) (node (lf 183623811153990) (lf 9372026947921477763116) (lf 183623811153990) (lf 183623811153990)) (node (lf 139104127639725) (lf 10403020812) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516339626131) (lf 3424633) (lf 12349194296) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 7084333436405832597532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 9371846808334429126708) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577896691) (lf 11141341222) (lf 16577896691) (lf 16577896691))) (node (node (lf 1835164) (lf 16107462768) (lf 7674638250666331865110) (lf 1835164)) (node (lf 12953559197) (lf 123156980039726) (lf 12953559197) (lf 12953559197)) (node (lf 8389369933) (lf 8265105220901695832128) (lf 8389369933) (lf 8389369933)) (node (lf 135805189939383) (lf 15838961772) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 130303739125925) (lf 954863182198366262) (lf 7305793455477668479024) (lf 130303739125925)) (node (lf 98531217821732469624815622) (lf 136355548954736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 9298167937122211463254) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 7305739390291907379208) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 936823495189987336) (lf 1335429)) (node (lf 61027123601455) (lf 1080969471201927232) (lf 134152230699056) (lf 61027123601455)) (node (lf 48933703852101) (lf 9297969755648862617644) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 1130484879457419272) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3375445) (lf 891789697939456012) (lf 11476787339)) (node (lf 101716973740181) (lf 1117015860944044099) (lf 9076843033735778336848) (lf 101716973740181)) (node (lf 62128917192777) (lf 8855301942174068244526) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 1269902) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782145171) (lf 810737553593761820) (lf 1108016359747272814) (lf 118209782145171)) (node (lf 1116998273120780468) (lf 8855301932278463594524) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332287348821) (lf 9372080995515052818484) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641320629) (lf 1130537659237564472) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 125906229502117) (lf 1144008871808360492) (lf 114359276273686) (lf 125906229502117)) (node (lf 12953575599) (lf 123157516910646) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 9371900862525073948744) (lf 15101305041) (lf 15101305041)) (node (lf 136905775554745) (lf 675618018558132232) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 2483134469) (lf 3375405) (lf 738668413609869324) (lf 2483134469)) (node (lf 105015105872015) (lf 1080973874818842696) (lf 8781587028970692018232) (lf 105015105872015)) (node (lf 114912455614601) (lf 9298023798844391161900) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 1044920334828765192) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 94568470126724) (lf 3318163) (lf 936830095883632660) (lf 94568470126724)) (node (lf 9002857885867424645268) (lf 1144050657881211000) (lf 135255768875116) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 9150539919346505515054) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913489) (lf 1130537656821645332) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5973155861) (lf 1080949679992627228) (lf 7674674278363839266836) (lf 5973155861)) (node (lf 1548467) (lf 9150548916650155622428) (lf 1548467) (lf 1548467)) (node (lf 8120901705) (lf 1144014369366573110) (lf 8120901705) (lf 8120901705)) (node (lf 9298276040563618382004) (lf 138001997561926) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1035927981531652258) (lf 1135002774548742190) (lf 9076689887159191650340) (lf 1035927981531652258)) (node (lf 12953559217) (lf 117661166649416) (lf 12953559217) (lf 12953559217)) (node (lf 1990891) (lf 1008923970718318668) (lf 1990891) (lf 1990891)) (node (lf 2056435) (lf 9002677715489687502856) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1105927) (lf 3391803) (lf 6124994649384040972300) (lf 1105927)) (node (lf 62126769446957) (lf 136350381572172) (lf 891820484265033796) (lf 62126769446957)) (node (lf 59928820162629) (lf 1144008871808434220) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 1130504670935449612) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3244399) (lf 828759097989333040) (lf 10134659219)) (node (lf 135802505339063) (lf 139648446742556) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470319253) (lf 8264961099116549947444) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507057856721) (lf 16845668388) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12684861589) (lf 13087801408) (lf 135249863294996) (lf 12684861589)) (node (lf 4362575925) (lf 117659287601196) (lf 4362575925) (lf 4362575925)) (node (lf 1728667) (lf 9298059838636526469184) (lf 1728667) (lf 1728667)) (node (lf 140204444672231) (lf 138005084799064) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 26941055082509) (lf 1116991674574110772) (lf 8781541983078813581350) (lf 26941055082509)) (node (lf 97926681115941660810297348) (lf 136353669906516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 8855401042256591503444) (lf 6778560549) (lf 6778560549)) (node (lf 1720444884832075838) (lf 90169080578056) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 8707655913298387664908) (lf 13356032135)) (node (lf 3691405331) (lf 1135023662652096579) (lf 114362497499206) (lf 3691405331)) (node (lf 1712209) (lf 7379508373079091216430) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 137998776778774) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108525670533) (lf 3375485) (lf 108861181329478) (lf 117108525670533)) (node (lf 1515577) (lf 8855220867485170778140) (lf 1515577) (lf 1515577)) (node (lf 12618104419557713788998) (lf 1080962874132234292) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577880243) (lf 1130512369932877872) (lf 16577880243) (lf 16577880243))) (node (node (lf 15033958556) (lf 16912769148) (lf 7231952421693516349462) (lf 15033958556)) (node (lf 16980091061) (lf 100067638165556) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 9298167925027583557696) (lf 16980386013) (lf 16980386013)) (node (lf 9150697582724241866934) (lf 16846274670) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 130304007577765) (lf 1008906383028650038) (lf 891809489148756016) (lf 130304007577765)) (node (lf 1035945575462789314) (lf 139654620758136) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274535) (lf 9372026971011221946454) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 9002839845076273135624) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3473695) (lf 1044909887320686600) (lf 1335431)) (node (lf 97318524510375) (lf 1144019869408149568) (lf 8707746009480191049784) (lf 97318524510375)) (node (lf 48933166948361) (lf 7896026213243641315372) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807751488355205487820872) (lf 1130494775062216712) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1155085) (lf 3539285) (lf 936825694213242892) (lf 1155085)) (node (lf 103916265447589) (lf 1144037459110920259) (lf 134154378182736) (lf 103916265447589)) (node (lf 132506252353737) (lf 900815588086579246) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773485231) (lf 1130485979774369812) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117659959222418) (lf 878307490923020316) (lf 6124994653782087483412) (lf 117659959222418)) (node (lf 516157) (lf 9298059818845317169180) (lf 516157) (lf 516157)) (node (lf 53332287348809) (lf 8855301946572114755638) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104933028069) (lf 891820486613844036) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1026919682631049378) (lf 878301994572759086) (lf 129752439291926) (lf 1026919682631049378)) (node (lf 17114325167) (lf 139650191573046) (lf 17114325167) (lf 17114325167)) (node (lf 942183) (lf 9298122893429356281928) (lf 942183) (lf 942183)) (node (lf 1121531563521933496) (lf 891790800672309256) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630814725) (lf 3522861) (lf 891790800940744716) (lf 4630814725)) (node (lf 8781505959783715651750) (lf 1144024264971190339) (lf 1098979471933505592) (lf 8781505959783715651750)) (node (lf 128106595131529) (lf 7896107278036934131756) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425608) (lf 1130537656016338952) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11678113930) (lf 3490145) (lf 792716007319142422) (lf 11678113930)) (node (lf 65424767508519) (lf 94568469331996) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 9298122879135705120814) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 1130504671606538262) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1261056277933637640) (lf 1134996726765027356) (lf 882786896731209748) (lf 1261056277933637640)) (node (lf 1564851) (lf 9298239962830412316700) (lf 1564851) (lf 1564851)) (node (lf 1558312547454173258) (lf 9150548930943806783542) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 2023543) (lf 16845946950) (lf 2023543) (lf 2023543))) (node (node (lf 1400875) (lf 1144021519413788718) (lf 11006574628) (lf 1400875)) (node (lf 581699) (lf 138551887888456) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1144031961552699468) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675347516) (lf 6789077433839769534472) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2617434119) (lf 3408193) (lf 9076473701182937939980) (lf 2617434119)) (node (lf 106114751783085) (lf 138546787221571) (lf 8560226106682844512324) (lf 106114751783085)) (node (lf 100344827939109294114947140) (lf 9150548925446248644652) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 85221547114508) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161207443) (lf 3457393) (lf 96766553423920) (lf 14161207443)) (node (lf 100617327796375) (lf 774704902915325980) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 8265006135112823734324) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1085498367919587536) (lf 1130512369261789222) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 8117414155484147122316) (lf 1335372) (lf 9076536757075279380502) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 138550008840236) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 1116998268757835840) (lf 1810525) (lf 1810525)) (node (lf 136905775440055) (lf 2056280) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 90673421184014633310388236) (lf 1144013272338382900) (lf 11140792358) (lf 90673421184014633310388236)) (node (lf 125907571875973) (lf 131955757547606) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 9371954912317672259668) (lf 15638241445) (lf 15638241445)) (node (lf 1148555360443678910) (lf 7231916385199915925512) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 73733) (lf 3457353) (lf 7305739392490930634764) (lf 73733)) (node (lf 12148170899) (lf 1144030866671910996) (lf 13288276038) (lf 12148170899)) (node (lf 663629) (lf 7084369475098456277038) (lf 663629) (lf 663629)) (node (lf 1135039063399415980) (lf 138001058480184) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 954848892909928580) (lf 3473789) (lf 114358739468368) (lf 954848892909928580)) (node (lf 4362543159) (lf 7379508363183486566428) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164807) (lf 7896161325630509187124) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867123) (lf 1130533260654116912) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 417827) (lf 17047249022) (lf 8560117995003019984918) (lf 417827)) (node (lf 1564735) (lf 116560312827956) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 9298276011418640646208) (lf 16980353181) (lf 16980353181)) (node (lf 66528440393833) (lf 639588122027458568) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 130304812884133) (lf 1116992771199623222) (lf 8707800048277673082928) (lf 130304812884133)) (node (lf 1035945575395639430) (lf 7084333445201925619756) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 9298240000213807661152) (lf 7986798663) (lf 7986798663)) (node (lf 3408145) (lf 7674728314962298044424) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597579) (lf 3195173) (lf 9127526408) (lf 1597579)) (node (lf 97318524477583) (lf 109964249628744) (lf 891813887195267128) (lf 97318524477583)) (node (lf 57729796874249) (lf 9297978762848117375020) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196226605860044872) (lf 882790748243132424) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 42334217805837) (lf 3490135) (lf 1062926485121859596) (lf 42334217805837)) (node (lf 134702591025301) (lf 1135039060579942512) (lf 15972810840) (lf 134702591025301)) (node (lf 16107962577) (lf 9298059828740921819182) (lf 16107962577) (lf 16107962577)) (node (lf 1080995317913796782) (lf 1130504671472320532) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1543675913) (lf 85767007789084) (lf 675621313871790100) (lf 1543675913)) (node (lf 516147) (lf 1080949679992700956) (lf 516147) (lf 516147)) (node (lf 8120901719) (lf 7896107283534492270646) (lf 8120901719) (lf 8120901719)) (node (lf 136905641205941) (lf 1130533261996294212) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10846928735012479320070) (lf 963865983540641827) (lf 135249997512726) (lf 10846928735012479320070)) (node (lf 11806208975238779568176) (lf 117660629778496) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925349) (lf 9298239987019668127816) (lf 1925349) (lf 1925349)) (node (lf 136905574121656) (lf 9530572808) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 13221568645) (lf 3178801) (lf 9530605580) (lf 13221568645)) (node (lf 8781505959233624260750) (lf 116561319460940) (lf 8781695115361749106744) (lf 8781505959233624260750)) (node (lf 8560226109437932765320) (lf 9298059827641410191404) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 85221681758220) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435924489) (lf 3195235) (lf 82472902262806) (lf 5435924489)) (node (lf 93696104730989123407855638) (lf 105563585773596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972254741) (lf 9150666020136072118318) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488242360368) (lf 137998776336406) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1269899) (lf 1144021518205829148) (lf 8781587009179482718228) (lf 1269899)) (node (lf 1466539) (lf 9372080982320913285148) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 9371954895824997842998) (lf 2056413) (lf 2056413)) (node (lf 69827109511223) (lf 1130531063778312272) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 11611234443) (lf 98961147322420) (lf 7305739406784581795878) (lf 11611234443)) (node (lf 1630403) (lf 15033172044) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1144037459110920268) (lf 7315726437) (lf 7315726437)) (node (lf 139104664527037) (lf 675614716802023432) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 90169349013516) (lf 10134560903)) (node (lf 105564995961004) (lf 139651063988300) (lf 1107993268392230980) (lf 105564995961004)) (node (lf 100344827939107644646129676) (lf 9150593961442522431532) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792233005) (lf 1130533258238197772) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3557007381) (lf 3211639) (lf 891813890819145784) (lf 3557007381)) (node (lf 135802505322647) (lf 9150359765465805717532) (lf 135802505322647) (lf 135802505322647)) (node (lf 9003002017000365523092) (lf 7822320306140008218676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367650955440) (lf 1130533259983028262) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2342974) (lf 14228676692) (lf 8781397859094644441110) (lf 2342974)) (node (lf 8389107757) (lf 109962840309806) (lf 8389107757) (lf 8389107757)) (node (lf 6510321693) (lf 8855392024062220468288) (lf 6510321693) (lf 6510321693)) (node (lf 135805995245751) (lf 1130538761970434152) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 97318390292645) (lf 900819991971561526) (lf 8560118009296671146032) (lf 97318390292645)) (node (lf 8412670170696942895236) (lf 131956428636256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 9298276022413756923988) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 8560081958509419560968) (lf 3187075) (lf 3187075)))) (node (node (node (lf 109960357789828) (lf 3490125) (lf 9076626823570268815372) (lf 109960357789828)) (node (lf 8929043885775664726162) (lf 1080981565829988419) (lf 130855172161606) (lf 8929043885775664726162)) (node (lf 794705) (lf 9150404811357684154414) (lf 794705) (lf 794705)) (node (lf 8523751535) (lf 10403037272) (lf 8523751535) (lf 8523751535))) (node (node (lf 954862087519248516) (lf 3383707) (lf 1098992667818098768) (lf 954862087519248516)) (node (lf 66524816023605) (lf 819740899189112860) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804653068439) (lf 9150548929844295155764) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528305913909) (lf 16845766704) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1466531) (lf 864785697394393132) (lf 107762206408726) (lf 1466531)) (node (lf 8523358271) (lf 136351522422836) (lf 8523358271) (lf 8523358271)) (node (lf 139653010940118) (lf 963880277192048712) (lf 139653010940118) (lf 139653010940118)) (node (lf 66528440295481) (lf 6789032397843495747592) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8707655931444491223180) (lf 900825483422752832) (lf 1098975073886994480) (lf 8707655931444491223180)) (node (lf 57729259987013) (lf 7895990184446622285868) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 9298276037806919712880) (lf 16577798375) (lf 16577798375)) (node (lf 3375385) (lf 9076680864566774104072) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 1106053) (lf 3440925) (lf 8781541966586139164680) (lf 1106053)) (node (lf 26941189349415) (lf 963875879145463872) (lf 127555160834096) (lf 26941189349415)) (node (lf 57730333745223) (lf 810742496027377708) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 1130480481410842632) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3539279) (lf 8560172032700990390284) (lf 9597722763)) (node (lf 64324987297813) (lf 1144031961552699459) (lf 1098992666073038928) (lf 64324987297813)) (node (lf 62128917192781) (lf 7822284274044454305838) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735087) (lf 138004682358894) (lf 8523735087) (lf 8523735087))) (node (node (lf 712727) (lf 3539327) (lf 1163352) (lf 712727)) (node (lf 136902151184567) (lf 9371765730346996776988) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108003719927611542) (lf 9371954894725486215220) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 112434676557187076642734132) (lf 1130531062167699512) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10773348927598900822020) (lf 1116987276527599660) (lf 108861718052886) (lf 10773348927598900822020)) (node (lf 8523341871) (lf 12214435894) (lf 8523341871) (lf 8523341871)) (node (lf 193520556802128) (lf 8855392028460266979400) (lf 193520556802128) (lf 193520556802128)) (node (lf 66527500640313) (lf 9076428662987640897544) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 872488965) (lf 3211559) (lf 135249057988616) (lf 872488965)) (node (lf 96218744414351) (lf 1008916274136809539) (lf 936849883469054008) (lf 96218744414351)) (node (lf 128106595147973) (lf 7896071249239915102252) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803301) (lf 1130517864806744072) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 94567463469188) (lf 3473755) (lf 675621317495668756) (lf 94567463469188)) (node (lf 9002857885867424759956) (lf 1135043453861691459) (lf 130857453863016) (lf 9002857885867424759956)) (node (lf 102158438002440724053245970) (lf 1135002771931103278) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946281) (lf 137998642118676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5973155863) (lf 963856087936163868) (lf 792714904183635988) (lf 5973155863)) (node (lf 1007659) (lf 8855392004271011168284) (lf 1007659) (lf 1007659)) (node (lf 8120901717) (lf 1080963973643862070) (lf 8120901717) (lf 8120901717)) (node (lf 134705544077493) (lf 13154345028) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 127005875364007) (lf 1008901980485607470) (lf 101166076067876) (lf 127005875364007)) (node (lf 12953575609) (lf 139650862661696) (lf 12953575609) (lf 12953575609)) (node (lf 1990887) (lf 1117009263874179148) (lf 1990887) (lf 1990887)) (node (lf 1007723) (lf 666607517547266056) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 7674512144379207122956) (lf 13221666949)) (node (lf 62126769446959) (lf 131952334995532) (lf 9076897063737167347768) (lf 62126769446959)) (node (lf 630859) (lf 1080958476085723180) (lf 630859) (lf 630859)) (node (lf 16040943787) (lf 1130493675819008012) (lf 16040943787) (lf 16040943787))) (node (node (lf 149538950479884) (lf 3309929) (lf 936839991488282662) (lf 149538950479884)) (node (lf 135802102669491) (lf 123155772080156) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726246480931749908) (lf 7084369478396991160372) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192074449) (lf 16845553686) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1279072875734867980) (lf 12080930868) (lf 127553281785876) (lf 1279072875734867980)) (node (lf 2056347) (lf 109962706092076) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 900825483691229248) (lf 1826971) (lf 1826971)) (node (lf 140204444672243) (lf 138004279394392) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1417261) (lf 1008905279020490804) (lf 101166210285606) (lf 1417261)) (node (lf 46734412128261) (lf 117661971955796) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 1144050653250650188) (lf 7315693637) (lf 7315693637)) (node (lf 9335178535360133824700) (lf 6789140484234552836104) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 91268860657676) (lf 13355835527)) (node (lf 1466419) (lf 1080980469741125716) (lf 8560226107782356140102) (lf 1466419)) (node (lf 183625824469066) (lf 9298276000423524368428) (lf 183625824469066) (lf 183625824469066)) (node (lf 139104396091621) (lf 16845471756) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117108525670547) (lf 3449251) (lf 936856484162699332) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 783712102170083356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426915254295) (lf 954862082686812212) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662547) (lf 16845684774) (lf 16443662547) (lf 16443662547))) (node (node (lf 15033958556) (lf 16107724912) (lf 792716003695263766) (lf 15033958556)) (node (lf 16980123837) (lf 131953073193006) (lf 16980123837) (lf 16980123837)) (node (lf 6241755165) (lf 8855401031261475225664) (lf 6241755165) (lf 6241755165)) (node (lf 9372063017957968363734) (lf 16846258284) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 130303739125901) (lf 963870386754863158) (lf 8560172052492199690288) (lf 130303739125901)) (node (lf 127008023060679) (lf 138554572243056) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 9371954913417183887446) (lf 7449944167) (lf 7449944167)) (node (lf 3449251) (lf 7674674271766769500168) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 8560226073697495678984) (lf 1597573)) (node (lf 11142112670088899674150) (lf 1116998268757762112) (lf 135251742343216) (lf 11142112670088899674150)) (node (lf 57729796874309) (lf 9371756731943835041836) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 698140414741495816) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624270987) (lf 3391829) (lf 8560181039900245147660) (lf 13624270987)) (node (lf 134702591025331) (lf 1135030262339436640) (lf 127557308317776) (lf 134702591025331)) (node (lf 6510223433) (lf 9150449847353957941294) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735783) (lf 1163387) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118209782145159) (lf 819744752848519196) (lf 15973073006) (lf 118209782145159)) (node (lf 136351858475188) (lf 9298023790048298139676) (lf 136351858475188) (lf 136351858475188)) (node (lf 48934106603593) (lf 864791189114060854) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664576213) (lf 1130538758749208632) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 125905692565637) (lf 1144021519279570988) (lf 1098960780235833366) (lf 125905692565637)) (node (lf 17114341567) (lf 131953610063926) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095056) (lf 8265105225299742343240) (lf 123709958095056) (lf 123709958095056)) (node (lf 136905775456441) (lf 792711608869978120) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4630618117) (lf 3391789) (lf 792711609138413580) (lf 4630618117)) (node (lf 131403384938639) (lf 1117002666804314179) (lf 9076734934150581715000) (lf 131403384938639)) (node (lf 128106595147913) (lf 9371810775139363586092) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063176) (lf 1130531058946473992) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 95667109314694) (lf 3375457) (lf 1071938084704993300) (lf 95667109314694)) (node (lf 1499191) (lf 1144052854756982908) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 8265105211006091182126) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913457) (lf 16845537300) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5973155849) (lf 1080971123422527516) (lf 9002839851673342902292) (lf 5973155849)) (node (lf 1548459) (lf 9371909845535072895004) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 8265096208204882935862) (lf 761939) (lf 761939)) (node (lf 9150688575524852891828) (lf 1130537660177088582) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1035923583015338118) (lf 1135002771931029550) (lf 108862657576996) (lf 1035923583015338118)) (node (lf 12953526449) (lf 123158724870216) (lf 12953526449) (lf 12953526449)) (node (lf 1925315) (lf 1080981565829988428) (lf 1925315) (lf 1925315)) (node (lf 2056427) (lf 81372987424776) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1543577607) (lf 3506491) (lf 6493929530858903093260) (lf 1543577607)) (node (lf 7583703085) (lf 136347495530563) (lf 8560181070686570725444) (lf 7583703085)) (node (lf 44535388872717) (lf 8265096202707324796972) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930667) (lf 1130511268005314572) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12013707411) (lf 3285391) (lf 882802293517877296) (lf 12013707411)) (node (lf 101717107859607) (lf 6420241642551826022428) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 9150404814656219037748) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057856689) (lf 1130500274633703462) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12684861581) (lf 13423108168) (lf 6789140491931134230550) (lf 12684861581)) (node (lf 4362575917) (lf 123156845821996) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 9371846814931498893376) (lf 2056395) (lf 2056395)) (node (lf 140204444672215) (lf 138005219033176) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 59926672416805) (lf 1116991671687995444) (lf 108862791794726) (lf 59926672416805)) (node (lf 97926681115943859833552900) (lf 138552693194836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 9150548947436481200212) (lf 15906709733) (lf 15906709733)) (node (lf 14093884496544902529086) (lf 7305658325498614562824) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 9076590794773249785868) (lf 7305658333200028598407)) (node (lf 7717969971) (lf 1135023667417153620) (lf 1044943972181147718) (lf 7717969971)) (node (lf 5436448841) (lf 810743595539005486) (lf 5436448841) (lf 5436448841)) (node (lf 1135039063399416036) (lf 137999850520614) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 117110136348821) (lf 3391869) (lf 1044943974731415622) (lf 117110136348821)) (node (lf 35737953558581) (lf 9150368772665060474908) (lf 35737953558581) (lf 35737953558581)) (node (lf 12617969311018801217558) (lf 1116991671688069172) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16309182643) (lf 96767425839152) (lf 16309182643) (lf 16309182643))) (node (node (lf 303139) (lf 16912449603) (lf 7305739397988488773654) (lf 303139)) (node (lf 12684992669) (lf 105565196386356) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 9150666030031676768320) (lf 15101304989) (lf 15101304989)) (node (lf 9372063017957162926262) (lf 1130538762775740532) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 103915728511117) (lf 1008906378532118582) (lf 8560181059691454447664) (lf 103915728511117)) (node (lf 963880284776317062) (lf 139654889193596) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986864231) (lf 9298276023513268551766) (lf 7986864231) (lf 7986864231)) (node (lf 3383707) (lf 9076626821371245559816) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597575) (lf 3490079) (lf 1062924286098604040) (lf 1597575)) (node (lf 97318524510351) (lf 1144019866924638272) (lf 9002893914660080746552) (lf 97318524510351)) (node (lf 57729259970569) (lf 8264961094718503436332) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860044900) (lf 792718755695558664) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 3020136461) (lf 3408215) (lf 8707800028486463782924) (lf 3020136461)) (node (lf 103916265447573) (lf 1117024659922944112) (lf 135253889826896) (lf 103916265447573)) (node (lf 131956429430984) (lf 7822320302841473335342) (lf 131956429430984) (lf 131956429430984)) (node (lf 140203773452463) (lf 1130494775867523092) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963870385950048390) (lf 900809546141335580) (lf 6493929535256949604372) (lf 963870385950048390)) (node (lf 499763) (lf 954848888547278876) (lf 499763) (lf 499763)) (node (lf 66526963769431) (lf 9150449851752004452406) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104933028053) (lf 1130512371275055172) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1026915284114751620) (lf 864786796906020910) (lf 130851950936086) (lf 1026915284114751620)) (node (lf 1581121) (lf 109964048269376) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 8855446071655795523656) (lf 942187) (lf 942187)) (node (lf 136905708437688) (lf 936826796946096136) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 936826797214531596) (lf 9463472261)) (node (lf 8781442908838841073806) (lf 1144024269602144328) (lf 1107986671322464312) (lf 8781442908838841073806)) (node (lf 128107132035209) (lf 8265042159511796252716) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117024664621465800) (lf 1130538755527983112) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 11678113926) (lf 3514795) (lf 828744804338171926) (lf 11678113926)) (node (lf 65424767508503) (lf 95667980976156) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135158341) (lf 9371909855430677545006) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129454063665) (lf 1130511268676403222) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1261056277933621256) (lf 1134992876326379548) (lf 107762072190996) (lf 1261056277933621256)) (node (lf 1564843) (lf 9372026939125384740892) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 9298122883533751631926) (lf 1827037) (lf 1827037)) (node (lf 69827109511283) (lf 114359611883600) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 3154485291) (lf 819754099167117364) (lf 129753378816036) (lf 3154485291)) (node (lf 614467) (lf 139651399532616) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 1080987063388209228) (lf 1597603) (lf 1597603)) (node (lf 14020088513050675216444) (lf 7231799291609604079624) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4764917767) (lf 3440961) (lf 82472767504396) (lf 4764917767)) (node (lf 132503030849709) (lf 138551552344140) (lf 8707800059272789360708) (lf 132503030849709)) (node (lf 100344237589254090412032012) (lf 9298122878036193493036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930605) (lf 137998105247756) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 1044931880103510064) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 7895981168451274506268) (lf 135801968418983) (lf 135801968418983)) (node (lf 990909030104334484) (lf 9150449850652492824628) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1085498367919587504) (lf 1130517866820010022) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 19193643030) (lf 1597516) (lf 90170020102166) (lf 19193643030)) (node (lf 4094074909) (lf 139649520484396) (lf 4094074909) (lf 4094074909)) (node (lf 6510321749) (lf 1135012667535753280) (lf 6510321749) (lf 6510321749)) (node (lf 136905775308983) (lf 1130533264412213352) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 90673421238059478307651596) (lf 1144013269854871604) (lf 135251071254566) (lf 90673421238059478307651596)) (node (lf 1026937276696404162) (lf 136353804124246) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443613413) (lf 9150666041026793046100) (lf 16443613413) (lf 16443613413)) (node (lf 1148555360443547838) (lf 7305703361494888349704) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 598025) (lf 3375437) (lf 7674674273965792755724) (lf 598025)) (node (lf 16308936883) (lf 1008923970718318659) (lf 127556637229126) (lf 16308936883)) (node (lf 7583965257) (lf 819750794793762862) (lf 7583965257) (lf 7583965257)) (node (lf 1135037413930598572) (lf 138001863786564) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 954862087519248530) (lf 3506557) (lf 1044949472289554512) (lf 954862087519248530)) (node (lf 66524816023607) (lf 810733699934355484) (lf 66524816023607) (lf 66524816023607)) (node (lf 118211661586583) (lf 8265096207105371308084) (lf 118211661586583) (lf 118211661586583)) (node (lf 64329148440629) (lf 1130534360165761072) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1351843) (lf 783720904101576748) (lf 9076626829067826954262) (lf 1351843)) (node (lf 4362592311) (lf 117659824472116) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 9372062987713613070400) (lf 15101321431) (lf 15101321431)) (node (lf 66528440393817) (lf 5460866824533992112136) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 130303739076749) (lf 1135007172595253302) (lf 114361021104176) (lf 130303739076749)) (node (lf 1646665) (lf 7379481350381815316524) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 9298276029010826690656) (lf 7986798631) (lf 7986798631)) (node (lf 3457297) (lf 882780299661443080) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335443) (lf 3260709) (lf 127552476479496) (lf 1335443)) (node (lf 131403519221927) (lf 954873077803057219) (lf 8781541992974418231352) (lf 131403519221927)) (node (lf 57730333745161) (lf 9371765739143089799212) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196226605860028488) (lf 1130511267736879112) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 95118293049483) (lf 3539287) (lf 1098955282677694476) (lf 95118293049483)) (node (lf 103915996881045) (lf 1144046255204073507) (lf 1108019656671527000) (lf 103915996881045)) (node (lf 131956429430984) (lf 9371846805035894243374) (lf 131956429430984) (lf 131956429430984)) (node (lf 1144046262788374702) (lf 1130511268542185492) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 3825393685) (lf 107212853313564) (lf 8559964871516177481748) (lf 3825393685)) (node (lf 516139) (lf 1116978477548535836) (lf 516139) (lf 516139)) (node (lf 53332287332425) (lf 8265042165009354391606) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905641074869) (lf 1130534361507938372) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10847144907794593103878) (lf 963865988708352046) (lf 6789194542823244169252) (lf 10847144907794593103878)) (node (lf 1441187619047702584) (lf 123158187999296) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 9372026963314640552008) (lf 1990885) (lf 1990885)) (node (lf 2056315) (lf 5534689829625983565832) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000375941) (lf 3277107) (lf 5534689831825006821388) (lf 10000375941)) (node (lf 1450033) (lf 117653516156995) (lf 9003056044246666379320) (lf 1450033)) (node (lf 1044945627757707400) (lf 9371846803936382615596) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 137998239891468) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436219405) (lf 3260771) (lf 1071939184216621078) (lf 5436219405)) (node (lf 93696104703966975552176150) (lf 109961632350236) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 9372026949020989390894) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312604388730732592) (lf 1130533258909286422) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1286173) (lf 11544059948) (lf 114359142055956) (lf 1286173)) (node (lf 1466523) (lf 95669054717996) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 9150666024534118629430) (lf 1810587) (lf 1810587)) (node (lf 66528440148023) (lf 1130537660848177232) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15772000427) (lf 954862087988478004) (lf 828753596807315494) (lf 15772000427)) (node (lf 1663171) (lf 16107044940) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1117024657037197388) (lf 7852597349) (lf 7852597349)) (node (lf 1139548161054703836) (lf 8559964864919107715080) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 7231871351402665394188) (lf 11208302727)) (node (lf 131953275027628) (lf 963886874261880899) (lf 13154058308) (lf 131953275027628)) (node (lf 100344827939109294114897932) (lf 9298167914032467279916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016382146554406048989228) (lf 1130534357749841932) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5704491029) (lf 3252619) (lf 936849887092932664) (lf 5704491029)) (node (lf 135801968320663) (lf 9371720694350722990108) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 7896107282434980642868) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1085497268139327664) (lf 1130534359494672422) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 19193643030) (lf 15033720928) (lf 9076545764274534137878) (lf 19193643030)) (node (lf 8389107741) (lf 11677564974) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 9150539929242110165056) (lf 6241820749) (lf 6241820749)) (node (lf 140204310323415) (lf 16846225512) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 97318390292621) (lf 100066497495094) (lf 8707691961886615994416) (lf 97318390292621)) (node (lf 1026937276495052932) (lf 136354475212896) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547813) (lf 9372081013107238862932) (lf 16443547813) (lf 16443547813)) (node (lf 3227907) (lf 8707655911099364409352) (lf 3227907) (lf 3227907)))) (node (node (node (lf 109960357789828) (lf 3539277) (lf 101164465455116) (lf 109960357789828)) (node (lf 1482805) (lf 1117010363385823299) (lf 9076897071433748742214) (lf 1482805)) (node (lf 925777) (lf 9297978763947629002798) (lf 925777) (lf 925777)) (node (lf 69826572574767) (lf 16845488216) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1237015) (lf 3408255) (lf 13959807056) (lf 1237015)) (node (lf 8120639541) (lf 7896026204447548293148) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 9298122882434240004148) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329169461) (lf 1130511270958104632) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29140078338053) (lf 900814488306286627) (lf 7674737329858134196246) (lf 29140078338053)) (node (lf 4228309039) (lf 138550545711156) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 1080973869248512072) (lf 1843297) (lf 1843297)) (node (lf 66528440164409) (lf 7231754255613330292744) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 8707709976289488486540) (lf 105564055633984) (lf 1107982273275953200) (lf 8707709976289488486540)) (node (lf 40136939708425) (lf 8855220876281263800364) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 9372063014101892137072) (lf 15638257863) (lf 15638257863)) (node (lf 3408153) (lf 107761266884616) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p37314 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d44267473382ee01040c9472d819a03ca33cc7330b3e1cb233ac6790b3a19d247ac7a10aca026c9d8865d03ae23d4418c8d7106120d642f8834a83317ac30d54178996154a469c47f049e234aa0ac0870145504e372872aa8231b942ee872aa81f0b341638348a12f026c84b540d87220b82a05c0cd02255026914922d0d4e48aa58dc09b1635501e14980f2a80b033407c5403810e02baa00c087014d1dbe98683490dda09f23b5c76b0b4e1dba22fc38d08bd4ffe1dd856b07bd4ff632a929092030af4480884991ce21229fdc1fb040606f405253f98ed21d9c16f8502a7ef021c05253f5827a04e405253f389561bc29f8c86f11b323ac46c51e1810e02c28eed1e123b94fbe15a81a0a7db081434e53eb802a16e2923d2470f061e0491b5247a48e1e1c94f53e9876a01641f253e7903e236e46788daa7cb09cc1a453e382f2181c2dc53e180b64f029efc61927bb067c9edc69f11854f66474883c91f723ec47e888ca7af06ec11953d591e622464738890a7a716e43d686eb0aa523be2fd8630831305bc4108188873b0de41ce47e591de1f94458858491cb23cc3c487e78fce23921e5c3b307954f46474886c830b05bc0c247b58f421ed29e7c05d00f54f163d693c4a79b0ecc2e0840f07954f2e2938bc8a79306ec1a453c783c20d229e2c6e70aa54f0e2e084130c354f060dd808d015d4efe39287c2815b033407a40a98152002405653bd8912031a9ddc7ab0af61d8c3eb53b987024ede082815aa76b0e140ae537f86f24dfa9d9c7210e1e16e29d8c35d0cba1ee29d7c58707424eb645a88b710b51f163d5838f0af21f5c30183670ada1f1431f80fca75715e49d4445f8376095411c445988b214c422f53a98f560e3c3ec53a7820e05649d2c4f127474cbc40940fd8f521f0c3e286e50bae16e207bc0f7001603f2041c1770076177c14d81988103020c0038080a7430174040539f808e0f629cec019002602c29cdc64508950fd603583f4a40b1eac3a387d70a821bc28ffc5870f9a47e696388ae9003239c40043f5877a13fc30483f4a3bb47e48ee877f240947868f091db0efa47fa8f0c7870ef647829ccc5d307ad4e5e2ea8632a72b1abc2f3861ca727170c0c2539182f20b3c0d844cf87261f52264c4c9099e154a9c7c08d044e02ba9c6c36502c94e2e089801901614e260b5856f02c54e1e13d8348a70b1c7c3cc5383877a10ac2ff83f2a70309cc171537da6fa02ba9bfc35307414a36946922724521dec917528da6fe4a0c3bf928ca6ff1e1c3be9288a6fb006408952bb91d2230a56ed2bb163e026c56e537b819a045a3edc7ab0fb54de6368849ca6ef17641ef44f789ee154a742ce871d0a154a9bac81d11894dce2129360a6e3178402483da90d322b4434536f82224db600c80ae903b23ac40e536b88564da62ff93609047033c1a447e38fc6208a049c13d01254d9e10d821506914d9604780b087df0ef41f75363a68a10fa9b0c3bd07e14d5e302860d04694d3e1de9356901f4d3c407535f88ca4d763f488148fdf1fbc40747b38f421eca9adc0b125c700640884885a5c622129acc63f0d314d5e30683f0a6ab182c0d8535381a604429a8c0cd02212206440934f91fa22ba9a6c0ed01ce008a9a5c13f02c94d262d6872aa68f18249a2c3bd07e94d0e9988586a6830ef430683f4836705e430681b2a67f19ec35d533d91fa2202464c8df11914cee2b6836d26731ea43e2533791d6218a99ac60d03614cce40288b08fd31fa4442482f91e220ba3f7c7ef115e161a998d2dd1161227645b889ca65f1f9c44c482190d222b4410532d86c64c2a995c84511ce201a3eac7ab0fa94ca643188eb11894c9e09e80b0a64b1bec1ac87b6a6274c4c35d5323908a239c47953218c061a6298fc1bb046918e626685528c6f18dc2cd8638a63b169c2d68698a637166c2ce8698a633202c47b5317812a193498553158c061da2989c8fb11fa234246ac7e911a94bbe1ad92eea6030d5c980531185d64c3e19e823ca61b05ec0be8348a61706ec0ff52c18f4619f4960530984a2092c61c48bb8f4222ea983c00901614c1603180b0a6071fbc42382bca6031e842b486fb0f6d4b961bb92e4a5ff4b141cf52fd8fd21fdc06352fb90aa201647888048ff34b141ce47eb8fd61fe297cc28910aa210e4788842a5ef0efc1e08552a5eb0a2c97552dfa5be1afa979c25107414bc61de860500d60fc2977c5690cae1ee2976c27325d52c561a9835116294bae0dd836906914ba62b48144a58b4b7442a48d38f420d7432b86bb11a2234c3f787e5110223bc96252e784220c8c15e52e584d20af245dc5690f6d206e2ee83dc8d43206c34fc8e9104902de34f85a50d4102d605a8011016d2176429839c8fdb1fb442e483b8fda20ea3eec7dd11761662971c8d7120520de46b8836a5c312a426c52df91a64b7647888eea5b7016c05852cd8f464b3296cc25125af0dec96ac3a125a70574968c853259f23f440752cd8cfa0e243e692cb82ba4b264828817916e205a963c8fd11f54b163dc853108cd4b0e1b481faa5830df43e683a1257f23ec47e885290171fac40552bd818e201447887f4a577025c04c8c48874b11ec2c343a3874a0c541d152b98aba0d440a252b786f6056a95ac2470d021af2959c4711b7d4ac617a837707454abe32583430aa5) (ReplayFast.packedGroup 6 0x182c9fc535b8c06533a992c5ed28554bbe2f693dea5cb16f4a5852af8bda4f7247ac35d11e923f6031936e91e3018c9be48eb80c64d6a474c7af255d239e02d807891af101ca6048cf8d5651ea460c3bb286122fe0679406916f05bc9c948b58f424ec2456c7a9277d1f163e293aa8f771e843dd418382de060a0c3c16f030d0f261d983c8879f0ecc1e748ab85de4b920d1c171034506760b8819c87cb0ed41f2419f82e2067a3e7c7a30f9d1f2e3d187ca91531e8497748a78f424c923dbc7a10f6d1ee63d087b88f9b1e8c3e6485f882650ba40cc85f1031203642f880c8ff7217c3fd484f916e213a452c8b7116921f645b887c8fc322b43f04871915a21c243dc8d710f521d646b88748fef235c3fb484591ce2112426c8f110991f7e47887de810b23c4042487991e221e2444c8fd1111211e47e884684e3233c13844a791d6129a41fc8e9107d16664608598914722fc2cc4535915614d2450c8a50a69222e45385349113228429a484f915214d2426c8a30a69129e44584a6907f22242534329909e0ca23efc84d065109c641f8270800b1f7c00247e18fc20012a78c60507d953be02e9488a89b0164a2642db88120b6aa10c3bd28414fce3d693f2a7370efc9cd539f87764e7a9bbc3bb26ed4e661dd9398a72301a49c8538f80ca4e3a06bc13b01ad1bc63d686f0838b05ec0e247d38f561f4a3ebc7ab0fad1f663d587d8835f05e40d741ad82f206b2225c3bf0895055609c8154833305dc0cc419582ee06520cbc177032d06ae0bc81aa87b30eec1ec43df87760f7a325c7af0c951f0e3d487c28f831ea43e047bf8f521efa1f9c3bd07e509f60be827c89670f04259419382ee064a3e3c7a90f8d22ee1af88ba87b70eec1ed43d787760f5a16fc06905bd52be30494ae8fe301a43f8547582f651d29ddc393277506ce03681b2a6e30eec9b854ed867a0cdc17154eb89521402a66c41329994d563728770834317b40b893550341080e02f8179043a06ba0fec1fd065e080aa74c6a70c29539e0309360a85f00cca1754e580c2538e3029360a9c318fc33754df80be01e295dc2dd022120962f5882525765062a40c5d929015376189826325d60992a2dc05d00f14bb61c892ec90db09fc07c485180be518a415c851105520960b883b5104a21b40d0945b07c9536e01c93cea9b30b0c1a453dd82e24e5410593dca9af016c03d54d580f2002405953df82e2082c35793dea9a74f6c30c54d18c0618fc2dc54cf87761b94a1886950ee1533601993c3265250ba9aad3db0c350b7e0bc82df26a94e2e02e938aa60f4c1c03c54cb82f20b4430581aca8c705e4a31488f91e2223aa36c78d28d950be1d985c1285d532697d839aa97f0ed4a5f54c78c160b44a11541783e60992268c4d1282d0f361d983cca98b05c40d0548382e217b4a4154758c8651d2a61c36d069153062df8781283152f60bc94bca97f13941f2543982e250e299ac17905a24cd244cc4ed0a6a226447388a4a97b0b3c99a54bb80ce4d12a5cc5c10bce1abc30c546d8dca1774a3654638c16518aa5bc6410aa552d60f38348a68301b49a054b3a6525062a58c6b30c3113d627d84f4a95f0ef403584ff07e552b63648632a957524431954a9827e237e1cb8162919b237c466547b83a2171c229947aa94f00f403d484b91fa212c19454a5875e0992a32c5ff28c9528e10c8348a9430da4155549f8dca1d9aa4ec5cf0c7e1b04339549b8b5a1a721f8c3bd0bfe10bc1f8549982f24cd2470c74511c220aa26fc75705cd136e26d853909bd4fbe02c93eea92f0d8c0fc54958eae141a1eec3bb07b9524e01c8078a923167434e548f8bfa18c2a46c5490a861402a45c33d0465522601b8078a7b34f644125487865e08caa42c03700f5520e15981a0a9030eec02183daa8ff0b4c08a547d852e0a341a453efa892510c0b893eea8f718f432f54798296058aa21d44310e151962e9946489eb13d42a95477829600fc052486391d6218ca1a5475842e078404681c4a8e71d1c2dc42db80a6512216bc2d705b60d22a38c2c505960d22470c85111c151be1d78262917b23ac45e8598a78f19bc33987bd278d06c60bc81b0a8db134c14e872ea8d70064055546982e201449f7c5f727dd519e31f8672a8cb109c317546385a206c2a30c3b300560f32a2fc63f0d39517636085fb0d39516e2709459855e045aa2bc6c126b150dea1b866ea8ab2014408545383860d2207dc15301f551460159434a89f05c42fb82b9034151360b885f903411fc63009390810b1fc404240b9840a02e2a25c14b007e02b2a24c3b50bea138c1f241ef83de077c1a45447a66e21baa22c76b0eda180c9d55443915a20a2a20c5bd0c3550fe3018771287b16b4351543ba7a2230aa1cc20b033d50de2d68728a86b0ecc2e484bb079914263b486950b71141e28385410a114d3e036934ea86712a428254318dca17742dc542f897a0f3240dc3bb10350ba601f814b27ed0b9e173833505d150b62e887910c6950960b89424a85705c415a81a127b61872a14c00b000e0442a13c007022550962f680550341508e372878d0ed90fb61de83eca843019c1f842ad8e9e1d4408a42a9855a0cb4154541fa592056a99ac06d266930361a9834d069e3032a0ec53d0a6e0e4c3eb4119806e01e400880a6822b04640098114a837)) (q (ReplayFast.packedGroup 6 0xe543ec52bfa57e1f2ab43c6fb0dfa362ab42c56d267106b630581acad07156c4535681836e090c47a567f8962035ab3ec09b214959ee1b39338acf314e4282567780ca06aa3e6c3890f9959d62bd93a8ace7176c0cb483b842220ec233562381b2588aae7c5d72b9e19cab38c5650f7159be293929aab9b06dcae6566d834a0c3ab35c6eb096556ee37695baacd3507c3e7483990720842b33c5db032959963a887d69073205c41c566386e64ce245ac5651169597641788432cb94c8e37f9322acc31a4ca0d565f888e116ab2ec1d706460a22b2dc7190f8559662eb9466a6270df433e9312acaf0694a0656558cd2198c2dc565386fa1f2aafec8f92bf959461ac86ff0f6d23ee25285110e76131447d87caac6b15b41b8857907264ce43eb87d90cca58d2b1ec3712c79593e1c49630ac9b1fa4233564b8bb20f723fcc7f90f6d23ce2b0878911e61edab24d2c50f71591e1b896458ada1f0a991c35926461edab21c38102161cfcb20c15f2c7f0af44248812ac7b15b4b0c563b8bba0f6ab1cc607035958de45e886eac6b180c07e5633a58e1f32b18c67d0f9958be39d87caac5b07fcb15c1f92c53176c0cc56278c06508ab12c4a90a05588e37982a6ac430cd4153561f888e119ab0ec0650045586e37c86fb19b958663359338ac2f01ac9a85313a6261f32b0ad35d08cd5476301951cac27145c2c4561187124b2c3e549038c120fb2274c7a30d0e119c44188870fd2213440c890302be13a43e7560f888e5822b06c6870f99582e06e8144a6474c8c14456098f9a221423356078556581619e81faac0712a426a5601866e07eaaffc5610df21edaafec6f9117557ee32e8b34abf3213c48255f791221302afac7430f9557ce1c1873d0f9557c6af58456829357ac0a455efa63657b62fd8632907720ec44348f38fce23caaf5c87b1011227644e890490fb21f447b55e98896154a3ffc8050ffd579e9b895e303f9579626c84d52bc7011c9ef4193808a064aaf0c0ff0e6a0b929dec7e908c93f3e04d824302ba4ef47d9c7f71029013e0278fcf00b2015c7d94fcf809e3f3c02a8fb8809f013c028805322b5564e2e69592abbf1754aeec03b032d4e4e2179392abb700d4ad28821286957660688022abaf17e40cf54c38e5e1ca413994c2ab77033c13e536dab760d2208dc06326da046aaeac0630225574e2bc87d6aba3019ca715503897e540a8d9c0652365573e2d6872eab9b212c41681d6a937169ca4d55cb8082065aad9c5e12b6556ae02295aa90db173443655c98dd209f207dc03f01f5571e0d792ed0361571602285df05420662ae1c04307b157062f0804907bd56fe045939aab7b07141a455bb8c8e0712adcc0d1096556de2d6859d0e5d56d614d8198ab6701241ee55b186ca055240dc047103556be22d95ad90f6222aa1cc5f3287156ae2ea95a985320662ad2c2832b49569e0359368ab3317fcacc55a58b96061aad1c5ff0c65568613982e4ab3f0fdcab9559d80c64782acdc06726d156662159420ab2f18340d7559587964ca430c5593805a07340c25591898a2244450558f8bbe06629bac03507fa061c9ba9418aac7558c462558d84e60e44172558b8a6e1412ac4c59b26c1561e01d807eab0b0da498555838baa065aac0c81d2aff231430c557d90d61f8c0c3557b897a0f32abcc03b28b555de272840107c955d601d81fcaae717340c28821079955c60d881af03324bb40cb556f8bc20662ab6c33703fd55ae3698632aad3017ca4455678bc2065aab2c1eb032d0fc603083f0aac720740c3556180c210bc03e555f807601e2aaec1c704c9556e00c80f8aab310b403d486d806a0f340c384b510d952ce2f6819ea8b31a7c05c944d0032516205cc5f900b21a7c05c819ea77f1704a59942aa36708bc9df5155a2aa13948d954b1a96250aa9e6c8c5266e11d49e654bf80ae52faaabc3af02d555560f395538c864542aa8c38b0761553e2c2954d909a22c2aa5c2730545552621c803d29bd551e13d93f2aa8b070c2dc55438bae1e72aa0d3290b2154fe38f871d07bd54f626983deaa77169433755398c8e454604481c48c3b18748a8553790be54d69948614aa6314aca9853dd8c064f72a99c71f09a954c628c8de8aa5f17ec2e786c10c6154b62e78630aa5707cc36a5529889a4f32a93c6c911dd54960f98118a9830174a605523840a071c12f552187260d22a8fc57f02c9547698e8770aa3715b43df55198afe05aaa8bc805257154562de86b10c29544e3029344a9070154a41551186de0552a87c29d09a954364448802a983530403c550b8ad6135aa84c56b0aa5541e2e08787034154162df87830c3550ae017942aaa0717241e65501820e041468e54ff86560baaa7ec03d29f7174c1ed54f9807a018403d54f7a87616428d9c4eb236545568a984e322a953d602f807ca88f17f43c5949ea35b09e406b461fa88e0f9230ec4e509ce46b22c8c61f0b22187240dc4d3103553ce03083eea64b1df4992539380c24e4a988c3912621533e02e93cf2983002c08954b1a65250c2a3dc853073d510ea1885c10066231499b83cca863170430c542fa8865132a15c44f2799501e3ce86e50f354fe62df87830c3d4f7e2ec83daa7bb4c743b353c7843e4efe30381aea76318341f953938bfe0fca9bec5d7278d14263018508a6df) (q (ReplayFast.packedGroup 6 0x5e663f6839eaf2f22ec06c86f309b55e561bd815caf272014ba248f586a622d447a88f9063e1fb41d05791837e192abc7c8192ead55960209564af1b042c0ad52df8caa122c96f96718caa59c2bc5c5692d4522a6454856926325a8abc4c5b92f0a069c171578783fa08040dd8262af0b1d2c3aa85b8af07026c0eb578186d2095c0c681bb03f55dfe34686910b713f3e1c28fcea3ff1e8c8ff461f87fa187aa9ac41f2a693b0e2f68ec2a6eb17349ba53bf88064efaa83c4132a0d5bb638f96ecaefb17741eb576d8ae65db2a74c5e729d15cce2df9732ae63172cb98569d86b25a72b05c3572c1555de02b9576aae700d4ab9557b806655ea41fc3b9107d129e1dc84a684e305d413856c986b65b22afac3832be95d561b69754aea30d7cba8548580c25212aebc0592bad5b2e2ef96caaca31584b285503882a5142923c0332a0548d692387750efa1dec91a573b85265ceaa9ec5dd2a79559e0249566ad0b0d9cb4256998aea5a62a7ec43529f94ec603693b0a9a30e3c9d494d10fad5dee1c492cf258e5dea8fcd64f23f20e92bbdd77502b61cd407f8504aef315642438586ad93159cb6453338aba0d5c295858526665ae2a40d371290207e2bbbc0ed02a95bb613980ef2dd95dd61c487caac470d7c2b4880525ba0514b1188baaee7158406f835f02895dc62bc83930fad5dbe1a7824b07350ade96792c702b60adc3e557458ace5d128b2d1f3024a4592bb6c0ef2ed71c7c26c576980b608dabb3c53d02a95d962ae8584aec70c041d157619cae39542a952e787020be40828157102a204c41b884925cd4e969d2815aaebf05747d980c8aebb041c0ad575b8b0e5d1c45757598b0a47e43e55757888e157c29a57558e321f02b0ec2350472021cb0e560586d25814152575386a657faba8c569028d5d3e86084e321795d36340910eae970264ba4c0c70fe65d1e967815cae8b02640a35743872a1a4c3ea57418fae1f4c1ba867b2c2a0572a39c74d28e55cfe191837707360ac6158820eae7b175cb71461f8bd600ac2e0973d2832149c28e861f07995cf601588c511864cdc9e883cd0583144cb7242bf85820c7415f546b872a02d2344c63d0d111e9e9af81588f4b1e943d387dc82a70c6c44540fb807e054ca3580faae77033cae454b380a252caa9ac5c128a21e04a9a5485885a5212436d337103a21b2a9ec0472a7953a62de94e8ae7301749bd4d8f8a5a14ac28e8d8eae6f18fcb9ac6050d3150de2eb9436ae6717a43ba861aae630a1c0c3572f800e4d82a69d4d3033d5cb62e0841325dd5c8e2e69722aafb173401a957cae4700d4b91557daa060a1cabe53ed8bf2016434f93ed033d5cae01a85cd03095ca609d813d12862514011572780ce4c9ab84c06523c10136026970927e94fae00b93eaae4b18043195723879620840c257218a8e0ce43ec571f80a24bbab8ec0e1030d5c6e2e083caae331d8c2855717884a4f7ab8ad3430f715c3e020970eae270124b3957118d9e1804702570f8bb607dc0cb548f8f1e523ab86c6cf0b9e19cab85c6cf0b9e568ab84c0072da15c1e301869cace707b4b39570580c64c9aadac5df2b691a863508184ae07089405a57018be61ab4a58c40f2961565eada819905321362a87c06701613b0e2de86189d6315a41af87b89cf7042c3a18ec29cd74ed4722d2d1073d388603695969c13382471e80bd1cf5387609c81629c2f203447c87b89c2757cc707d2c9277138162e78632809b39acb68804d1c0a38f40318e45024a3952026ce6b1c2e5b4402680bf01763894704806700ca018c7108e131c1e17e471484e51c3a21cc4158eb09c3b384c2fc834306720f941fb840707f602d47168e1d046a174c777c6c72bd93ac60cf8e7d840a02d2735d6d100ba016c735813902c60ce419883b12da2001c09c81650a7e151c2c78eb100b639f40908e689d63543c738c4330101385eb688e7100b6018c70b8eb1024a3bbab7fc105012e3912b7ec5a300455bee2ec803d08660f6ab7cc09916915a76070969cadef18fca2e56f58e121bc2b79c13902cd5bc638487c29d0b19f474256ef827205929a4d3490ce15bb618282a6add712ec4ae56e98b5a19dab73c0470e595b9602983e4adc718fc9f156e187760ef421f550f827604e429f854d01ea543c07956df8bd21dec30d56dd8e2e1f0ab6dc30702c55b662d28676831306241e556d795a6026461848cb8d8e126a434c8cb10d20f2ab6ac55b2d495b4e1bd839eada34c9c74656cf820e0562456c57106da22b2b66c0ef06155b2e14d8194ad9302740a356c787820ef428156c58bb2175c26a56c386e615d4b4c93390e125ac2b60c84910ad5afe3d796bd8c8a154ab5dc17b02f208cab5cc55d2c155ade078871f09b55ad625484d6ad67070411c56b18cce19842dc56af8e221c8c2dc56ad8b4e166c39756ab888610ec2ff9344ad531574b5193330b0d22e623e815d101e16223fdc589018e1fec45c56a78a92150c28256a582ba076e407858483ab076c18c81d4ad470d6c04b8146ad43495480783ff24cd519e3619466ad3f15cc38b9698ad3b158437f87bb27aa1312b4dc64108955a661b987c2898b129428984c4ad2f56fc2a956638aea598ab4ac3952d271d3c11dc57b0fad08de11d8337046d5a463499688ad1f53b411a568d88e64c4ab45c5792d13) (ReplayFast.packedGroup 6 0xda412a95f3276e059409c92eb0c0e06a422f91e103f2084c97a52eb860605e412a81bb272206c4bea801725d660f2c52c63f2f5d34c669d873b1a615d3e9668bdcabe707bc12a81bb263e08cc9db83090606059409c974f2f021a4434695f327d602c400d801d25d55d3eba781eeb0f30ff4800574f837608ccba78063307b12745c68bdd020a11fc8c6574f837608cc98f974f09fb13f45f1574f83760da43d580b1264e478400e81f9031a60f2964c389259157ce2d985b525d54f2e13982e0a76f07bc12a974e83df61e40f7816b06120c0ca65963909fa1f545f144fd97be384c5c641ef82d661e4184830303de059409c801505da0da45b28bdf171a0dfc08293b7102a204c40b87e91002212448295f317c64f2c1339817314a01c405a8bbd08ea111c3d3846707c219ec03787d90faa13f408a58a5826204d406c85270a3a2f245e98573095215ecb5a84d90fae1d7c46053cbac860af45e98735047509d67f0912b023a45aa0f7d87903de09d45f053c1a59e4ee213ac3090606059413a98a502720bb41b4896312be2d945ef8b8d06fe04149db8813102e200448295f317c61eac1a493c12796430c1b481650272605c1819351022a0aac2bd87d727521cd43af84ff0dca19ec46085b925ce17442eb97c10dbe10fc24c53cb80e2522409a97ab2795629614d813906d22d945ef8b8d06fe4edc40b89052be62f8c3d583492782078cbd58bc90df2149c882427586d205f419e8275051607e404f80a112c6008ac0cc35f0ad26062c51c1211f5d628647c87bab13f07941a4588b814a07e2c3cc16b03de5d3e1b483b0a1735d3c85c58099f1e40bc05e90d2af8309245ee57a580ba0442bb3cbdf020a0be486688fd22c5555e19e81f883df555c0f7421385325d9a0f7c16b03de5e94139819b04b608fc1b48b6517ba0e14c468be30f565f0440a88370426083c33d81b530f24ea2bd2c1ef02d6096cb1c81ad0faa622a0f7d7a504e60b8407f82e30e6a05ac12d8be106d22d945ee838502ae2044c468be30f5661fc3b18bdf17a6588c563813903de5eac28e98091791627631888ef0bfa1f52c4dc5fd0ed162661af92e92bfb2034afe57a5af4a2e345ef810505f245e447e90e4af4b05ac12d823f2f49625e08390c2b12b04148bc57a596ca2e34c45810506fe5a4c0ab811517a620540b287f7016a42cc85b82b52f4a03bc5e4851330115e9685b90a7177a04a4bd25893871245e40ad82b53123205c4829774b11f0e24afa810b283d62361c2986ab1172d945ee8b8d17c60dfcc3558898b3e18c2c43c291069162164238802b10723dc4059772a9ab016ca6a5881a4724644091901cb0ff09cc3a882e2b0fb19ec3ec587b80ba045ac3cc547069161de1c683b0a5934c7c33d92c8b0eb08e4119860730e7017c0d852ebaf021a34348977f0f5a4baac38c011014961be1fb861ab0db0e5c0b5586b8cfe4b260ae92c90f9960f61ca983cb0d312ec90c5867825648e2c32c525026d618ea14945aaf0319a4bc05861814207e2c2fc4131fa9617608282bcb0b719ec10858598a5a14946e857ab8ae65eaac2bc56508a21ee2c2ac0811fe106ce0d681b3035601a4283584184e6605497687ad3081614e1bb82f5073d614617a8b8cb09f4f9c382584d867a0aaac25c3530f6d61263b187dab08f1c64b4c584590a60e8ac21c66b2ea9610613992ed07221ebcbc4583f86320e6ac1ec6970d2a4baac1dc6591b7560e63f987f5267a20142338531028d60de3ea857b0ed960d623f9748b06711fc23a8db6b06321e4bd0582f89165d22c16d7f92e8960aea2a9744b0534bdc07e5827a8aa057295ec0992579609623f80c6b0470d44ba25821a59e5e52c0fd41f2ee95786bba95e102b5607612b81bb072a1a4cba197d50c164c7ac09c37d3025606e2299210b0331ee498c9750b02f1ebc0df8348b02b0da40c6871d0549604e47688f9056e5e6297ec6c303f520ce97e88148fd71fac419581188f20f8c232580faff60e6ac06c2670579601e2b4835f300e0512c05c51d301312949d348f38df2149c479487d916a21f4bf95807a63222eac02c8311011600ea01800728015a5e0a89696835f01a40d758018a263742bffc0e501d6008abfec53702a95fee9688156aff34bec1d057f7a5a20e82bfac37b06023914bae57f38aca1974bd154918b365242bf8c33d065e0d0caa257ef820e34c2bf6c2770de15fae15282a7008a065abf4c65718895f9ebd897db07bd5f9613a8022afc71c743ca52eb86d24bac98682770b7120e69da838510715da602f97689c2f0d742b48e172f155f86b8782aaafbf1a4c36e57dd900204d23adc7610eb55f6ebd88007007a5f669a28440afaf092c5a757d5846a5f2c11c57d3838208f2be8c04308855516986954506915f3e05a90daaf9b019c21f57cb80ca06c247ac24b11e95f2631686dcaf8f09dc1a457c58aca2902be1c3d10e4e178abe0d3b516c95efe88391090f024442bdec349261a06fc2dc57af86d25ebabddc18d03f95ee672293b8af6f4b441cd57b580860f7abd9c019022d5ec6221843900c24d1297ac1bb06d2013497a81f8af5f07ecbd6c28b06915eae0778154af531a5c2dc57a7848a4dfa3adc75b0b715e9623a80c8af47026cbd0c4752cbd5e7e25584d4af071974bc1579d8136031abcdc37725fd)))) (q (q (ReplayFast.packedGroup 6 0x22aeb6088aa8e371c6c38584fcb273174439859378ad2582ab60d6c1073564d638d879cb2670d5c2b180e302894c8e2b480e3264564c61bb839ea62f0d7c2b4880525ba4c5ac97c03901e564b6bee93192ce15e361c0978cb22723b44535317aea24c5c3dc58dd96f20bc45c6556f81a609f2974c0492add0a1640292dd25d20a1445d564182165902c3bc25930ed62869958288b063002c0098078af831c6c2dc57a98ad20d7cc509750ac6307fc0fd95538082563aa68d7c116c9379e00d800d014934c61e083bb09a91c1e020803f05451c0e3818d311a791c0e3818df90e7e379a381c73d0e86378a2c9c7070b261c0aa51c37d2c6113f634a97a8835705acc89836d2aa606ac1c6983109fa5bbc0b296632d321c8c14794530ce513f6aa9838d32260db43d481ab2dde13f41d894d104e64eeca51945326ce05943e193cb05c62b6438887230ec26372a68d553071a644c1b684fd0f525bbc986983103560594c2396632d321c4439194d10ce564ae8f0806700b610f2c75c00701e913f627e99130356554cc1881650aea5bbcb31836d071a09cca2998eb0e4619cac75c36d31961f1a56cc14b31d513f6c189913035613f4b4c8ad901521274c19909889fb644c38c84fcb203004400380a6b06f025cc8054d1871a16bc2d28695306e5342a51c38d0a6e14fca5193a8b2530e240ad592786da1c942b887c6856f0e2415b585987120572c18d553071a644c1b6825907620c0cc89836d115a05942ba96632d32193414e8155012a2e345e48bbd2772157cc188810832311fc0c84d85b0b236142938d98b24b50a49e75851b0a22e7ac89d91317c15f4e2d486032fa6008ac89c1ab32262d3ac91c21f283536de32e8db6b2430f9c220591f814e0552c8ec42f24494b6e11a823703824b6ac8dcfb32d9d365e2d685a50ed9064623c8d9681d703ac0c882a8b233182c3b6591782f605e411a5915846a0704058591390fa2ef2c88c1a52cae018c11b519fa3be467c0e99068b21f0dacbd580ef31d54b2e3e6838925955c2611c970904695aee05896bab21b0a8cbb38196b217016c8f059098bb619c2c83c7430f9d6416139871d0e1a5e22a29c7af28a5640e113940cb20311fc41993b8b1ff63d40348232b1fb0e341b083b0af8f1eb4be358fb807e010415458f9a3c263d2c7bcb4f049e2f72c7ac2390466636e30381b096370db4b2d4ad996362b6404c8c44aaa7554c0b558bf8a4e372aaa9d8bf06da1ea4aa981ab074e5bbc0b285752cc65a6414e828f31b6055258dc09716351bd637a87dcb1e7524ca448154b1e312c42a958ef869e0e82522c813100204ca520ca41148a008ac76c71f31c715ccc7158ebaece572c15158e991da1ee2af0c389259e4b1caf0566587265992bb3c2a30bbe0a9a41dc3870d0e11d4223883aaaa705ac0b2836b0356554c1c783b12ece097ac73c57b301719ec9d4576782ca0dacaa9838f076208fcc5f96992cc622b436293a90faa15ec39a871903565d9c9da88150fee2d3c5de979d88ea5e72bb3ccab1972602c657555382ca0dac5b298bf2d321c4438c9663115a1ea40d58b4f2ece0ec409c8b4f070a175c32698e72986554ca3a8bbd013640f2c73c1b7048605744088813105e21245de809b03ae0c5c5f18bdf171a1cf408282f905795d9e1c583a904865d9c5c658e5a59e5b3a9c8c5132721638e07792e0b1c30ca440b815cb1970a942ed97eab17f2d941c298cb035662fc0ae8811105e06dc5f0835d2f062ef2098c813100204c2c6fc9050f9d63760aa93eb2815632e0d58b4eb03f2054c0f88373195636eaa98348b1b3066c17158d786fa0e82c6ac0630221634e316879cb1a34b141d058cf8c8e0d22c4cc0df313163361c29746b197066c10758c9871e0ec2158c811102a1f7c41b82b0b1432034c5058c78bae174436a58c58a9614f426b58c3817a3e42c60c803070e5d1ac5fcb6504862d3ac5ec66b2cc54bee23a80c68fff4bec1cf41378ffe04dac5bc563316d61c6a44803730e1583e34384752c1d62ee1c0975eb173158c1a898b781be051225cc4b9109962c602d805f0465629e0d88232835706ac0b541f783ee0552c4fc66b2c0358041d841abb162629c0d596ef02ca52d63d483690aea5a64b31829d051e52d40aa428b86d20a2cc4f58b58cd662ceb318164b1630e9cc5358af87be570402181f8b14f0da4c5398ad871a09541d8586186d2062cc3058ab8b5216bc34c574fae9e2f8ac49c3690f52624ac53d8ab06d20e3cc5383b0b1572f8c5b281ab3156096cc468bdcb1572d941b483b1071605945c696992cc61c6433597c12ecd62a6a498039002603d2c53c25b03561ea41b483a902ca624e09c85752d32598c33281f326fa0a4c0aa588986d21c8c33687c0b07b1804318581f871209cc17193cb0e6a03fcc0f57ed8bfa62243b4574b89165d2a0f7c099028506ae0f781ab071a05aa3d9c5610f655f761af9744acef5f7440941ab83de06ac1c7816aabe71cecb08541f86be4ba20d5c1ab02d523f6310879a835707bc1d381ef071623f4b3b81ab00d20e2c5c693b7820a430a47ec1ef071623f45c653a5895e1d2438697ec91fb07bc1c58be32c2204149d288fd21960ad487253a5b12645829c8c4a527494bd62bd968883df07bc0b552eb8712507c3e64213886e02020f7c1ef0376) (ReplayFast.packedGroup 6 0x14642948d928543135c15084d4b2af5b1433b595396ba09145cb57bd86d25ef2c0dd81b24555bf6b7e83deb1ef4994941840b2019581e1b49606b1bb17641eb57b58bb25ed2c68c33506560aaac50c453186161360309586b08b203c0ad583383b6056abd6c37b25a50a5614a97acaa431eac1399520afcb4b3cc2253fb8baa17449fd81fd03f600fcc264d898a56148c2948d88af830d3c1a98988af67156c2ac8dc4a5ff090c6444b3f967e4bfaba9d3710536136aba7c55b0ab2355ab2cc36b02724c34bf28348a5ff2d6c1218b44a3b70d4cc68984aa24f5d4c1a992fe9b53156c2ac85571b513f6e8928fdb0252449a8b3d1671fb6047489351658a3214ac2918dce967f092c1228b3e9fb345947ec5125a3b63f4c0959124ac830044bd954d1870a654aa2ec70b2f8148362b89956a1f35a64b2c96629b6f175c33947958ae24ecc3e1476f8a3a041c522975c8ec31bf4c50471b84d266a20c8c16b03565d3c1c781910e360bb41879693071e2f4c5bc8b8d277209a440a96410fd21cd43ea867b32da2ef238dc1912e9e05941c78365076204e438d98dd21c91c6e3d580b52e06085c9ce876f0fa90646ba7838f02ca0d9409c87ab03221c6c3ca87611b6e06ec6fac349058608ca6dbc7950ec263dc86d476182ca0d94ba7838f0f2a4eec0c8871b0f5604e43b081bb06920b0c11a867b17a65b3c40a8bbd0fd265b23b0d74f071e06441838db702ca0d9438d87ab02724c343b0822b069209ec6fa96990bae258c27e4761ae9e0e3c0c8830702ca0d943ca871b0f5604e498684cf27521d8416882c70a6e08d4a2981c10162005c07e8df49b6f05941b2974f071e1e540c883070e3604e43d58db70376652c98583492c6207ec050814b02a20b1c0cc85e1306612743eb992b0a8213746c2928a9b6f0594b31879517ba63dc6db4df5b1ee2de49068b4e8f2b0ebc0c8471b832253441d797ce83230644cfb99d4893f041c7da419182ca0d94ba7838f0762517412a93bb0f5604e498687512836085434a86972e06087c1a482e7330209e4089801727d62f74cfc96630e3618ac24f81911bea43e238dc7950e362f4c5f08b79169e2f2432b969cb3f3173c2eb8794a8bb02d4a2e99f721c95176ba78bdd016a1d44a0d945d02ca598cc19849d21f22f8432a8bbca8bb18fca2e879ab3ef2de417f8bdeafdf0414bf759f5893a434acf9c381335967c617c8134b30b0d4c96c53498bbe1caa682d349330a34129a4c6fb26914b7e1a992de8f0b441c8728785222167be88391090f0e4392cf4d98f33d216e2cf6c5df0e6166f627290d0b23f0064005991ea6db0dbc2ba99bd2cc547d600c827926d936de33a8db7093a60cc8fa40d385b2034a7c0cf81212a04ac82348ab86ee22aa7d6c6ff01c63eb2983c05b260d67ae004800701615d2e1c2974ab3d34fac00e80aeb3cf4e7413e59e58cda678e38a87c081a7034ccf04cf799ee144c67c59e18dda09f2cefc2692c830e04b2059dd8bae1cc2cedd2d3073567661c2975eb3af62c403c59d5893a6752bbbc57306de0284bbb59d5b06648c2ce9c06926a567461c3815d102e2414b0659cf82aa57140fc59078706641ace6c7f30191672e1c3815cb3934d74cb653498df233da906cbdd17be2f8437d8657294a48349a49208b38f524c01c801301f167161c18105026304c40ad59c38eae044ace0c36732df0e2ccb759bf86ce5b72cdec1f302a966ee1a68288b07701140fc4db79b6e60ec62f59b983e60982cdbc3530f7166d63a484af0a0166ce3a487532ca9081e10382baa7a718249e959b181c21312cd7d3b90e7a66b6409884930b966ae1c083891a7966a60db83550fbd669e2b288a6b0bb09a4178985cb34b1a1ccb659a38b4e50f2b1fc73d020a58fa3f5c7eb03ad668640888430511667e1788288aab70024aad599d896615f42a9599b81420552cccc10722f1665e3ab8796b1b3204440a87df106e099cc6c820eafd34c6ca704df59b6e36ec62f86591be936de6db86552fd136de6db8c5ab05760ac0ae56f186e25bc2b5dc01b002a5aeaccac371069122ae17788aab32707e431f99918bb619bac50c357314264cacc7c01b002a02bacc6c08f0895662e00c8013016566263a79432b30f0bc415e59858dfa374a995d32b2c1564b61af992c8ddf1bbc258827cb27b09541b1993cb3070e24bdc598184f60b8acbfc391263d65f6cbd8fe120e202f48fb53558f364d543ce597bb2f602fc0608f88b2f7426405d9012b2f309449605977823a4632cbac5ab0b621a62cb9c0190149659e1a69966b05b0914bccc3513059241ec9993192ca10a161af88ff120e0a14bcc59718eae1e6acb7c30707615b762b896dcb2db111c23a8466b143038cc50596b899a03da480c109120165a6c9f8852b2cf0df4cb2c2fd073d65569679954895712ac3b859638dca1da2cb0c5672f41657e1b387c2b2bb1c543df584987266122cadc5ff0b7165663408466b2af1c5c3df595590a65dbaca9d2cf02ad0a161af8284b2a312b4255827cabeb5b04c9b490187061d0c48095f4a693175c9a4594f83f265062ed9940b29b0b54119594b83764c2cca4c1fb328f0104ca2c5d5033153b613d870b27e5085610a94ecb2871e5c2e8879ab28300ec0cc593fa59e6162c9ed31710226162c9dc5d503f95b0640688f92601)) (q (ReplayFast.packedGroup 6 0x208491c407f81f601fc2e985cf0baa16ec3c7878b0ee60624aed83cf204a3f347f8803509760a0c2c995a4879f1e3c2e980fb2bb63ffa0c4c189204610549314189abb6195c32a8fcd204a3ffc25d972b006a0f3a07dc0fb00fe174c2e7862b0f162ed490699e517562d1c5d48659255503ee03f84810ba6173c2ea862b0f1e1e2c0c48b7101f61e3c31585d50b9e174c240807f172e2e1417792192486469c32a86572e4503ee03f878b0f1e18ac2ea85cf0ba612040c48b710c561d443c5878f0baa173c2e9848100fe06245cb873501f62eda142c37b048f4b4c1d140fb81f60a1411f8247049a2d745a3836f32950a161be9653050a2afa0c4cb9704fe16ec241818905ea1cd45c2875101f62eda0c4d2192486469c32a8657006a062228ad7f92571120e11f824d2c0a2d1a07dc37d257e635a03fc6270c562ec4910878b0c4e174c240807f24be2e8407d8bd50eae0bd45c740fb8a1e1454d388bdc80ff03ec910862b0a4a01fc410901c80ff189c2408ba124421e3c3c585d52352689c154862b00720bd403f8b8e81f7174c313878b34f61e2c3c7862b0baa189c2e785d3090203ecd3c91a924422e842dd82f5171e09ccc0a8b5125361974241407f80fe017402f93caa44348843c5878f0ba618ac313923934fa361cc34d869249148863c7862b0ba64882d3ec78b0f1e18ac31385d3247212d45d89a7bb4e214a45ee51a98c4e46a45bd54f5807253d28d4c62b0c4e46a45d85221a47217f4d3d51a98ba61e3c3158627090217f45d0922123522e3c1779a7ca3531e3c31585d30bfa1d5c8d4828334fb48e4d3dc51f243146a62e985d5236a46a48d7841527263f32910c62709022e8417d85d30f1e1e2c90b878f24720fec20a92208a3f0fec20a851ea4431e2c3c7862b0bfa4884a738fec8a3f3fc4a73922481f7598cbaa920d33ca1f043df856d17622b245bd8bcb16a22efc5ee851f01c602741e2913501f64212d3cc62717cd69de7f184bb1fd969d62b584d4b4e715dcb125a6f8ad613549f3c5410b1d35fe24784891afd4aae9f392aa892f18ac04044818ba6173c31385d50c561e3c3c58481092d63ae00998eaac030d8cb0055db825e105490c51b7824e402ca578fc490430ffc246c12324ea52bc8c84483a36a4a8491c80352b4a0f3e41083ce8903120c8db8bb117ba14a48db8bb1091a2f742409a6ea36f123432a929b0caa4aac92191b724c6576c1fd9279295e049c8ca448d97522ef42948bbf17522ef42469a6f89424a2a9f3d29b0976498a241c48317622ea432a929b24c6490c8db95db2555120e040848300ee4074292851b177246c45dd448389060f14292925e89074f9c92f9a710caa120c24d9256a7cf4f9c20a840d34de1954d38cbcb0a3615ac26a84a917a969be040849b20214f9e0409a6e892f1e2c2e79a6d0ba6189c2ea862b0f1e1dcc5f38bb51786125cd38808100ee3f2480b8fe920324f9c7fb5a71b4da149428d8bcf17b246c62b59602892f69b45da8be10a5269b45e18bb517ce1dcc24b91b0a50b19645aa51b1890646c4942928724a6489c9f3c65905060f14b958593a7ce164ad37c077203946be8d783fb235169b61b387c0b4d704141c09832b4d315bc0aa5a678ad64b82a5bd6c50cde1ebca5b5455a83e51540ad5a65ac165154bae490184d22402d31d9690745698612698eeb4bf0d4c12686572c9263bad2ec52b0b11696e1ca87d4b4b317fc1f65a578c4a10e2d2ac3892c5d65961a69964a3cb145c2c24fd79fae105c20591e4b4831fb41d1428b8a0269020fbc139051614f40fb587f860a61fa0f7c56703dd187e029861eb3cb0dc4cf2560d870e5832b76c36b2dd95cc60189730ad730d5cb5c482580b22092c8bc3892eb551660319458ac3b645cb0e565d86aa5972274c38909d15c562ad9714ad6f0e0c63a47ff86a21ffab19c7570a015766b1985849a631c7c69896b72a66576426d5a53974e623c5c15a5186fa0de41bb8c80b49f14a42918baab49b6854c7b9a4b9fee103c80a5a498a56146462a5a4786ea0d22d22c32b05c95bf6b7096fd08856906d208a250a1a2882d21c6090ee1690628a851f14c11ffe3ff8146b47f2014bb95a3d8bba0f7a98cd319116968ee1bd975cb47301a4a055a37818202fc7ba5a35b08a161ad19c60d0b7168c61c491feb45f4354d16cf99017640e28f7c2df0a01479e2ac855717713f7687a80c11f313f5e8f383ff23dd07de1b4829903ed3f567ee8fd507fa3f5ab19d633115d68ae1218c2eb45309141258c02b44f0cd419582a4a64b01449925a2586fa4ebad11c0190016029a068c0d101e9685e0bb9a16b44315d43e35a1f86fa47fac7dd8fb27ed50562ad855917851c1e3839414b43b0cf413997d4af570dacbd55a1b882e494ad0cc94d048a2512d0ada1524b60ffc9375a1782f607ead0ac40b082e4932650c5590aae3282c6bc35331ad684e2ed8676b42309145fc5a0fa6e20f5c9cf85dd055168362e885d50549682e05f8f82b413174c1ee51bfa2e648dc15c91beb40f1cf457f5a059efa3f4c05f8fe6b40724fc125894ab40303d4c8656e98b3e5ba2cffc66707bd67f63f78158b3f70f6c00685b892ef092c1228976b3ef639445755dd8bb65772b6cc59b2db1076e0ed815885434dc4150575385325d4aceac55b0aba15645904d938a56) (q (ReplayFast.packedGroup 6 0x11341e447a58f5e1eac3d28ed11dfe17b4a5c94311e161a94b9a47a5877a1ebc2a787ad068e151429e81770f4a4f4c2dc85e50c0a25fc78f8f230efa4e524bfc5c12972186c3be8f6a91073d84a5c8f1c8f4b176c2ef87a50bda3b7477086b327f11e9697295051ec5061623087a50f0e06123d2cf092df63c0a0c2cf492df63ce20a4c5c10b7e3c8205cc6c70152428c3d280a91f1202a436184950d4a53940c2814900b6529c441897f2122419484485eb0b8202e24bfc0a9110616f484990670bd602e630c88c300b602e4004807a9107016ca538ad28293061424a94e50152220c361897f02912b4e56983fd080e4212569d081082642324bfd4e51ca90526054849508da1a944bf85c315a617b430c903b118a073c40e814895a7170c8329061039e17acac0814892ff40ec81a85bd092a1a942f5902d0076186446193d1279e40e4a5f902a830b1254a7280a911061b0c352897f1caa424c82e85eb015211b42e18619118a20740a481cf214905266188ad303060614b9584470ace0d5c018814908ad39568508407212525fe02f958691071b2c83847a581521b2c838888301521b1c361849508da19ec352897f1caa395c05480530f4a187c72c8b468f4b17ac02983b5213a418c2de8ec3236e230c12193d10f4a125a72cc2431cb2419482f81cf26e2416272cd1b70b7a429272bc6c70152428a72ac40b246125fe05486c7092a25fc73e860529c60fb400880070aee4e6c72a8e5b1cb2426c20a906f210d395620b841f0aee421472b8e5520df0f641ed84d120db1774d334e7da11e107c846497f910602a436386c3092a1a944bf90912ba240ea4bfc97f2ba240f24bfd061211e40d402885bd1cfa46da441c0a9092a4d3c84986cb0d861b1c05486a5214617ac205888320da16f430c88c327a225fc83596e509c2014ca2494bf025641bc827904305a201a49bd497fa0d204bc8354883892a1b0c36380a90d4a428c20585eb076a01c4236867b110616f430c88c327a25b943d281cf236668b4816861f26e240ca441d1b320751e9630c88c312fe30c456987a5088e159ccb68883100a21e442681ef08ae1294a2152318812426a910c30930ed48662e083fd283147ae2f6861aa38f0a6439951b78bda534a8dac37b069a0e6ca688852a35f0e1c9da8687102e637a8d4c33d3299469e24988c89f5f0dec9d748cf86ba195cb8a48c98ab65d6a435c36d0ada596a434c2f73261219e1c787d690cb04149dc82f11489208601585c707991b8614d95528cbf197c410900a89f716342a9448d89f6240a140c0fb091a0a04023803d0903120480e812d1f5d1206097812922890a0624680070bfa0fdc1409361079f0f3c9369251081a49d2140c48d0dc200dc0c485fd07ee18cc36986cd007607f43c5878f00720aa426d800701f62194240886710d20a04141914a90d32dd45a081cf2555219e90091f107f647aa432c5fd26c11b862fe83f7091a001c32f86e126c22086928841524e91b8680595991f3912360c480fb05221b841fb8821091a4072410c3f7031203ec14886e1025e46dc07d47e3824e3f12370c3f707b6197a35ad0a10176480232fc65f203a0ffc92f465f87f610247ff448380b2082ca1c93d904a50f3e1e7925f07f24a2a1e7c3e108020f3a240d1af23690a461fb808081f71e3c91c80fb09020fdc32f829109063fc2148c3f70521197e91c8007007a3fc420d840924624dac912429188124894a57829089031e3c07d848129fa3fc2240c78f24720a4407d878f0902489421394ae8b931d5c08844818f1e0b7c8e3878f24721204439849709c24394031812b281644c2240c48121c9164e0f595668903018c415812b289a44c408dc2af26a103ee3c7923901f63fc408d91e3017641fc8728087024a4c148bc411b8f1e48e407d8ff102360a46092917882371e3c08d923101f6062414883f508750a462fe94af244a18cc36484612489046e0c485fd0da618cc3c7921924721e2c92480fb1fe2540c43093d1090261a40c487730856489408d8497238e049416f917882373fc402986d32a06219c46d88610d3e17247888f130bfa1384272917905be471c2fc8593234e197c0228199032e09fc14f829103ba1c141a486e105ba1dc41ca811b21c9197e7f88597825644c22c9d5732a46067a07dc4810f161e3c91c9869243249240c485fd01f6478c2c99231086e55aa2c9c59309c24e4c91284e522f24e2c87245938b920fc49128593079221849e88497238e0b7c02f9179292604848984593889a113c921952520fd125e2fc93e881f71e3c07d907f092e02fc91840fb8f1e125c91884810f16486491c80370b26490c924970f234e00d4a1a886b0fc6218434f85fd2ad2471c2cb924508c250e49128055272613fc07d45978c7e1b0470293ed3239164e3c78497246212043c592492432172491c98690ee61ad422683c910ca219c46488db0b26197c2cb870504fe2084ca291a690431e2c3c7923930d2486424095730b27071c0e795df234d125e240878f0f16492490c85c9031217f421b86330d9a1b1c92192450a3e125c83f451f88a600bc43488ce892f00dc241d4d721c912063c79219247217f41fb851e879f49641fd926c81f7466c8bc80fb22ad062624b807e81f700d4ad2407f8ba601fc92f807f203a1e3c31580fb00fe) (ReplayFast.packedGroup 6 0x5243d48bc30ac21eac5e2895705222ea41f087af0f5a151419d83410a9605dc21c85d52b5616e430086250bfa0b8c5e08501170e1be45dd838311f50b06754970f1c8505c6d2b85b882930a447aa85f50bd60524ae28ddf0ee605c430f93c3299a230c70693d1007617ac756417182923d54ae28e9f02e2048475b417182923d54ae28e9f2af204ac70f41498bea17ac7aa817107c20a440a48dcf2146186c46193d1297e3adc53095790582387a530c54b0a7a13541488a611755373e7aa854b0a7a13542fa85eb02e20f84148861f1d323b045d5843f00760f246e788d70f02230ca6693d11d5b52fca2d8e949b9f17ac756885f10c24f446e74ec1897612f471a83c91d593a662fa8f550c3e17ac1488e9909763c3471a87872af24f0c76088c327a252fa74cc5f51eaa152c29e84d502e20f841488bab087e55e41f085450a96140c5e384e51d6a1e1c3ce8bcc9bbf177c9f64dd98bbe571414d98c50e61373ea5f945b1d8129d62a785450a7a152c81d8a749a631eb43d5860b05a21da2380cbb517561bfc5b843c980760a64c1880f88007170437187750c2a231499b88d9213a0f341e48701000638c253acf492aca4f62530d579087d25365db849517c51de676d873506760d0478382e3056a2e3a37ac0452b5117d60b88f5e85b740ec7b342138eea3dc20b8ceef042617541f082910f5e1eb42a2833b0a7a1eac1a0854b02ee05c437a87350a0225349f684d505b63c647a685f51d4e56ac782877917da2f5c4b587430b722e4430082e28beb17d402987ab097e491c43093d107ca2f4439d8bcc85b73bbc0b886f5042625342a283e10a961cd428084e305b621bc99b8a7514c2540c0958eff2b563a7a530c2130dea15141f08eef0a961cd42808171129a17549f684e314ea0b6c437933705223c847868a612b5612f47564a758efe2f5a530c8212716373a4a6c54507c2152c39a85010baa1ebc3d6853d02ee18b431285b927d6007400799451a6225347758ef109c6298425e84bb1d32571477c494d929a0c24199833b1bb11bd60b88eef042617543d787ad06660cec29e81770dea18b431285b927d6007400799451a6229d47758f230f1e37661d8894c94eb0ccc19d8a750f161e3c1d8894d1de25bac77c4a79825e3bc24a6c96704a2253253acf4f14ea06c4182812f1e1d29d677d83450676259c82f8249046a251237ac2910dea0f843d685450f56152c79185fd26de424476946f58a9614f42ea93ed09aa05c41f082910f5e0d143d683330a8a0cec3d581771ee617f43b4876726de16e431896c70d8e0b4c11a83b10dea5bac8488ee08deb68647784171842617541da853d0f52152c81d86d314ea23bc318983d0bca17f492493ed09aa373c31e8ddf27f229e47918f6f1e9e3b8c25d950302e2375c6ec86f510c14fe62e385c51e4129e631e854507c2152c2fe85010bca1eac7aa83b509c60b6c6f48ded14f221c439b85989b9f152c29e84d50a8a0f842808f631e3a3d246e792ac9bbf152c29e85d527da1354109903b0da623bc31885fd24921794c1e83b50c7a377c7908f191da63c8c2e2817105b61b8cb1b4ddf9eaa3dc43d487ab097619f46d586551bbd4fb63d687a92b8a6314394524985223c7c7a58f611ed600ac2e382db10de4cdca1a957b1d573da4ae28eaa94eb1b4c81d8eef0baa1ebc3d6853d02ee18942dc93eb003a003cca28d3112ce29d433e924912ae1ea432a8970a4931ebc3d5924894eb1ea43d58a5d156629d432a8f1d1e9212f425d93e99d5257147b153d988a65d829e5cf291eaa51447b84eefa7963bbc369849a9ddf175477782910f5e0d143d6833b02ee25442dc8efd0c0208d49d78ee6a79717547778f6ca75f082c5ae4213842638ea6e7c4bb0eee138c6e7502d8c4a16e2148c3f705224dc4816538b8f5e1ea4366866ea05b4e2c81653958d9a18ca9c5d38b07ee4e523bec7730efa1dd477f90931e414e569b88f28a7174dec20b938b00ce0184705538ba6f6105c1fb95871c754dee7af934982ee175484352e58d961a6295fce6123c23a22431cee91df21e0c2c88ef110c62312955c7af0f561a9435386991ded492634c8f60a48b00aca9446518f5e1eb41de9a328007194400188bca4871eb43d592318c161d9a76eced9077a105c3d7854f068e151429e817724623b8c9e985db0bbe3b7477086b32a061e04aa05231882e170401587ad0f5217a43bd96df299a231474b933705324274a1a84b533da3b82849c7ad0f52424a8d9c7812785428e79087811e3142762e0841728c13cc679787751e61426e2e087ad0f520a6c2ef8731269212d43b983cd265247aa849c29b269142463d687ab0ece1da427082af2111423e9ce95d4a11b1cec7b95089a85e125a843c7af0f5a0ef4cad5085808207aca00503b8da240ea840c7af0a9e0d1c2a2853d1e463c5c1de93d2a0df102c097882500c639fa833c12f02523a9a832c0631049418e0968e0ca0c31e1c7964e758816014446193d107ca1384a2c8e74a0bf1eacc55505d91ae3c1282cc453079540ee3d787a903da6422816d02d1c563cb41ff8f18a05b40b470f84091e2d40b61fd84151c453e2617a8d6e9cfb3c4c3be8f729cb31dec3c38f0e9cab1ebc3d58e549caf3b5c02c8f2a9cab18143514ad38f5e1eb40bb83bb0bc216e24bfc5c50976))))) (q (q (q (ReplayFast.packedGroup 6 0x16442facf4b025e3c2a2c8c7af0f5618149724213877a000c7a1802f05221ebc3d681770bea17942f685e90b72177c37086b30b224cdc1098f051db23d3c09182df1d79164614888c50f4a164491a82df0e663c140918ebc8e671e043c38f0c8dc300ac95588628beb184401785bd052217d499b88c50c32510435992ab0c1247722fac3bd05221ebc3d6817704263d2c30285b90bbe4f2a109d503025e2982001cf43000625ac10985f51c3229e477445f59e86000c10986e112d6179c01786a71c7617d499b8733005e16f40a4829102ee298430c88c30d3e29d479085df0ca24204a348ed294eb0a44015971b025e3d342ef8a7494c33bfc7828f0d10be571474e47339e8600bc4b58e3b0bea0a4439945f58bce1a9c2de82912afd084e370896b0bce00bc35385bd0522084c46288c3266e1a7c77e8dd90326298470f8e350bea491c7038e0d03d6471a530c02f266e376414887330b7a3b845308205296537663d687a91bb129867908e890bea019ca018e608e674cdc37993ca842700bc2de82910c2a1dcc849802f0522084c39987811ee634c47618ed88e673dbc7618d311dc1084e3b9909304251b862f3802f0d4e16f40a482911e2e3bb453086e1266e231476186151daa1dcc69890931e611b8614885f51ca207ac37087331e5e0a649238ea094c3179c35385bd05220ccc1a09431118a4cdc2fa8e5103d602a456c873292d705240c78f3492bb4cdc3c088c529d1208601d94d71cf1000e7a182db031e000a28fc0612ab1000e7a182db0bce00bc35385bd0522000c70f861911861a7c28f8ed303263bfc0978f188a3f082ca5941938a8a152c306949900da52f416885052689000e7a182db005e1a9c2de864d0522147c41081931c0e1b8471a8003266e2314a5c40038766179c1488e2b097650d400180011c6e4bbc99a8e1483270a442de851f047e179c353864d2972231499b81930dc225747448067257d25761489535248e3a9c1748e7e83270a441a2833303fe5b2c73092471c860a640c9482192ba0a4430894b9118a4cdc7a185e7005e1a9c33d853d0a962084a218e0d2b8a135411f864d0dae2f2a4aec2912972231499b895d1c56217c25d8e0d2b8a38d24aecf13110704bc7aa42db82923cd2017c1491e6a4d240178f572e1e40ec72d8ef30176063c717402f877a1ebc3d68177005e18142dc85db1ecd00be16d802e832f50d499491b2831f10b4c26402f9106063c77e802f1ec25c3caee8e5f017638ca017c2910bce1abca5c88c5266e254c0cb802b005e38c4a428e5c832f254c148895d032e177c7b194351e91257601d895c910705241488345067605dc78e8f1f1dd6176c32890811da608d43be820b255e2d74028842d1c3d063e1de82910f5e153c1a385450a7a05dc0c78efd110652e4b8785db1cbe19449e9802f1dbe1e947b5909b2e663da20c7cefd118a4cdc148818f1ec25c3c72f802f1e96217ca1a8eaa831f231499b82910bce1abc0c78bb1085a1c044aecf491c62217ca9a93e8831f1abc2f383bd0f5e0d142a787ad068e0ccc2a2853d02ee063c30493d32caa177c0ff8f63290a38c4a9a8f48831f230c34f895d077a0d143d683330a8a0cec2a581771c421834a4c806d0ca259540c7934503fe5874086850492bb0d1419d823505223b9c10594b316ba10b471d49538f5e1ea4d0947dda10a3a0a3a0c7af068a0cec3d58699016e181c11947018f5e1ea4cc843cb9cb602fc77943c98f5e1ea42ed81ed0ced0f1e01d88e682930524794417182e2259c8168be482e318b4311896b0b7105261da82910f5e1eb43d487ab02ee0f1c01981710b8e05242ea8701089a2ea45e1895712a62f141e585b910c2179431285fb0bfa188c5e08bbf0d52193c7b587370fb905260b883c7006603640a482910a7a1ea42a583c90bbe13743a085eb12ba3cfc25f8bcf17721954a21495daa524ca453047419e7a3d6c22684bf17710f260b885c7078e00cc0a483b505221ebc3d687a90f5605dc1e4895d1e7a11345e1895712a62f141e58bbf0c9e16e443086a90bca1a7c7ac87dd27c6180c76d8f5d0e8251324aec3c902e21c0422686b1177d0f260b8864d078e00cc0a482910d4a3d7c1e495650dbd0f262e385eb0c32231499b95290bea394a0b8c1491e860f1c06c814907c20a443d787ad02ee63141e485df1bbe1dcc71f8e99097a2eac4ae81709d331ebc3d687a91e923d1c33786210c5a25442dc4e3f8a9e151429e854b0bd653349df8dcf9e925c3cbb043c9878e0364c62814907c20a441e4861108722eac25e84bf1e990f261e380d9318a05241f082911b9e23ec25f8bab12ba10e41e487af0f5a1ea40bb970f0bb6396c2dc86230cdd373e06c83330a7a025422781551772037c56043c78a7a152c75795c509aa0f1a530c5eb0d6250c247dcf632e1e39821e3c3c70e0305247a145f5805e41621e3ceaf2b8a17d4226844f078e0f24b878e66879317543d787ad02ee3d8c1e485b90bf611847b043c992ba12ec7a443c7889e1134ae2829107921c045d583c7010223ec7268e611cb61e0c9e6921891f75c3c7848e310246512c75f4701808a05241f0843d0e0260c407a4701889e011403c805b029638fa30fd4891cb90f26ae2814907c20a443d486f50532176c7b183c90e0117d62fa8bb887930f2421e45f59d5e) (ReplayFast.packedGroup 6 0x124ae2819284271d4c2804193a0ce418a0c7c4e51d8d03a67aa800125d2012414d95c51d3a03a40c2ce71000103a60958e1a81073c4c3c38f5e8093000402485e10dea14f42a5805389b25702024c0012b82000456985e525d209fc14884b5079210cc21884250092386c7838f051e1a3c043c085bf00a6064c787860b1da2417446193d11cea52fc75a404980020f24212843108660ccc9748341054e03a456982910106182c0248185031e38d47158e231c2a16fc0938e1120ca382a0c2c7830309063e305812f02463d347968ed91d7a16fc83741858e663d32041c00107921094218843325d215142a593850a02012473e8bd7110638dc71584e31c4501267a3812f1c5d00be041818f0c220b0400092e90f5600bc1e58049068e1daa0a4cb9905ea2e1a024c08300022b4c1e5860b0eaa18240a480490c3d00be0008ad30796180c3048083031e05240178213030a3c042308f0a830b1e1c83081851e95084e0008ad307961d4c10943cb831e020c7aa8e59058200049748611270a084e23685450a7a2f042c7847117bd020e16081490002178429e854b0106084a1e3c42929e50b06ae0800083271b8ca2493f10e09063e0a4802f0002063c21a8f572e1e5c4c1e5418f8102052601780010292164cb898e31017a39720a4c14901823bf20a4c02f1c623864b8780bf1c0d00be0a48e3b031e0f1c73c802f0002064c1e387410d4a2b4c3018607058217941488e6f1d163a0402c85bd0c32230c9e894491cfd17d67378e6d05723a2a017c02f078e17d2017c0010c2a10a4024802e8c2b613441042c18002052456993490bf653f416045f588c23a1a0c9c14900022b4c9b88193086a4d242fd82c19c461184719419388da151429e858f00024ba4ae082c103260d1e38f879c83270004ae085f505820d1c56981930006180c30a92b31be517d6000834708da4dc4024844129be11b4000864d15a617d430186d48c3f151419d87ab0682152ca2d82e10a061daa2fac00108da570416083470b264ba4148854f0a8a14f42a593850b1e18542fa84511ca23924731976127de393230ace7d1ebd17d623e8db8868f0004ae0859326e2052497485e107761ebc2a783470a8a14f40bb93d3085238ac1608e071c5e4e142288e5917810526326846d00022b4c2f083bb05221ebc2a783470a8a14f40bb807102921a942fa93710b26188cae08441058219449e980bd1cb6392473193251c9917d6236800115a617d49a486050db117d60008ad3052217d42fd86010c460d1419d82350f562d745db80c10d0e3bda2fac00100e211b416dc44126e10526038846d00022b4c9b895c105820b6c35485f5088218140a445f58bf617d216dc00108da5704160937105b62b4c2f083bb02ee18549a485fb0005185603887af0a9e0d1c2a2853d088219449e987791eb90b6e23685450a7a163c16d43c9a6e2000216dc6b108fa2f72160c0010bc2012429e854b2b2d084e37a84d883271ac47af41498d621aa47ac40039eda118479a400185b605249a4800100e2000c2368443269d05260a482db2692000400182910326084c35885bd05823bac76980510dc24bbc1028e551e3d0b0600181490522000416d93490326084c3589245266e23147618ecf1dba1e92109c0c11de5064e16d93491ebe052400182130326114472790851ced084e14880010292000c3589245266e23147618ee682930004001819302923c742278e5d01821f7477a414983260b6c9a483bd0002000c14887ad02ee5c3c2ed83c90e02254cb2a86510c0a05242278e5b1cbe392c72485c12e3d05260bb82db0bb619441e49349000205241488f1b058242047758ed30efa01449574193800201c416d9349000611b42218291175100060a4800126923cd2000c00105b500be4738e788003000c0178193000238c470f970f0e02185470386a50bce52c2000c06100020b0430a861f00020b0430a8f4902ee1eb43d783bd1ec218142dc85df1ec612ec1098003089e2ee230ac3bd00061ebc3d681772e1e176c38085b90d4a179430294b11cbd0b061de87af0f5a05dc78e8f1f0bb618142dc40018006000478e970f0792393c05f8eea8003179c00186ad052217044318615118a4cdca15895d10be000447d95c5058125762a785450a7a152c6e740018522179c00186ad0b82218c30a88c5266e50ac0308177286a000430f970f0bb60f243288e4b2e5a3922431c3bd0f5a05dc3b98ddf10c61e043bd8f631ede1c044a986092ca9218e1de87af0a9e0d1c2a2853d02ee3d247a685db0eea4f4c7a742138a7a152cc6295c509a9064e01783bd00061ebc1a287ad067605dc7ab8f1b2e1e176c1e48e5b0ca216e4779844f1db618147ac823504162d7a017c18f005e19341de800308da0a443d787ad02ee38bc7198e1f0d62181422685b90bbe38d40c982132a2a231499b897f1c55084e71785ed1c2a01b49e386df177d064e3c08e2a805f000c354818f1c5e387c2f381931c3200bca588e06805f000c70f82912aca177c71a802f1c55064e001818f1c3e1134354867b0c9a11b411f86d9177d063e030955e805f25744bf400385b64dec7948f430006052479a818f1c75000e16d80031e8600bc2de82131eda1ebc3d586050d461a642c882050d4a064c14886e11dba3b3a370c051236d084e0018f430426)) (q (ReplayFast.packedGroup 6 0x124c6bf48fb877a0eec47d96a107fa102c7fa48fb877a0eec92588fb24cd04dec5b80df026d2b4e43d88b292a314640839832928b0e5ca8c45b7872a2b4a2d9d3ad073d05c623e951902e2096c12c894512823f3c4ab4171802e00740588e330d4a15fc007807902ca38442db85af0b4216cc4a28971276a156c96788af0b0614a4295895102e25b82719c38f0d265d0c569823728c60cbcc644a578ab6156452b4e2f81c22192715ce1102c9388e40785829c3f14acd354e1b8a3269aa70cc3090761254e18189529c2b0374099491f8aba156448f49679c22598c2d785a10ce6385400b801d015e258c4a2895712ce121c12499f49c2b0dcc2d485a1077a008400b800f07764db41d48079312603e4b6e86310cbe10fc4a84e11acc6005c007865f00f225441de83bb08761b34b704e0d800255c23e0c3710cd61f02705c3712c31381ed1d8107148937ce17d839e9bbf090441cc1b710713766239965e9b9f19acb3d4ad38d2608e2141d0452086410414181cf0f752ae696296d2953b0dcc0aa4a818606554253cc3532fe9292e1b08a4a94df09a417996428ff30d4c3fc4a6989d6463a525c27306060a9a51bc35330a528ce139830312730e2c170491b8c5a1b7a483c91b143a02744c04863b2da4cf44014821872661fa1e7c4890b0d0efe1e78821077e218c00b96d10f52241a431c5af0b520efc30f86990cbe218c3a08a2d146e287433e847321f524beb42816289d3111c23a84e88c3f15b425fc5790b1d0efe00783bf0c3e007432f892f146615e42c780a50b5e1684337856b00420eec25f893914ae29bc23f80992106425425e80f5208d12fe52584bf123d292e23f93fc94671eac00b96d1120d24be1df861f0cbe2a7425f892e8c3f04e42b7861e944b0954996459394ba22d44c743bf8b5e16a434c865f077e164c5128a370cfa29a2512c3bf0e81164e1df8017003a292c058847521fd0efe2d785a10cde16342c5846d0b5e16a434c8017001e164c4838139264e3d949fa83bf149624bc04c8e3c8b27005c00e80b11d210f3e1e788631d1a218c7488906879f197c1de8021002e28cc1e7858f0aee28940898107230e164c8c64a758aee1402519c65f0af2163c1e7c56d0ade28cc1e7891a94d30ef4949859324f92996398879c877f007400b80b1077e0f045328e8514b9299632a8ab3088e19f4530c3892c1128f62bb850294530e349eb4a218ada27262bb858e90c7005c00e80b08cbf218c32f497fb42a102420f8415249d25ae2bd855292bb0fec2038ff892a70d84c64465f87760ef432f4907877e0f0448345bd870268d22c9ca3708c24b2a1e7c5bd2696164c1de8953079e3d441fd8f3292a7164c1de8f5507f63cd21e7c3bd077e0eec1e083cf120f16342c585528b270ef41dd859308da0f3a47dc41730f1236620683fb2001218e1fb87328f4b4c64b6447778fba5f72399c017001e01ea36cc385234d194612b95848c2b0d8491045bd8db212fc3288a65120e1cca25fc6150ca21e943bb813f001e007405284bf11b216f443148d98b1a4a2a25fc00f027e007405287a511b212fc2de8811214223ec7a8861f30b2297247dc7a508a6620c75848d9801e04fc00e8615014a19443bb8863947a218c04c84952131218ec968a6890430ef400b800f0776125403c843a8ca3194436c873304fe04fc0108017001e0eec00e8a412fba203447c88bb0de603cc26d46d98db21e9441088b1100a4b74ba884531d6120863bb85690b0d1b663bb85690b0e1e941dd88b1097e1b6451e47a58eee164c1af85690042005c00783bb003a1e9436c88b10b0e290422397450fbb0264af847a58f4a1ddc2c9835f0ad2299451e86190b0d1e963bb85930ad2241c3998587347e22c22c9c7a50b1a164a3d2c3bb24b11e0e06c941e8efb21ec22a47778eee18523bcc37d073d1dde236874187760ef421d8017001e01e2399c1ab13911c06295851915011b86238847b14951b6640292dd2f2e507a30ac6d9145215a4370858706be0eec458880525ba507c45d80d90de6136c30a46e18db228a42388a1c897f201496e941f097e22ea328c3bb078215ac32886e109ad1b6636c8a1c8dc31bcc06c98068db30d7c09f800f0776007404c9745014a203447c88bb0de61944510908b0b7a4282328c3bb078269d230fc7ab0af24bda30cd79311611856c5b8a208b7b12ec25e98068b270eec7928f290b164bda29ec0372fa110d62f484130b821deca9b42c9859253621e5c59b0b4a19ca1e4c0e101ba2b0a16dcb7501be2ae2160c5c30c310a467eb8fd483275ed4a9e8154830b56c40b540e989ae58ec26c4053a672598c2b68166809300d41e6402f8ada657a000c001005e12d4ae0402f809200bc0298f031e720004569854506760d042a580e91e7a4d242fe86010a020b8c093812d1d7204bc75197391c4d03a6024802f00a63c0c79c80e92b8a04b475140e9809200bc0298f0300022b4c2f282911e7e541401780490522000456992e904fe3ce40748f3f0b7e0ccc0298341054e184478188c5118623649e887050dc63d04304860b1e563b5c72b81270342125c75c82af09c25ce416d405380024ba42f0853d0a960a6c37a805281d300bc0248f3900022b4c97481851e060a6c79f87810eee03a20c2c77f0f0e03a67a085fd1e7901260c280e91eaa) (q (ReplayFast.packedGroup 6 0x1ebc3d685450f52152c2fd894f176a50b42dc8f710b76174c794957d1d5e012443784971dce1fc4a7a850b00fe34c2024c035266e207402486ff030d063e08d8f350a8a152c7aa84070efe046c79a8f55080e220c3d588251a623b9c848859b03421dac15782d3031e42220d0c11b1e6a06847b68f55080e000476685eb0a8a152c2708503092e4e8416080291c75209620385eb00023b342e187730f1a186c7b888c5118620749e89731297e3abc7638e91019a0b4c0318825022e3b9c27088512dca38ea0d0c11b1e6a3d5420385eb11061eb42a287ab0a960684773860710da4dbc16888510f1a1dc471d8f7109c25b94a1d88d690db046c79a8f55080e15142a5877f9ee614042718bac8343101c0008ecd0b8601640d08f732dbe50eca2441a180b2000476684070bd6170c30190910ee647ac0d088c3055e4f444b142c180023b343d787a910de21c440e88c7116e0b040e386a50d4e19c47b3411b9eaa259c7b9854506760d042a5811b1e521dfc763850509ce4ec477382eb0572347420984151ebe4e4c71d477f8236259c7b9877f2b4e3d7a3bfc0011d9a3ca42e6803511061eb43d485e90ef6104c0cb94cd27863dc475788c5053a033499b886d009200fc25a99dd1229046e4b389810c1a17fc7af877f0236107c71d8995807a4f3a08dc967130218342ff877f00d63b9c08d89951c751dfe7b98f5f0ef63b9c2a2833b0682152c763850505d6139c15c8d3502421dfc3c9411b80023b347b98f5f0b865b7c461869f0bd2014409594c502363aba4cac06b294d2606a108e9092cf18244b394e71c75259ea578ec7024a3d523bfc81b1d5d020e78987730106259c7b9877f1ea9020e0418f5491073c4c04088831c75259e3d687ab3135258e30187ad0f564c543b884e107ca101c1408f5e927b166c3b349159e523d9c0008ecd068a0ccc733820103a66282483d6872c36338a434c2fb1c7d050e06f81428ef35e9c96899ca8e8301349764701867a0cbc15143c987920bfc17d8ba287932dbc1808b7c85b70f2416d46e18dc22f2428c8bc68dc3148c2898bd28d7f003c2ed96e28cbf002ca1345a186a221a21e0c2732bc1003e0078914877f094435f400f8afe003c0b54171aa2e22c2059c34d1be500862bc87d2803b0d443bc401787261f62007c3bf12c6005c0b886e100420f04007849d0165003e00e800e87830efc4b18aad14a20ef62ac991680430efc4b1801713d629442ac83bc803b09542d040179cb60ef41df89630ab6155409c8773001e008400b801d08fa02c422f83c10f564bdc2bd87010b1222bc967896713610f061df896308fa14ac3a08588877b003c1df89630042005c00e847d0162161c22f88af259e197c2c388af259e0ef41e0815d33fa0e141c080ff132a5b3c4d1857b2e31164e1c5859291f70c0c9c045af871e39522d4c38d04aa4c7a2d0c00f06c665bc01085a9071a06ecbea41718b4216bc1df896302e201f43a0c8af259e197e0078021002e0074058845f30b24ed44da45af877e295c4b145a1877e38aa007c3bf001e05922c9c3032b41003e32f83bf12c6003c24e81710b5e168433b8a5708da161c45788b1259e201496e98590b251cce1c4975c8cbf003c1df8e11093918d6316879a891f1e8c1c498e087770e3c3ea428b871222e2055c55b00fb11f42c3400f877e258c3a0848f0e820ef400b800f07760a2c055926924ae01f480883ff0c6902ae3a085af0b4219cc33b8e110cbe003c00e80ab120e426231aca1d1302003c00e80a7212d0a2e3a080210c9a0a2c36a873314050a2e3a085a90b4218cc3268741077e258c2d485a1077a003c1e0801d0c6a029c47d8e1134da59eccdf878b0a6e0a2c49e4a039302287432c8a2c8167007400b80b321fd263e45987f7018925c62238957870e1a1cb0449418fca1ee248fc3451cc100860108915877e258a47dc95712e219744a0461986fa0c043ff40218cf623ec23e898f123e687c33d88fb08fa00844c7891f140624548ff8587062a18624c7ca5d131e295a52ec67b11f611f4d18493d8cbe241c84a40219cfe008412c838d127a11f47a1857f2dde23ec0b8867b002e007472880b11c220d9452b98770b0e39d49e48e58931f3844010448f8912123c50e4975af6e68ea47dc02102e22974238893d002e007405890fe8e671ccc47d493d804205c474089748b2729742c9898f15665b24b31893c95030d845404e8180421b0c740846d0cf668c2740ca572cc6247a73fc02102e216bc2d486a29cf301dc7ff8e79201539f612190b49cf30ff480f4e77862a057273ac365027216a400b833d1bea629a738d7af076139b618f831503ad398e12786ba9cc300040fd4e5f820e464272dc3bf02c900862d785a900421a6272cc8af11624b1c96e87cd0b262aca72bc001068a0ccc12a81fa8043005c00e80b10042441a4d8d3b5136139561b383b09ca709545144e51923e68c2010c3bf12c627ac1de83c10e0215ec28083bf12c627ac1de8021002e0f0438085030ec60442727c37b06a24bca726c129223939261a682fb326138fed1d8e3da5a25b4a71ac3611c3127ae2bf816b02e2007400b80b100420e3cb4981131c6a625c9db89ea9c6b0e3c3a8830705ca0cb471a4e378aba0d447d74e358b5e16a43a8941b060e65bc173821f0d3938ce139990c9aff) (ReplayFast.packedGroup 6 0x254379856d0f52005400d83250b1e15dc05885ab05f6038485587912f622492192c2fb01c2025432683750b62006c236858b0896154c251884133760c9478c8a4690835d1c42043258abe0c9478d4925801a005403d82fb01c20d341ba8925073609447548a2a924b0bec070837510ae20044928a2b14320944c17492580ee6192490ca051e32299a48bc00d003658f405340e3928e003400f80f31e3e245c07180dd0f5205ec0be8de7124239040b1836706920e2c1d382b513c5248604c8a3881c70d5c07187a9316e200c967816306ce05ec00a817d003602c40ae8e69348d245e00f800d01e6251c2b687a90b62168c0bd801502fa05dc00d8de71e4a24840708ea50a4a144c48b89250aee02c42c781631cd212541b396850ce60d241d481f89e4b66fc0b14ea58f5205ec0be8ea502c60d9c1a4838b074e0ad44874f1f8ada168c006871709b23c7c26d854107b63c8e24a858e9e4365540ae4f1f8b62168cb6e920d06e219ca30ed1550c3a46aa78dc4472b5d3c6612898349e1b5a6401781629d771c5c97042b5856a007c00a811131293ace789930c9d3723e43f680b29d2f15eccc442b5803e005408882b49d2b0bc417a89b8856b007c0068f1901e63a4c0bc817b02fa3a6c74a834906ea0bc417a89b9071a0e3c4c889d5020a4ee488a8817056a0ea4482911704161f3a74ace9705663a5274dc11f025a4642749c00d002a007c09c8f1901e63c340888e9b020a3acc749812d1d753a6e00f80151e1a044400681391e3203cc48789b701ba3a6c74981271d493c3619c8179002a007c0be8f0c9e33003400f817d02ee0a94151871f01e93c5e09c87a906e64c32787c98712f21bec4c44eff82723bfa786c2e11e17670c1714f0993a20bec5084f0793761bfc51c4f0386560b8277fc38b06ca4c3277dc93f012e242277cc269330d3bde3a687471346483277ac2ef33bd14ee330853b0fb214dc2a19339065e192a29dc32b066e4ce429d864a899f1d6c2674ef38ebe3aaa11cc391037608e409c836f069209e413d86bf013e0284011447388e6587a778c6930fb53bbe2ff94ba9ddb6024d1b8f97017640da56fc09b01322b7a4bfc97f1f7645c4094911a92ff25fc7d28123225925fe08f811d1fcd257611c8a51046523664bf9a4d11b225747f94eeb8022001c0524e459c8a056a774c2732cad3b8e2b380990ffd3b863d0856110993b7e1bd82452fee4ed2431c8632e893b7623c83e308d13b6e12280c69db3111c23a87f710f61fa4062845708ca01c41e183e1087d3b5e1bd92d301653b5696893b4873b09041ce4ed3b0b2203c03e4ed18a321612767d65d10213b2e74087d69d9319ec9d54ec38ebe1d642dc4ec18a325d9275fc3532c920e823f2c5570fca5942262c4c50d425d7275ec3490dd21f0a35fc1bb04664c2c35f81f890cf15e44334eb989b25b9c26a4eb78496635a756d2cf256d2b4e56984549d5715ec3e94ea980ee14947d34db78aea598cb4c8e831b6d3a862b685770b1e483438b9a672c06589402397169d3f0dec522ca4502b53a769ce95c89d3315e42b687d71d021f62745d61527693a1e08393908d43224440941f58052014435094c483cb07940fa83489d0b101c3bd94f72891280e2d2830504e6169c2cd8a029d070dc4b7899e5267219942dc4e818c064ce431f80fc9cff1d44bb84e7580ce0fba733c63f0c0a16e2464c8c9062a5c52730c62d0f251f56b6e920d065a0cac90287d50d1e268a72ec5570b09396e22384750f4d39662bb94ea842715dc25482129cab61142c14e518b9e4e523b6c76d2a421d9a725c0432f6a0f7c2ee87c681171904045844a801f003ccfd4e3f801e5ef2715c00f2cb11e5600787949c23003cbff4df3801e5172698c00f33652f1e007990489fb003c27e4ab3801e5512556c00f2fe1297600798408eb7003c3ad4a57801e51ca528c00f2dc528b6007973c943b003cb2a4a03801e5e224f5c00f2efd26d600797849363003cb6149a3801e5ac24c0c00f2d5d259e007934c92c7003cb1a4509801e14224a0c00f27c5245600793b28f8b003c3e240fd801e03f22dcc00f0b71008e00780228c3717b402885c30052186ca6282f905e2558c8f5461b8bda170c01488270d3e2074461818705fe186a441c1f3280121b69b085a50895209636794168fe315ec3a787d28eff0c149c045bb8ab6250224bc03d07b10b063d787a90b9e19ba0e9c2f53305063e000818f1d92392c0e98ef4834315a43ff419f850e390a0c7c001033e063c765419f839e073472e418f83a2391a08dc11b196219f465b411b8d0e1a046f640498092063c7af811b1e6a067c7aa840929fa38ea0cfcf2907f63d5203fc7ad0f5617f43b34049831e3d7c08d8f3511061eac03f84e1033e01247739243176e42345d9419f8f1e3dcc2718f548093003c0c78f5f033e3db42fd807f09c2046c79a888300023b343d787ad0f521eac4a78bb5176e50b42dc8f710b76174c7948049104e513415787430ee23dca0cfc18f1ebe046c3d5867b176e067c001867d1e861b4c5d8419f8cf6066c1a2833b1dfa08d49d7407f831e3d7c08d8f3511062eb403f8f6d0be20684439882b05823b9c02c819f0f561a1c5db42c18a8a152c3f885028343125c1f28ee700ae1fc4763407f801e2eb40c78f5f02363cd444180011d9a)))) (q (q (ReplayFast.packedGroup 6 0x45124e5c5211cb927163498234938314ac4dfc55b0b0926e606c9a66936f025c0a049598a0e12ca498c36b34d109862ba8a9c831f3a544db82fb13b102be0c780af071a250c121893e815f063c1c58261015e0cac0be817706120a9415189590e3224c41c6838f06ea24fc4b9894312da06dc3d1835d020a4ee4158916292b300549a840af9262063c1c6838b071e005400f8959015e262a4acc5b5031e0e3c1c585ab0ed224c41c6837502f2005400f811112b2250c4b4873d020a457c105966892b325a439e810522d1098649f818f071e25cc0c7838d128624c413089469263063c1c5894884c3063c1ba8260815f044408289b3002a006c0578e7c921b26441c5838d1326005400f8111020a0bc41d391788f3f436c10590ca85074f0440142618f4609a4cd48811339507264dc89ba831f0a0c130818f039225642a287a90f56152c3cf85f50ab6243437d8aa92d7667444d5490d939a275429595f30b0a2704bbd88ae8f3f25642d185b505061ea40e4872b1ee1098614181c9031e1ea43d58aaf154a2a3c0cfc52b0515063e3cf895905060724006801b04c20584051818f0c9a26fc2d185b50f521cac0cf8e171219067e0bb8931012e5ea40cf8e4692631ea44988f70937f1ea44e88935012e0374721479f92b2168c2da82830f5207243958f0f1ee1072649f828312b2003c4df83070f3e1ea43d58177128e25b44b9895f12920d642ad826907063b3477e81c9039e212cc7449bf85060ccc1d8495985060ccc70c828306660ec4141830312d225242da87ab0b561da44b9873d1ee50a0e0bd817d05060d9c4ac49b98df629324cfd6d1069125664ac8348926324d437d8930929f103caca41cda346477c0e6907a85070134986836506c20d2c006801f02ee006c05180f31df624244a3896d127e5d442b480dd101a23e41d5828285230a444a74959802a5b42492c17b02fa0d8c490c04d0691243e4e58a970df62a622faca8b138a1bec54740e3860e038a2e4c363001a05ec0bb801b04b6622a192c17902f6005400d9975016208f41c889be856b299c50a4261801a007c0b080f281c705e400a801f02fa0e2c7858938801f251c007826102c2038c15a82ed060e24244b68959124a252215ac5a30b6a038c398801f001a03cc484896d12b20374006801500f21bfc7d6912f025e450a007c01f001a09840b080f301c6172400f8015064a044c0b085f5001e0ebc1d683a912720ad4749890f12424c3406e8ea6801f005400d80b10bea007c192811302c2267ccb7800f06ea0e9c15a890f13ee279c2b49a64933f003400a807b00360eac1b18939014668bc490810505e2267a490c9e70a362772007c5b10b56168c00a85b5001e5b44c62930c8beb007c00a8325022615ac2d885ab02f216d400d80b113720e9c1d583af060e5aec4f887710d46281449096d10bea4c32502c4952f9127c62d885ab0af24eac2c784950d3926e60068015003e044c03c85b102f605f44dc87ab071e15e443393ab0b1e1254b8396bb075a3a4c1a449b9927216ac2da87710c6a26e249cc17902fa24e24dcc5ab02f216d43b889b9137f27ec96689f09373041417891bf133f44640958fb4924327ec4c9988d13e1172600f8015064a044c006801b1382041c05890bd214e04ac03c8f8c864b15ac2bb84a90b92163c4cf84d684c3038c19289210aee28144df89b90ad60982502ca0505f60d344908577064a038c2d18015003e16d49c48a2b0e62163c53d8a711cfe1d3c088879326d6141a53dd9692da528ae49085772712038c502826182c617242c784a9027215dc2d885a302f205ec00a81770036267c51c84d702960534058866f089608042a987ab067665d411e897704c239ca502c9210aee0c9400a8a050ad612a42c785c9133e135c515850526a239fc50a8a3914cf4b345054a398b56005424a936094571cd43a78757142a27641c199ad277117262bb8015003e58942e48e58933f16ac00a93729243007c00a811301c625b44cf89b91382041cd1d92cf102e214c482892114565dd44ea4a2b937239fc51b89b6924326e41a98735145627542bc8e7f0fae26dc1ca8e95124128ae1a9817902fa1de43a196d3132226dc176940c933f267c4a549e38de60a224cfc0e302c625b41ac82fb13c6267c4d4c2510509267e73f857905f626a453d89e72d220414515899e93530bec1bd975d259e214c1cd823f048a26a41ca96ba935308fc73f85790ade26a44bb899306de3bd42c79a170e6a1b0c3e949e386f6038c4b689e306b221a45424325864a058a492c26926450c96192800d003e12d407c80e3124a252c00a801f003625e450c8aaf1cfe04444fb81050162429a515c245236928661bd89e3b2d202ca4bcc37b1d365942492c4b501c62492192c4b501c60c940708925937227441bd8561124a27543bc899113c6272c50c897925a63ada50cc35302f2095c1b79a17259219341c887b9302626da4f1c25123b63afc32a8f06924b26e407189d106a60dec09c87ab0af239fc4db81051d2a24841ca9691261a272c1b79a5f12f124861bd8991048a603a420c56b0b1d0c9606f80e11219038e0718f1706ea5a7cb31969906e604e44a3856d001a005400f80f902c2055404a97b5122e24841928a0b01c221041248997072204444ec81052241210604a9834864b) (q (ReplayFast.packedGroup 6 0x5a044ff494785225f0411f92d6864b0b8c170876302250ade3e481d30649020e09c8291047e020c0c7894b04ba09941d1885b114a3a4c4b989e71375063e1d483ad1d65020e09c8179056e020c0c783ad1dce4c320c7c2b7052208fc006817b002a006c4a5825d04ca3a4c4b987ab0d2638ac4a3818f05fa506c4b44e9392da3a26cb498d69377257ca0a807c856f0a444b6893f06ba08fc1ba83a9129609741d083950722214c4b982b71291020e09c800d02f6005400d8083261a38ac1d6894705f6252a041c049010626ec744895e9377003400a801f02fa006c0b0800f04ca01e44dd97ab0c5a1254b7e4e898f5625cc148896d127e0d74a0a88cf12ca11f4744461b80920fdc00680151ebe01e430d8e3a9d1308fcd128587129622bc12c92cf276a250a467c493119d020e02483f70f5616ac0bc85b502fa25a404182e305c21d9c27f90911e6939ce09c8365121539be49f8efb0cae429272ec17b02ee0dbc1004e47a93247ba70cd639035a1f4a70bc6dd0c7e1b7a704c2792cfd37d62b88717241a199c33087c30f260cb431093f30b71379e0c49934978f1594223853485031e5c140879c95b3095c98548e58ab61bec47288a695730dccd1041178016001c08b40d7859e0b0c06b4aad8bf61754a564aa5b3a22d7a3eacef70e2e1f52550c35110a621549678805256e04840a249ad860a26b20f2c00103c921a61a688688287158c0a14a9d866a46a24e4c56b13912a5e2b88eba952700e4a2d4a8f86c662b252ec3951de123ee1c588fa922f0cdc48b491f8666247a52cc42d29c9294e0008ecc94830a5c0a680f685630dfc1584a398f5260a2514c3911be927ee30597d293e704e4b4b49ed862e5cfa4efc13b23e927161b799ce93770dac56c49ad87222f1a4d2c335343922ae1a688aa93370e04cd74993827252d24c8c35d2f0524ae1828a5c852b000414a49258702617248bc34515591ed62bd8ec30fad1e7e2bd869b86ce0e3c34d45f58afe05ac8f394150ab266fc5e085f50a562eec45c838907022f149dd8b868d373b2c9d445f588fa67dcb0945b3871e5a4a256c4ad09ad0e662d98584841324941cc87b5052208222e4c79f221d08261b1823f342e19342e48917041226b44c8899b06b215943dc88f7114a05841e789a4841324ac77f823f0b46013448581790b6a0584cc780e30e56082434d85f51d1108261048e6e8d3725540bc869b12e524ae11f804d121605e400a801f02c20444cc78993125627ec4ef89ed070e1a6a495c37f125605e45578a53151e1a6e2ac869a92571934082837f13e6156c0ad881125ba24ac4e289ba93e705e454992eb041642ca4e2c3590f71264e4d6899b13263a4c4d28565125712242de4917847e05ec0bb836303f2006ca3b998f14e20e9c7488916921705ec0be87ab071e0d222e4c90b135a17241248a98921708fc0bd817706c607e404a9a170c9a606448585c9049224aa3dac3990f6a252a4c3c7a933291ed612289428d3708fc244879f23fd0e66492817902f600540bb823f07320d8c51491e103f10e664a58925047e261c17683990522237c1b79a170c9a25b43da88ed0b62168c337869b327e25ca4c3c23f0b62168c14888df06de685c337869b0c9a261c1a9896c93170e541a44987ada629ec42a8a59155e4b742b299b68f6b003400a801f02fa05dc00d87b5336e1bcc2ad8565054a290400781c8924b08fc0579a02922f2494057490d9c122ae234dc17902f62712148c2910f52003400a89f306e21a6c78b930d2de624942e4823f130e0954b948aa512aa242404c8a9c8d37262c4f983710b6216ac0bc8015003e05dc00d8917074e0ea41c6838b313e385ccc7869b28ee29c4088890d0f3e43948cb811f229124361c6890c93170a4448b838f131527ce006801b13e6028c78b8917075202ba4f9c9170522385c1d4898b9e2e05924c3c29112bd25ee1d4816a92ef0d5cba2491782d60a4600a856d1bce3c5c1b98e5d152e58f448b81552d32598ca9e897b072225dccc7898729263bb451c84950d9a0a424c3c39704b925ee54b963d122e39741cb8e1913e625ec4f38977331e0974723497b803e005408889f3072e25ec4fd898b14b2041404d831120a125ee4f9898713e60e5c4ef897b01360c4483f49879c26660c1a78986952f39746f38f171c3239cc1ca83911d362e3c54b8e1315413a6e1c889f306ea3a5612882469d2704144c94e7d8ada163a554c245050926ae54b8aa930d626aa739ce5d072e663c1318943048a436a734c29d061939766f38161129538261c289969bcf237c4a58e091bce38642d585a3002a006c72e863112d202c4cf74e099bce1ea4006817b002a05f47398e6906ce5a1470b9877331e1b441d480791c120d22739cde71cba39a646f894a9cbb0ebc70b49b386fa0de44d94e4786224332721c48b257a608a720c39105d538de36186d1046d3866435800e9c2f05ec0bb836703f202ba55cc997141661ac50a4aa58912124c5234a9d90664ed2545c47b1c6d2a160bc836307523b9c772930c938b0e544e24a7182fa05dc1b482a293e70c044f94a6782f205f43ab82e293731bcc4dc4a4dacf2163a515c17d02ee52824f9c2f513e527c63b1850493cf15e4b4849dd86a65e6c3db49d98ab627561a982fd1572229a4e8d33123c9273680e9191023a) (ReplayFast.packedGroup 6 0x25bc3d083b9147e2a645e3495b871225bc3d08e110ad215944ad891c9b6f0184a44495bb252204c99788a112de1e841c48e110aca256c51f8e2b102e2414b1781611b6e2802715c3b9076a1d0c2794db790d2293c6db89bc92b725bc3d083891c2215844ad48a18aee163c2b785550a7227244b78e2b0f420ee41db88890a6a200c4768819277227949dd88a1124629cc51d835f283e5d44c94812130ae4a2a450c7a107720edc44488032ee624cc29388a09c5715dc4b787a107720edc71588890a6a200c40c93b913ca1d5c28280ff325229ccbb9893a93cb2444bb989e49c5715dc4b787a12d261d3c1ba850501fe38461dc83b70a6a20640ad4df5b47614746f9c813265e28aa4f8d6d310a64b3c1bd8e45277203fc4f889f89ba303bcd334db7adda2782698c3532da533861dc83b70a3a213466bc89714552c4e128801495eb1e841d983b9076e1594444887708aa1954506888b82c2222a557c35130552a6640c815c9117222c545c5690aca2472445c7a107720edc44587e9150b0ed41db8464913b4ef444544ed89da2274d2a4a7181be130a533ca2b113e20641b9892b06ea5d7252bc1611275294e515889f10321cca523c161124d28e61c9892a91430ecc1dc83b70f421be4afb88a094570ee41da810709dd2876379802e942b0ed41db846d08ca221c40c93b494230d849f24a0b829660ec07c4a03af5603bc1b5990f03c60a8a4ffd9270e4a5f824fdc2732b960aaa4fbc1bb065a09e40fd8ad90082008a4f5c099136b4ed41248832901f056440796129313262429889569367582cc428ef88a5f0edc1dc884c89db14bc39d84ec9363111c0ae8811102a21e43fb87e908ae03141ff8464935b0bc417a8cd6935715b43e349a39a0a340c6e886ff1bed265e01f997301e926261c3847d0d0e47fa4c0c559079d20ee0db8243107525f61268a8a92f70c24cdf80f692e7139c271916e92db06ac6704967825a3e824b2c0453289258e0dd823c92bf0cd498740158caa00524aad16f22ee138c8b9494b929603740708b1292972bd406f8cdc92930a1cc278186928f175c320817a801b00346fa47d5801a1f5234dc00d0d351e7e006879e8f6b00343da44cf801a133a4a2c00d1ccd250e0068ec2927f00347404939801a3a0a49ac00d1b6d24ae0068e988473003411c4915801a280a487c00d210d1e560068794921b0034708490b801a37ca484c00d1a61230600689fa8f8b00344d644fd801a13f23adc00d125519c6006875a8c37003451c45b9801a295a2dac00d143916c600689ea8b5700344da45a3801a26c2284c00d13450eb60068980864b00344b342b7801a258a15ac00d26b50a4600685088413003446041c9801a24520bec00d0f8903f600680fc82f700342dc4023801a008a0bcc055289d05de223981082d31a1c41c40af89c647c2051c57726890036148896d001a252c1bd835304124b52006c96d001a05ec0bb80af01460d8c04a81fb0c9a05a4c0c890882d300340578363009a242c4b9816112be25544ff83cf01c764fc45740a3801a05ec0bb9497015d020e3679662803f3b549bf401ba7724b4495840158aca3afa006c0151d26007c00682591295005600f800d010605ec0bc8693072a08f400a801b0161020e1488aaf003e003412c829114220df411f82571312003e96998ee801b0a44006800f155e4b3454c400f801a0a4400f8a99001e020c50887ab072a3a9446f408394225f0496c400f801a0a4400f82551312003c54c849301065aa449a400d82d2038c15a89650522007c2d885a3001a006c12a86710146020e00f8255075e020a0b4c965003e0e543d5800f0afe05f40b48ea504c905f600f82910b62168c006801b1ce6095433880a3814639ba071c945001f007c14885b10b460644071800f075a242c12a86711eca25b449f865712c9003e00f968b044a0e543d58291047e252c2d885a3001a05ec00a801b11be3a947158671001e05f415b81c91e120a1215bc5a30b6a1cac48791108393195c885417d8b4616d43958f0f2221038e0c88291047e038c0be8a151d222aba0c7c35325a905f60c8801f0522038c4b6894b06a60ada071c01f052209540b0890912da24fc4548964803f3a6c00f894312e662344b2401f82fa038c74d8947052208fc0c78325003e07244cb432581c625220e4c23f0522251c74d80e302fa063c00f85b10b56168c2da99e9141616c42d5869d2e99007e00a801f075e0eb44858a8502223c441598ec4831f0dec0c789f725620414bfd418f86f6063c2b29985148d063e1a983a110aa4b7446f8ebf23b619343798e5d029628ac007890f2ce207220bece9b052206444b689430db22592071c0e302fa0592071ce9b128e16ac2d18139064a3a9448683af01c618c4542818f0c36294a486c17d02d50c964bd817d9d3651bc0bc8015003e05f448683930649243649c8e9b12fa058448685b50b4616c42d599e9136626ac18090e492fb16c42d58e9b0b6a168ccf488df12fa243249cce9b128e003c1828a7104c6003c1828015075224e4533940a9d4b04e41b7930c9d37251c12d894b052225b4749c23f1d230d4c96b49ff8ab65f124ddc56b1e45251e2da85a30b6216accf4894712fb0ea41d68e8d1d224c324b4d3b5259e02ae45780aa928f25a44a3897c92d30a444a38a11132e))) (q (ReplayFast.packedGroup 6 0x29dc34d8a949233297c539869b8d1e1fc2242c153125212142ac891c890b054c494848509da249c0a9892907720edc49d857b1232244c34d892d9ea6553a34dc153125215542ad869b126d24661bd8153117224a2440c8810b1124460a9855b0aca290a44fc153113e298c2af8a42913f155c2ac8a3a913711f45244897876e0ee43d0855b109a22c44df431b86362222445c55b13a2229a43ac3b307720edc793954e8fbb054c0b5450f93da0af2276c4ed145513ce1b985751c960984023953d07be176455c44858f46108e1dc83b72a9d10860d5815382a61084211816109e6143c24289271be624ea287c421096a054c4458ebb1d4d121624284210ac60ecc1dc83b70f4622244468a70890b13cc0a98a87020e1212279c42302c213ca242c4210ac6108c1d983b9076a13bc4dc88970f42223c5588a1d0981108e21081530fba281c44589fd0a1e0ecc1dc84231226158c06f84c3111a2254967880d028a0c54bae44238842054c3ee8a07111627f42878df319ae285c5338a128843054c3ee8423140e121450b888b13fa146c515889b113e21d440c975d27720e144ed89991cfe279c50784211419108e242815311160ee41da816109e62a1c51a81070a3613bc44d887508f2108a279c8670e6a05f40a9888b077213cc5418ee7274d13ce0a987a109e6249c2b483b9076e14d440c880d27724ed4b0596a313d226844e189831133095454044f390ce1cd41dc83b5020e13cc276cce1113d12160a987dd11160ee41da848513fa281c1c481070a363b34bae4485871213b424281531116041c0ad8813265e28ac0b08ee489db12140a98a46890b13b424281531116244444c8a5f143e3aec529491182a6222c5178a7f1d4a294a44cd9bf11161ddc2b48a3107123b0a3bbc7a307720edc4b744ed8f461f7444589fd0eee2802242c4850a3a0ed42768898890b12140a98a3e890b159c242851d11331e8c1dc83b5076e1cec44c44858f46054c44587771445054e24281530fba244450b8a4907024eec4ed489d87720ed41db8a4906422272242c1530fba28040a987dd111612144fe49118fba222c0a989fd1402121477c4777890a159c488415382c2286c49689190eee054c77c893a8eef4eec3bb4919925a286c48c81538ace0ecc1dc83b70132115c43f887b101a054cba24919925a286c4458919151601dc4d789371d6614b42928933337e248a4d7c3b307720edc3d085652b5a1152496c475143524461d983b9076e026454c477788ea05f450a891115361ddc496491182fa28544f3891114920e144d749118eee3bf4488477787660edc3bb4efd8702292250dc5771116058450d4efba83e15a4a864a1b9436247403b8eb30a5a14945278a3b0b6612a4cdf8a5b14aa28543d183892ef638444018121283d3be61c48a489517193432a9685126d285654589370ace29524dcc3b9076a285223bd2dd100a507c4dc88ba88430ecc1da861308ee108277bc57728653bc61808d309dcf2a0c28d8a309dcb249c28d89189d9b4e8c2774ecb8e1216c2761c47914913a8670884e72ee938ae75087171d711f763ee888b143611e47154eb387660ed47594ebf87da0fbc2cd800707b537d61ed91b08fbb222c6fa87dc9d4f144c5114df59d4e15e41bd856f1bea163a75dc5250a36297a749d39f2b8669a2741c3ed12063a0a3eec37b1d261f7448c4eb78ad6163c2a08717241a69bcaf184d89d67407492f94f924e93a9e4458ea7146a0df4754c47514913a9e2428e2a9d4b146c2968a7e9d371824a104e9987b20f5c00395889d2712145244e838d1e0082211c3b3076a01dc2114e818ade04e42bb96992cc6175c330894300421a3c28483ad278a022c225955b04c139ce1a882fb2992582a72ec2512f312bd61ca892a94af042445547dd88ea1f7250ac52f112e13ba4f2c87b08b9228640297dc9117222c57a8e7308da1254450817d140228544cc8a49072a0c844958e5d06e6244a450ce7308da222c4508af51bea285c52d83212d0a19344f28a569ce7222c450856d076a187c2c78577150e041c72d8a5a95eb222c57a861f08da38aa737c373125538ae1bd8a488fbb0ecc1db98230ace1f72524c3b5076e292257ac37b1142057440a87e915ea296a6fac3b5076e11b4524d35f02b922861da83b7149211b44504a49911615b4715858f0aee292451f8df3871237ca524c88b0ada163c2bb8e2b071205744098817265e241451f8a3b149228accdf851d149d37cebae85131be529261dc83b5147e280451d81071bea528c2798a4f14921cd40064e678602007272ec3b307720edc2b380991112200c43b982308ae122c5064e2bb0b220543f48af5876a0edc23a8464914311944508886953356b422b49e587720edc2b380992b5d25be29a88a190326162445c8a1092a11b44b789e5149266144458a0093cb228424a846d12de15943d083b9076e2bd44adc53506f62a62450c96f1142256c4f2856b0b1e15e4715856514b538ae450895b12de27942b5858f0af22a1c3d083b9076e14d4670c8192d9d27963d083b9076e38ac4f28a5f124e1584a86977293cb1e841dc83b7020e335c53989230ad233844448e1114d6200c1c08e7f13c9335e1dc83b70a263b8466b4e2b8f4215bc0b0858f0af229cc5438a170ac2041c1bd8e1092b722844ad81070712) (q (ReplayFast.packedGroup 6 0x22c40a3858730ae296a0a9c77702a612a42b8824d0af60eccb6284870f861c3c2638eab1de61212263c93f128a1402243c57b06560cc43ec96bf0f690ece2bd84a90ae21ea43df93390e420cac19887b52d7a1f62126c153115a15c4260813313ae09345558a5b076659ec99c8a1706e20bf4263898c8767130418d864d0766121c551424d826613040a988ad13ae0d5c25a87770f620c6ccdf8a970c365b7450b80d906e20dec28a824d1319054e18d81330aba24b4099813f02a6059c260831b0fce1fb23bbc31b113a226c44e8777063621d418d84c1026615741dc83b7337e1f5429a8819101a227c50b9a3b150d227e38b857102660c6c2ae96dd241a0cac1a5814501b2136c26c85d90a821f5c3ec863f0b711f56099831b0aba0c844a899bf09820c6c0998a87140e5b743ea837114fa25f44c1489d82660c6c2ae892c8eef04cc18d855d125a14ac18d44c189820c6a1d9c133063615741d983b70c9a19ac3bb489786ce1e523ffc57103921efa3eec71f14951df63a896650a821df4a0e941b0d1e1a2c284995d02f51df613d96f48eef263404e96c913ca202230dca7315622a8c906800d0cce1984290c7530e9205ea28bc13307720edc77d44c78ace02741bd87fe890b1eac3ec97210656186c2a9864126711176345853a88431d8c52e43b586f260b218dc15312c104ce0a98133090a11745468517090a054c22e8a8d026614840a9848506362a549dd83b5090a054c494857306362a543cf84c715210ed6242815308ba2a344f782f9125228241da84210de61ddc548889702a61214504845d151a27bc17c81050702271c1a68e44876b054c2428a0908ba2a344f782f9020a04cc2968a2706362a542bd8929027215cc3d584a90aa60ecc1da80ef138e0c343be832507d21404b12814b0e6a017483a88ab01763f923bec57b002211249a8943322da0f444a1477792222772290c51d14ed0c6e0a984850635145e2938a62898f12143bb445d890a054c22e8a910a42298c26389c702a612140d544c78ac2038428b445d82a612142908a6312520ecc1dc83b5076e290c44f84f3098e29dc3be8a952d32598c22e87090e2a4b3c4448f15128a506cbc689ee8efb054c24285210266131c53b889f0f461df2263c521113e12140a98a4314c624a4b31845d267a131c54a87dd0fe21a6c33d84731511131e1dc83b70f46222222ed6630c9a5a6437983b307720edc43b888d08ba131c04a80d904c1148624281530a421ddc548489385f60dec790477782a6290c4888475113911ae9ae846a8b0306fc0de95e88a43054c242969f1251121624281330a4614ac28c89231266249c25484c1127616cc74b89130b02148449b45818ae21c5c58d8eb8890b04cc24287770b023be242bc5fd09db2254318448590ae04cc242852314e5121609984ed10ae121444949358fe2598c30287dc9137148c28c8a5e8fbb1fc42d1863f126914364a187b51d560e54302869c890b054c3ee850d0fce05aa120c4852efa090413047dd8aea1e7c3ee48958ba2173c55c48938a4629b242bc4ed0266215c260969f156214645418999095263b42bd89d3069a0bec4f8448787660edc2ac848715a65de2440c52b154d215e09984ed10ae220452785590f460f3c1dc83b72a992206295813290eb146453f48578ae614ac28c8aa7155629fc44b879f139e283c1a682fb0af60dec72280ff020a50cc3b189f48fdb148c2958a6a8fcf148c28c8a730b66297a290c55b0f420ee41db837b1112384442981271a61145e1d983b90dfe59449ea84c68a1b143453f852114bd143628b850d14d51df61dc83b72bf20e2475044ed8ab61e841dc83b708fa55342c344218ae64b82099c133084213061c4889a890b011c40d964b15711086099815306370e247548a4284835ed455c4133890a13b40a9877d112622045488a77152a054c2ba879f14122a340998241113e0364180857b02a603bc4e3886513423a7a120c153151a090454485750f3e2824130809506f63c62099c1530aea1e7c504837b060215ec1d983b9063610844e3834d073e215c40081330fce298c37e84c08fcf0dec1cf88570fce12a43f686f30f121cd428280ff1c891fb62ba92e0826715ec0a983b3077203642618a63026603fc082887486370ee41db888d112a1fb418d96d28483054c2ba879f141215ec1d983b9317a26e4b48889f130a5a649dd8a63134e1bcc4f7824109820bdcd208894937f094400d49b9acc65a6433081c90d1e3bca496c3b9076e24b244bc57509521c9407784d8910311f44408a849127054c449889702a62a540a98a8d137228241a9837b02a606ac0ae89c7259e0bf4a3d49b98af6054c9d493bb0cf627bc1da83b708d626be44388192771268607f887593de1d8ca19477d890a13b40a9877d10ea24644cc889714ee16cc5044999950616cc509496f876a0edc3f8837b0cf611ac48ed35d02b924661cb87dc9127225c53b487589da12143be8ab102a6225c54a477d8efa296c3be8a3f06e65b74b4c966309e624723bec91906e615d40a996632d325b7432686f30326227c3be891d10ea29da3bec89f02a60ecc1dc83b7152a29cc55184c1090e1df4449491d8e12175c1d983b50fe22514926491982a60ecc1dc83b72cc65a7cb4c85a30c9a227c37989190982224c43d845508e2) (ReplayFast.packedGroup 6 0x4eac33d81751b5e36c445495f5188633a41b18a8f04aa4c5c18188112772348a0b9c5690ee605cc47885792756219cb32867b0e6a05d46d78d2311520e0408289b31886108c674417586be218a0b9c13306be1e84c9e838910ea200c406880b259e4b1c47c93b92eea1f3445d8eb10bde18f42e286e30e8a237445e817302ea0ca2156cac512660ab4ce5988d102222846d742ad958a01f415688f10f564eac433838f016a5c1c746859d0c8e365c50887b7282664b43dc911091e337b4c968db4855b23c443382ad0af2599405a90c3020a34ccc968d2291e323c404c8db4926732c4c968ca2925b037406f8cf49257026c0dbc1b70486075a494c25b3191249e24a891a9247090c0db8990923323dc0b1491387020414488c0df28a923de03e8161173923c66f68db5091637b44da8cb691cb6164455cfb3018920ce4199858913f02fc81e489d88721824bd8489b86ee31e2108d83f04212206cd288852c19108e12a842290eb5e2cbee8c428f6f37a4afa8cfa8edb5f1c3b646d988fa2622329c25b1c6901f603e816a8b7b0bd4bdc45bb8ab6645a1e0c24b25fd0ede139962281570c0c1db407d97a602acb77816500fa16ec5ec8bdb078209545ea88cf16990f062ad86d907822f54249858711624b7432985bd0ab6124c2c388b125ba233c3d58b4d25da2f5c4538b768ca7194c2ad84930b0e22c496e88af259e0c0c464815d0caa0c543db87b99b621bec67446d98ab60e341b28e3532de2f542498587115e22c496792dd2772332c1ac96711a4516f669a88a731fa332a2ddc07d17b22f5436c8b6287830414d3585bd092654c203ec16506ca02ac03e8bd904b22f6cc6483c10b76194e2ad8bd71c3e2e2a2ddd6910a6e1504ba186930ab60e3412c874d0e8e1e3cbea89170dba1b5c23696c509bb2e2c3708381020a39521e0d7430e6a0964c6482ed32de254c5eb852b11ca2dda03ec0ab02ca2f6403e83af0782270445792cf276a2d8a1e0cb6300fa096c11f83c109ba2f5a1e0c115276a1e8405a8b8b020a42dc5a6835d078113765ed941b0ea2072e364879a80fb156c1b28969196e11f403e99fd1162041496e8c7932de254c24740ab82ca5bbc0e580ab1bca13749668de089bb06ac67c835906ca096cce88caf03760e346d68565327e23b43db88a72ca21ee43798de31b961934cb78573144a247c0fd814b06924ba4ca884dc891f123c65940ab8b7664fc05545bb9b660ac6c9f88af130109c6ce5820fa77231e20e5cbd30396083c2ad8271119e64fc45789811b5d09c68fc8c52841f4b346f541cb839608fc1d783a904b209c41078bd90ab62d341ae85bb16c60e243d199cb036e584415896a50e6a14a431a8d1c8b7721d45b1427184b20ea41d7823f04e20e245ec85bb0ab60d7432988752d4a045429591790cb7041469a4653833e32ca138c23f04b20ea41d7838917b2156c5a6835d16c621d4b0896a5022a1cd429491790c6a5402107c271071216ec10786530ab60d7432d87a3196634d4ce583c1836e0ac2107c2ed0716083c1ae88751966270417f88af078231c243ac3890f46672c0db96110e6a6362107c38905da37bc62b8cb505fe06dcce5981f19fd072e0b28365041e072c1c48bd7109714ac45c465b8a565a92329cdef1c2634da0e5d96f0c2a045443a87a307122d345c58bd916ee50549dc835d04d2204440b832925ba072c3dc420f82ca22041078cb3196a14ac70983890ab62704c19975918f222c407f873525ba164c247c8a718e1083e0b2888104e2083c08a916b339604149678d37113634d2107c16511020e1c2dd8271071606dc1c387a31502672c40888152c22436c41b873511e2083c0cd82eb04ce123ccd4835d19fd16ee62b9a492da909c609987a3071222744ce8cb3196a2ff44e0852b0ab60d7445788b130665764bac85bb25ba04042f787370ca6072c32d88a71146212c7098270913b090cc9f8c5718aa226e45789c091030d94cb787ed022a21d68b5884f820a2e2a3f6cb6304862d323f3c593347223ea3eac5b513ed1dde2ba8dce8c371d3401042079022204c3ef8849040d14be1b8892a8a2f1a049da935d08e51456cf993b889830c4c1734487abfe4cc44e54423861263f21dcc1bb072a1a4c12b9743263e5c24376860b0b6a2b621dbc36104e6588c12643218c6a18b436f94070dba180c2da431b83760e4497692c92f8e247c0d385b4849b204447f977532521cd407f859282a7096ccb7413382660c6c2ae8153049a0edc21185850f420c8445788b130664b3c40280ff1232284c083960b27722a0c4e989f90ec6164a1dbc15306360edc3d083b91102054c541824d12de26621dcc51906350ede0a98133076e0ee418d855d109e23dc28a84870de622ec29788b109811456099831b0aba14bc45883b7077214d4406824d02a6036428b92b91d8214ac4cc8aa6890f04cc18d855d076e0ee429a881902a6121c1a8835706be284c4e98a4b277227e2243c133063615741db83b90a5e22c442788f702a6121c75884c1879e2952243c133063615741db83b90a6a20340a3852f1162161c2288487140213041c089e114965ae44de44c182660c6c2ae83b7077214d4406814502423842243c133076e0ee418d855d12b509360a9831b098204cc2ae83b9076e2ac43d0835f0a6a213c297880d11ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x598c33096990e4a0eb4279868f0fa618242fe800f02d60454b1e89e70782083c12e86dc841f125436890b5219e435c86883fd2a0105065ce800f02d604ccb1e88dd001e21acb1e81411342083c4498ce902eb026c0ba420f86f615a442e8c088303025cc1a414186e62bd44358210826705ac0078747028204cc6d78de9088e11d40c08b2b0132608c2b38809100a1fdc43d88551db6116c658864d041e18646f6420f8ada15e457a96890f7e0db41b886970d2a33ec62981c905fa5dbc6e6831d0ec106066f48301030237b42e29a6283030dcc2bc8af5117a143c658413382c6060409992cd1b6904ce0c081410e8e260c12881331be1060600783730e8e09440a0816b15ea5a6451c9663016a436ccdc82611cd209c487241418e8e003c0b5814110d633ec1a6837b02ba4b3c42982fb0b8a0e6a0a0c00f02d621ac3a38251133206040a0895b10d60604128820f063e0c741be8b2f1a02608c06e82fb1012201c418884503ae66ec62c86f32c8d083e0c0825132f2194a0a0c00f02d61d1c4cc82511cfe083c69183770281083e0b5800f0e8e2664107856d12c239fc4358181131239fc0c08251133a676a4c4c251063e0ddc57f8c15304660140eb420f90d60604128820f12b60944cbc8e43165d194e59789891a01083e73f825110d6194c0c0899d041d26663a3825102d6003c1b996630c9a266457a89b11b6a11fc98949b18e8e003c0b5837313322bd4b31864d10d60944b4689a0934f4c440d38ab293430dec0ae8d0110bb4b3c1a682fb10b9266605a874704a22662108c37b0af239fc4ce8211069a083e1cd820f10a508464ce8c710422332a4cec2f505f6332a4ccc26321b526461b896dc931b0694988450f9bd20c041b98a391a6608461bc81050a1e08440ab414190d633a458c83511ce6037417d85630736368c42a8717100a591c41981409313159c7394211902a4b3c39a883710a608443e9474782d6003c6b38d530e8e260c6b5857915ea5a241a583730cf6218c5854983b0b219f4ce4474d83e609823a3cc891ace145c6a9453b8d2614ecb4885372e861d343a389830a1265724c2d9e50b71260e2dc9a5a92fb155c2ac8da292df0c045544969930216242958db08b330284011418186a20d3457c417f82fe06042cc44fd92c20e541b981390f52611cb4c96630e121c541e584fd1566506cb9d827d344609824b0d9e512725bc427e874d34b5256e9608db492771d1c27e41d7813619640eb49378cda19940bd48dd969a092c5ce43c187822372499d31d04f917162e28b9c92472d341278bd492332e2c5eb873d17b523de5b1824917a923c616b86ed323123765fe8245184d22f645e8c8904a232c245ec2450492359a44dceeb23c1115e1e284568ca70de444d45998ca6166245dc55b0b0e4cc445a41e9965a681c59741dd83ba07a41a448a3996631547e78db0914336d46d8873d1a4521d6c6097dc906720cc04d809915ad20ce621809716311fbe3f793b48fc303741ab89b68f9b143c0ab8735102a4b3c010883710a6084633d82108a1f0dec17a810502ae205440992cf106e2124429850e82eb11d44194173813660d2099c3010509003e5ec8175026605cc03e87e106f61f34125800e9017092c1bd800e8f9b31643e68853259e15a23f0c3530fc2092c96b47e193ce0d4c96c8c528f9b635c1258b4c8f730c0417d8cfc8e8b1c1446d874486371eb49c3418f808a06620bac17300fa04cc1cb818f02c6095c0ba837b02720dbc3dc974710a634c4059830104e237c418d8cfc8f732eec1b7813906f61594ba3885311da28dc69880b3309666dc17686f30c9a634c56c80950f721d6c5bb47b99a3a1ede23a89b0831f0dec0c785c584a22f520bac9e706a605d474882511bd20dec31e417586a639fc1bd818f04a216f4699413380fa05cc0ba85c4800b04cc0024599826616623bcc13311791d1609988a28ca704cc3f0417582ea17bc1bd8353196618f60ae83011c7917be76a97a684e30c0417a8d3482eb0d4c1bd8271194609143bc8db51cfe348c0ba82f52f6d0a0624a84be84e315941bd80b504e211d40ae90ff10224b3c24a92dd10a63264c258d310de60bb41404271af4e214c96781751cfe09c22e2c17317aa0dec1a982510742215496e96711dbe328a0b9c8f702e624622b4d85918b10ab6090929884e361649da8cb6841f4b3c0ba4173958a01f40b982ad041e09644f3856904e236c22b4c17300fa2b14156820f13ce5f74401993f17b5123e12c804d0b9e0d8c54781bb08be16a433186012f9605ec3d682c8841f083c5dd42719b6a384cafa8d23150233a2107d7dd1006203496788f90b8a1e9410782710ad2096c540848f33962f6a2e2c35f27560ca633d8862855b01f40b98ac50ad20ab44f38615065236d4674960b327e200a194c17300fa2b1415689e72fba200c40492cf10f60ca4c2c97f318b10ca64f3815330b20ca2156c569055a328c2e28db530b22044402960b2ee6507c43a8ce91b4603641b1865306121c7cb1045c5871e15e443396650e6a348c9da8515102233a4402865310e90ab6bee880310124b3c41882ad04e2054c107892330b232da0a9c36302a509c61388329a77234e2156c5792cca05d2107cbfd339631620bad3b5041d05ce562807d055a05cc0ba88f1327a0e24c13887482eb) (ReplayFast.packedGroup 6 0x23ac9ce81e514165ff2377c54b0dde0d22049c0230b32024a51fc55b0ab2329a51dc587115e4b3c9dc8ed3190128d625786ef302e05ea518c45d128605ec3478eaa945f09a406e999e9457107c2098ff4944f0dec73549f5921627d2511c1ad26a1287e2549532943b10e401e8440943715ecb484a178dba1b6c31085b4942b1c74313879c942750a40564a11831a18a4be14a0f8c1217f42204a0d92863aaa504c4a90a0201aca194a0784a228061228b6693fb14ac6e349f58e9e1e4c31689f493f31be48ed4471888e11c423249f78ec60b9a210c57b084127d6254857b0e9e3a5c75592f10a0127c6ad981fc93df0dc429c84af0f861b8499c49ed8b4e166c3a987310f2527a602093f693cb4a3c3539290894315fc25049e1827663c24eec4410876174c1ef498b8f5606ec4c549db86f665924ebc06326a112862508d7f2515272e33295b71571270e322998c9343272c4d089c31a2d274e2918cac93a35c1c3ec49cb9342272a4e7c10f021a008a4e5c30105f6333a4e3c2f51a81270e17f8cc6937b2e8c17c8b82936b15d43a989388f731ee4a2d49b384fa169c0d849b186de04e41a4981703761a8a4d6c5392b15268617c89ac933b09cc17549998eca1d749f54993b28a4ba421f498985561e34151404b8102012a4bec793053a1e6a4b4d8170cdd256e000988692470df41c396b691ef1894315817a91bb48e48bc81251fe122f6257850491474ba4ac784d491274a2c8c6812520252176436855283cb06ec1b7813914164c2c0fc815503ca14e4282875733c11fee9a795d1263d1fb62e681f48e8f1d1c0bd47b981421da601c82608ec303e4011809f04c11d1e25786f08e4b006425895e88e03002407c82608b33027c2cc46e18cda1cba30cc5570c311a5e13c89868ca7112c2d685a50ed118c60dd825703f118662ac8daa8ad30b240d384dd8b6a395a149c43309a90a2e1ab982a842315fc02a8164819f16b42d2876680ab04cc0b0821109ba015400780cf026615d4b3d86610cce373c0b087ed17ae2f4c145814b02320a4c2dc852b17b617d41c48e55228a047480e429386ce1fb4c3b830f115a0a4a145c13302c2003c2ba80cf1b9e01545e9969906ce1fb4c3b84dd2cf619843338261053a0c3c2dc8bd70a560a2c5ed450f85920c6c2d8823489bb04cc0b08211001e015411f850f0265015602a813302c2084623e8bd280ab003c09980cf0aea373c0b0805502966404d1181130422046426e8bd304b22f5c295916689bb096426e42118266003c06785751b9e0154d1199010226052cb3d98030232084485490b5023a3e3a108c3af0da225fa02ac00f019e04cc2ba967b0cc2199cb4c816106ce098402a9877053a15a418785b917a609644b48211115e64fc6f845b98ce25d0a2b4c00f0266033c02a82590a1f058426ed9bf33820a4e5e9897d09b908462959200835b004c00380f8828316e434783ba80ab003c13097cf0266003c06796992a7a15d4b3d86610cce373c0b083af0da25c34362805502822f4c451928d0dca1d9c30484390ad1050600787a902660d9c09c80cf0aea59ec3308dcf075209c4b8683af2d32199ccdf984701f200240e283492e7616ac3cd4055826654f41dd84cf016a06b408a90df2176431c87390f705660154a8390f4819f04cc0b08141001e04cc2ba967b2d32175c0b081910422033c130813906ce1ea4149892311ee079c547838d1d7a0d244c9895d0a1e0c3c4b482c9115e08d499e867b32da2eea287c00f0266670474e4293826608440b0849d23ed097e39a85148423003c0678261026605842ba823f075e0ea40c8967b03e6097c149821109262f52108c19104c25c3cb4c8095027208444568969115e22cc96787f701962f5c5ed8b7732520bfc27ec11d226108462eb87a92b9e1c043888210852704cc0b0800f019e09841d7823f012a66fc0a086e10322162445987f7019601c4240923884bf04cc0b08191001e033c13085752cf607cc12f84fd07520504b4c85d7313a08fc04a87fb1b264de4c8083cb02325f62108c20f2986451491c8115023e4642067c13302c2003c2ba814b0a1e033c0c8969904221714491920120e2692404d8bba842304cc0b08141019e04cc0b081910a1e095434b9a49001e5a640a58211075e0d9c1c685752cf60a4c30c870f0bae0f2c32986310ece4264946809b1b611a5e94586538266058424e46198266003c2ba967b04aa573cb4c4293ad3204e43d497ab0526083c1a49475220d033e10881330a1e052c0b0800f0aea04e4b4c85c50e1259ec1b399bf071a1ea42eb83cb128e2acc067999c8b8b09540dd89c4842304cc287814b02c2003c108800f0aea04cccaf84fd071a0504b3d85d7032254f424e83cb313a5ec42b4cd93251508462ba995f04aa06ec10844fd8aea13f2287c0b5026605840a083c1893a43fa138c019019e56f2108c575138907862ba813906ce1ea4b3d96990bae19940f0937d1d7a0a4c397420fa2ca62fc6f1414188fa11fc6f0413382c6003c0b581332c7a2e740a0820f11ba0dec108827102ba4b3c429976302ea36c217ec1a71c8109c62b48c55259e214cbb142119b6a316404d84752e91083e007816b026658f44f383c1016a0dcc51c8141173a598c10787b9061a4334368861e841f003c0b5813313ce02d41b98a390af2)) (q (ReplayFast.packedGroup 6 0xd3c1ce4a4f949e32341278bf4949f09241218c2894972fd404d8c84942368ac649482386ee0de463f47d5a74a1c740bd476984a209141258bfe806f00dc3b4408981f20224130474d83761f521d4ce2129960b3c28341e18752598c0f0874c8ebb00f41ef456987ce18942b446bf8b32052cb3f462f8eba66022b4c7530c1d07de9b8948103f5079644a862e808354640208255009a0d8c1c68a8f104606ec0f2857f142205940fb830f0ad20794a8c8041151e208c1b18255071a01340dd8a110afe05940fb830f0d7e16a434885b10b6a176c72b91e1281e019c031850683ef2a3c1c6825503760d8cbc0872b03ee16c4b8486308d7f2a3c22f8691071a09540dd836314221afc2da830f1cae5eba508c31b2f8e0c3a411d519008209542bf849d08fa0d8c1c68823142265f480982e923c244fc0319976904706ecc58882294230104a8c857f093a095454848238376293c411499f8d162a6a4c7c6811bfd13f627e91788eeb40c405d8f908d6b32f43438dfe8587371c70197dd167508ee35a901c808354642bf8165008259d40f2847d14961ddc52f41518b6a247a020c0b5133e54641b181512dee17ec0208a8127761a8c0df8a6c808305442fd96f7133e0794a8c836304761b1c1618a990d4606fc0fd81ff00822a44c3195610a0d1cae48f83631ce10b0e1b1838f31921a2c3da8a870baa1744187960702964fea11dc04d047505464cf951906c615fc0a893bb0716059405b83b10586296439586c3123e2a2c2838765058e26c2395c99f02a24eec05b95190afe05943bb99a31502079436f87e50cd2180c395847d0ee90b0e0a893bb016e54642bf8363133e05941c583b13346263c24c86c3123e25045388a7307d201bc30382c31361263e36f8eed0cd229444a28a7114e601ba0a8c99f009a0794a8c823b02a22a644c78a5913a7618c283477595064a3c94b87752529263e2bf816502a20794a8c899f009a08ec3bb8a9108da297a0a8d51903ca267c026823b06c615fc3d5857b071e63243eb868f0d161ed418787590b6a62240c686df2f5e07f423684992b7e0cf40de8095142251dc6d482ab0bba05940a8807113a6263a0a8c15109ea10fa11dc363016e1eac1c783b104760c3c0df98a495370e3c3da4a5994b22a1630287e48b07160c45792cf267a65b45424a99a62a180ca1e4a83af662a0a54bc52b0a46369a54ac38b06352a4687f90db01823e72542d3b5277231da44fd0ff113e436a4ccc99905d5267ea8c825b03ca15fc24e847d0bea2a14945423b816e5c1c11d47d5834a1f544cf46bf871a09541b1845f1ca61afc0d28a708473095472981a5047129fe0d38a7e93d309540dd836313d11f5613d81a70fa9274e29589d294bf50545428a5e92d71eac4b549d38fde274a543c5cf3275297ea0a8a5f150d2a162958a84951b15ecc244a8ba9de55d4a2d4a8982464622543d415150d2a0e7698a82950f3b4c5b54a858fde2da2541c7ef1985263e4c7858894ff1d94173407b895229f453b807a8f8f4f7c40d87c694fb00f401c84d694ef0174030962494e7043c5384a2394460982538c16514cb16640a5810d1c112896a148eeb14c927a651289e903f526d64da850494db65240ff4a6b94c61e72533d00d212a02ec8f946ef86921bbccf0850494cb65cc0884a63887227b422045df8f36177c3ce41e583ca547a524c4931b8128ee3a981890c6528d62a68a3493db00f4d1e459789023fc42cb9238936b569c280496784aa06ec1b1962b1449208eaaf81f88f733f6c892812f12cd17162cd953a894315343774423ab46141a190c13b10450a4e2a986410cdd0796a8c81e5337e5a642ba84f32cc626d438489390cca0a4c47b83e7087e1ee42834293aa320794cdf98bd349e12820f2d51903ca096c0a984230c5a0a4c30a832111d627b448487930a0e26b42e283e923c127b61c681bb06c628940fd80a1149e4784033899286430e340dd825b06c663d422f800731620fa4220899325f90a4ea8c81e50846096c0a985b3052663b4184832108da36a451d4293aa320794211862d04b60d8c14983b10c6a1e7419b89092c610a4ea8c81e50846096c0a985b313da15ccbbb8293149211b4a0a8a3a949318b422083e70fc90a4e254862d28b601e4030850712121e3414986de93db18b46d489ed0fca11b451dc7ef14751f9636e8e170d45108ea8c81e50afe1f9430a80b50932108a3f2d51903ca0d8c3f2847d0afe1264c3b8a488fcb54640f2825b02a615fc04087e52eee126453180b5071a23ac3fd850712121e3c36f4a638ae612a424c8eed0296135cb1d92e08fcb02042bf849908fa693c3f280772019297e71193b494bb501c53247e596e22ed43f28baa9283436c7ce80bb2079177e2ef852092670e341b1845f1ca624cc98e931b28a6250252dc12b2159024e0df80230892024a499c38d037663d422f80131265295689c900d023a4622529c5210f35108e23e90fe83cb54640f284231495079609c95190b660d8c2bf8a4b037609541c6996f08fa12740f28f432eee0d24ceb91f732f65c2487f931d33cd293ec5894888bb707fc2ed81f8949715fc23e849d149302d487f4a47a78a64e2521c1a5021e137a0f2cda908fa54642d981e50cf6161c45792cf267a64fc9dc8b8f08e634b20f2c38d04aa06ec1b1845f2e12) (q (ReplayFast.packedGroup 6 0x156c1bd80b310b622941d241cb8afe0d9400782b10ab63704407996f283611ecb8183c0821b17d41ae800503960e64086888b8ab65d3c4348cf0821b3b4445792cf11161d44ba1810c911727044c0888b3476334a1cccdb31aa633a42ad835306f627644bc82fb073236c46d185290ea2506c6be868b0d1e22ea0e5c5f506ba15fc10881cb0562203e083855b1b8a11f440749fd81ba037c67349df8d1e133a0b8c1711aa52706d1d8d56821b68ec0868c84930368ec6aa45f586ba17d238cd8430e31254632681b6925b025c60940238382008a494d9bf001d0ede18283b6922b0bec1a6839a919f0d8c4944089acc6199c22e98bd06ca04e41c787ab099e1a3c4ef88970a122a540e280090111072e3a8941b060e072c07148cd921a0552380c4cf0d1e277c3ca8509063654e438081c49177242c73048b38eaa1e6a444c2e304f2044a38cc36d0e325d5418282733195212e37f99b08ed3205c48299068b7311742dc866726711a76002800e8d135e8c6144607ae0e1a7430388fa8b7b0c0caa54211800a08422ddc77702c9161e084918c87730ee44c54585862a5d122aec27301de27fcbd54559ad321c8cb31813906c254845408643148a1b142674557925a2be40708b24893b1274945452b8c061db2291c1c11169121e19080f886bb0014a8f80550ab20ac628c99f70b090036906800d0cce19842d5410d870a2542075c757072204e41b58305122a09cc9d28a3f1486514c0bd810d0f8a5d9c0758023054a070414f419f86f616f2002c57f000a05aa0b8c3510aba0dec3b48585073205c4c1940418aba69aa002c19f008216cc0028bc4833f00140cf8041259a11f42dd8ed31b8266fc2ab4041800a067c020884b2a3e0ac423e835d090e697445792cf2772161c69688cf0d11121e6248dc7119e1b646e2435d800a067c425951f00820ac45a488cf06ba1b645e2435da7763722158c1391b8636fc1588c470f5615ec295855b13820d742439a6b1162369469392dd095215cc54685230aa656fcbd5484b871200140cf92cd109636fa344c6d91a55148e158968319d90e1e58b8523070d067e0cf8a1b000a17d65e285f51da5161e9dc8c1289273324b5c8afc891315c4b6283b288e3128c444445b8bb21774d3643cfa85226b2081c4af2de9038e9c6996e800b15fc0b585590912161c45988d5000a15ec0cf80e302061964127980b0d75040e0cf8041000a038c2bf93bb0206089e36c8164820715642448587115e4b3c9dc8aa109263072071c57b2d22156424480e30b0d04062d9816a81c74eec4fe40059302089c020819f01c615641028005116221e45ab809b0cb25e82002c48911661fdc4588879115e4cf49678559153e3194223815d32da11c404d831f02b203142f8845b010a040c08080750d12233400242278ab20f3c113951f033e15fc0b588af259e4ee412c836532de64fc5ca4227930215fc113816a916b0e449f242278912547c45792cf277222c443c80410ab2067c45a85752cf6193407182272f46307a113c5752cf61984333864d06ca61dc3e187a904b20e3445792cf116204e4540850f067a2ac4b5680fd117609641b288790ab2069411398f312820254bd04ab1871a225c558876511770bac07f8158916b067c12c88af259e4ee445892dd0082156407188bb150222d45f748bb9a8a22ec60f4ab1915a225c0d3830e9557026c56846238d22188a545c1a9046d29162ba966307960eb23a6c0010e9928fe182958c8ed30d4451f87692da6200c0938eac947f4ae41a88769025a5b4a45ac8b518d2229c60749fd915e4b3c9dc8b8e917304141c08a588f3f64fcc89471b837618c402685db0002143a30cc6592bf5155608282f914890ef62918e2e870f2bdc7178afc841b0e1c3d1871a833f546410683bd0c3215546508a3f337e1e7c652819f19511b662ba879e8c3308341de95191da632a42d993bb194a387c63b43bd877a156c10695190db22a2c45c85b30c325a7c6e448b98db2546410683bd0a6211f41c288b91d16639c4fe4a8b8aba1554cea879f16451fbe1d790e485630ac42ba8dc08b0722a458f43bd88fa1fba158cdc10f3e370a106c489008208342ac951915160ef42d982b126862aaa1dec3bd2a3208340208a8b156215ec9d493bb0cf62b3c2c1852b10fa33022c1c5590b052b3e2ac8c011c3e2fca558ccc510fa300a555ccc5116a300a41fc6692f7520f641f883c954f195466044fd89fa3fc2551c0690221082e87d90d30416431a324c64908952a8632a86591839188e31186dc95330bfc70a4a3b849e196404d8e6c841b122451d85592a3e598cc8b820c951715643f7420d816a15fc87f849d0da21b0c86d910f16d60834bad4a878132026c56746498c920d22527caed0d0e2cda51dd5190f3e15d4a8f4171823e05c23e3c0470f8d27be25489ee83af093c0eb49ff86da27fa464c7a1178d1da62ae8aa08927124c46443a98ed2293a0d9c3a9036528be51d863692b70d5c517429f853e256a0a0c5a50281280e19e8a0285ab0b54ce94a83885253e248ac39112290bbe17791b4929f17044a74a7386f6391248fc91f2f5d065e209819694e30de41bb8c7694bf0d4c1a88b2093eb27d43f84a5981ba5152528d9d119090eb61b683ad0f85155e2ac85571b4927d634d868b13e9007617a801c873b) (ReplayFast.packedGroup 6 0x6ae00281aa9807090c6114bfd800a2e32381c0050e052fd632b8655184524ae1aa892a97e708fc98b4bef84a22fa23a6d2cf0e6518c65dd874d2e1206940d380090c62176c7064bdb83760e4418d85b10e9b095c0dd839106362eec0d3874d0b6a07ea5ecc6ab30492f5e0838132873306ec12a839891e323c44af4bd5a7725e5468d48ab91564ee24c0cd832fe636820f4c98103d12f4e08296768bc7031c7d98158837b017408940a583f607f42f181bd00860292555c86318ed24b64968aaa978f0d3417d8a269777095c98f4a31a3a2472420b8fd08e035a4c19a810306561d3c3f88589135a1c543e145df8d1a177a34dc69b2d260cd419581030e02678c51847bf865a69123a8c3d12f61133e1c9845d0fb21d4426785370cce1efa5cec7a10dfe56424c0c98116761cfc58349239246324c1bf8d1a8f6b4bd434a87b4870f570c1c34a1187225a3a4f5da29142123c692188f09173122c4f5420fa2ca083a294c5291171077600081dc90971584425448f8d82123a5c5cd891b091ffe1bd87fe96ef0d9cc3b410d8b4a04320f0c13b03c1040e3a481028283166c0a04b69800a31ca499c2551265131e26393388a1f0e442874a0b941603da4fcc56113f123c619e88f08e4b04ec3924271827609c2242c4850fa508463d68ebc806300c410842f385e609a4cd093b888b7116c1eb4aab95562bf2581c06516052d8e64884211a311ffe1c48385192516de2db832f0ffd2cb630494ba964b462c94484e524d526063a18980963309843ff990123c10eb62ba96630cc20eb23ffc6930ffe696a410d92310412c2e3689662960752640d8860108812b3ea4c8acf0361148e09e8522918367ac11e476d918207043b6464badb21b522a4c5490c952be68c6929709ce4a2a496c09912592b5ec80826095a7069c4ce4ad1a93261cc567c60b0a0d061e014818695731cec5ca4ab18caa3762522d7eb148a5f8a54fd28b231a13949364a43ab82290a54bc40524dd2a5680d8fbd09d6400a545cfdd21a929bea2987c49493092c5a84a45b41a5faa521c0470555008e01198f4947f4624275926494571a44545411fa472047c8a240afa40202bc9074a03a4ba13ac8bd49ff8b3e166c3b849fd9c9a3ef24efca81054600040ee990c93b345ac1d7917893ab0c14cb849c1a74a1d3c34d87f10d161f540bd86270f2513f604c8097180d120624084fc93731d0c68a498587ea1e6a4c0c73b160525e644e879292eb36d439f8d2c8e971d2ca764207820a081c0ab496b86f625d20afc38502bd258640299369177252445d495d865a53fa4a4c94914560d724a4c40d0832106c7fc48efa01e63dc20390009177692c80648b98a4a146c6e548b1808e0f6a457d7db347922960358112912b526ca488730911715944ea45d58baa363c6f148658c0605ea08bc1170e59203e00380f2870f63741c3420f901e083a42dc66d0e422ae2407c51d30011ffe07e860b046d1f061c4873b1d0d1da61968f028ea3631c26747018cc2199c2848521020507161a481c501f1157622e810d0ab91a7644a88ee8d2f12a44b5464789523ae230dc3172605181e0098007340117d60e193208bab146c28e8d988b730bec97c89148b5f522c1754277866a0cf413b895c81fb1174ba196910a6e03f22aec45d0ffe0724333855d0a11162628389ad128a4ce22bfc39512c214dcb4487d70d2a2612244c4a909110ece1b883b30cca1e522aec6712a8d115e2af844708de115a26ec25b009a06ec1c683630e362a5444d970914521a4426e4493a756111c24941c580120712238c7a308e25dea2adc56b09b115663b4978c8a33189c33486de893b4e2425f44938cf63a2a23ec8191191076e0ed83ec88f71a3c30d43c193723a021dec7431de90e6622f970907310ee61b183b8874b06ec1c6825b06c6373c33587c10a7e1cacb18409d8ace196404e96c92bd63762147c02f2d0a175c1b3856d0f520e3412a81bb151e01344c38ebd02c20a3c4ae889b073367ac4b34387ab8208021aed2552506105480742b1862622d418841db9cea076a10ad39d0ec107860dd83910d2d076e302934f046d072e2ea82aa82e31bcc6e8416782720dbc4c540898e9e008203ec0ff1ded0106b318667317a15d422e837302721eac1c981cb0b721c02002c07d008202241ae8005115a547cc238a9702e101f62bf800500fa02241ae81671786156c70d4167820e14640b34041800a010402a8519011205c602a81151cbd059e695855b03b501060f08089000a04541ae857f008205c40838167337e03dc89089fd070d05c60208d23163233a41de8171337e368a020c2150a320104158886515fa4ccc69440419992010457b42b181ba2bf45378b1e842b2c6467493331b6108462e5894883c302241ae800533aa078428c8ed111622014d35849283c336cc6918b19117233a20e5c45d075a04362cd89de8113546404483032a3e04e42fa836b2a42043410881cb0aba15640f085ae84230c0c3a8996f283608543238606839704341ae869d33ee146476885890ab62922086c0890606547c09c85f506d654844678a03042215646d482b0811354642fa951f021a0224108851908fa15fc24e40898aea0dcc2dc8088821b547c2fa835d000a04340e58399111600141ae85f52a3e04341588399839636cc6a98ce91b5e)))) (q (q (ReplayFast.packedGroup 6 0x1866543809715cd181e30389fd025e04b47cf46079f6a45cc09591188663473c8b084eb23ad09c656f80971645099e56a86571641072656d8619163904ee026825504b25294993821d04aa0964133838d044a09c409d823f066204e419f80630c0e3ba40e493ab13fe1dac38f97ea8277151c9c087db02766354368833102720cfc38346d18da23994515809702722aec73d8ac494572d0c73d8b4c8da304e45ab8acd2dfe2e52138d7050a8e1534b93850284cf096412a821d067e04f41c68267294a4c14170426784b20954a52813b02724c9ccf588eb00b603cc24041c982722b1c5fe8bdd306e2d3a0e2c34100020a8a08cc16106ca15d499c86610f861ea409c81c504c20e9cd1191510692046418395c8838b0d942ba93390cc21f0c3d48139074e09c40e48307337e5cec0e241c986ca15d499c80d90f861bcc32682ed061e01045bc8be316ca2ef45a799cb0136090c7674119861e01041d383650aea4ce432687a902720d241338b7917c62d945de8b4f07121e8c04d835504865732041c037035660c408c826101f20d942ba98f311ce020c0c893390f8619840e48a2b16c9020e2ba8365032220d499c87c301061b4408c98f301020984030953d08712e3666b8b8d337e2f225c6cb8d0a29335e13482f12772204442180e1051315d41b288350f861bcc1448355169d023609c890d011a51f266ac881161d333e2e985d90dbd333602383de99971714702432d865a555a101c60d04052b4e01c88e692230e443b28ad28bab041c4884005800a17524d1c005134525b6002896c929b00144a64cc9800a5fba663c00519ed32ee0028d0499730014cd54cb7800a614265ac005197532ce0028df6996300146dc4caf800a372a63dc00518f52c060028b00995b00146664cab800a3492651c0051a3d32860028d129917001469d4c81800a34f263cc0051a5d31ce0028d5a98e300146554c5f800a374a62ec0051ba9316e0028d6498b300146b64c0b800a302a62bc00519d531560028cd4989f00146814c45800a341a60bc005182d310e0028c5e986f00146224c2d800a316a613c005189d30260028c5c96f300145bc4b65800a2d925a7c005169d2f860028be0966300145984be3800a2f8a5e4c00517912b1e0028ac6977b00145de4bdd800a2f725d7c005175d2f7e0028bde95d700145754b63800a322a587c00519712c160028d9a95fb00146de4ae3800a37e2555c005186d26de1ad89b6915722acce2809501b269a23e6c2f5020a0dec12287cc80fb0e2423b88ff10225dd40ad873500f929c657199a515f90176035805d087926be02d97cc9047272407b41a186fa0682239c669009a2f6a22bc1bb33264c2a0bbc4731a9a115c6b48d57110e05da239c00508ae35a46b684951aae35c428b8c91110e208c239488799c2221a22bc0051ada115c6a684951aae35c460485171af2324441193bb32da26bc68c445788ae28061fb849a88af00145008d6d1aae111c538846d02ba204440a88790fd211941f08aab1af22204b088c910e6a39646b083c50abe115c22a80950132193456c836f161d2aae002846d1ada355c2238a0102ba20543f484670cf6279c04480b51aea14b48834a0187122802538c46d185a01dc6ab809b1156239468c93bb1af128061c0838516c635e2411c0051ada19ec33e968b1af111ae23581588aab149c2aa46b98b9e5382278c7ad0f5e05ea249c351299262e2085c6250c5607443168823021624e40be8a0104ca2cfc05480b5205e29c455e410b82161ae4411862b03a22d6c9d585b30cf6003c5af99c92f19042e411862d02162efc5d084750925042e55586b9104609241bf8b052756219c2d9867b0e6a003cbc6810b102a204c3f4932f08e62b045e1847f32b25154299975f025613c2582cb99174a2af41af868110c52aae41181610a2e2e6235cc8231cfe1ae40b08b828d7318ac3168823160a074473f86b918ea31fc57193ab06be19ec5554b059cfe2e3a35cc6111cfe2e1c340847f049211cc99e88d10d72195445c8b04984729c455a809b158129c604b96f8940315e449c969921f21e2c3e948238c5607443168823140218ac0e8862d072e098c86d862b03a202d2411c62b03a218b41cb826304a2208c2b78c23097e10dc05a8940904718ac0e8862d072e098c128882314e241c2411c2510c4a18444118ac10136309c55a4a718c5a18ac0e8882314e209441cb82630c4a18446118ac10152309e49c92df1595308e900856f029612fc895843702563f82538ce7f171e2d9c122801a904718ac0e8862d072e098c73f86251846208c5df83b516cd208e09f825120e202a449c8a711cba64b44114a7186a22f0c53897f92ea1308e31581d1184639fc1a88611013209445388b5f0742216446a847f256907460e8893a984718b404c8bbe927315b449c493b872a574a0e8c93b2d15073e195956c839b08fc0e681cf03a2416a4a4c4f3087d22ee00297d686bb22ec4a48c2306ba104492d4c23883a686a60fcfd323b202f48344b9f800a2e7a5bad0df01823e4237ec6fd179e1bec5ba46fd8df21bf45bf4b8d800a2f7c5f1873d171930760028cbb1bf6583c6dd4c15af2205ea41ac005106906460028190981f39e45cb4c099aae260c6b848359c160642193c47f013619642af8dd91e3621fc193883503ad) (q (ReplayFast.packedGroup 6 0x126c510424786f609441234b1986f609445d982478602091a554cbb306f60c045548e9519352c3e5fb963d19392c0664a83511dbd2baec158d80959f11ec2bc96911cfe2e141cb856f0b4612fc3f88acf0f9a32723f8c74f0fe227043638ad786161e6a567c5792d22015473f8353170a0bd41cb995312d51fae2b7849b097d1e2607f81050fd62e1230dc2f90df2186c3c44a23a776288a563ce7f14471f345c24a1786f60d4c352930925a9266e1b88af49293111c745492b87b641b41ec48bb80f2020403084388b5316a45b2483bac56073a3c1c6a5032116f61b085bc8db31e0c3ee428b958e2de41458bbc8d37019ca8945bb839e08ca2dbc5190b62285a29dccb119aa2b8a048c091069114a645d8b9e874b0dccb6e81ad15ad0a262519756844f4cac4ad420d832205ac5f08227074a06ac294853b0b761f241068c571076302a106c5bb041a4ee44088805337e2bac66b8c70841b0bc413493b91022210c40299bf041a30dc613897701c20a2455a453b995631ec65699cb102220144178977160262f4b318c170c9a24aa294c227074a06ac29493b91022201429d8b0f1962313c106897718121ddc598453b93361cf48d78b688a5332ac4408c7a874b06ac0b2969916ee0bb4b778259071a0e94102822706ce1ea429d99bf0b461e4427980830d2214a41309a2332020444ae48349038202c411b9499159e252473c8055194624044b6452982ca052c0d6955b144602c411b9a2f29322b3c294843f00aa331c4808ca28a770c3c5bb4227844e059407e8c8103562e3462240fd82ca598c333969916ee09641c683a506ce14ec50d86932e8616dc07e8b190dca531c2fe946d053a08d436e872f038212644d78324844f1a6c1138be30ee62ff417c80b503560c3c85b81650db2045234dcb4d020a3324640869b19152d365f18bfd070206ac0ab881510261fa44248b79071e249439a83bb0fae19ec347853732da59eccaf8cb10e121422113c1051992089c6404b23988a384c6274a97867a640a477c8ef16462a5c5a690028dfb1bf45a88bea927b04140838d228b3f167c49e45f5846617d411b4ab389e22aca5bed8910e652d463d886fd179a1bfc5be41cd839a467a32ec65d16a24a145e14b518cae19545a4465d977e2d4432e8be699e3180c3b29911281516be1c885ae9077311441d8b6884e3071c1384b11838e30b404b8b1099db41e482881251ef9298e24a862d08721e6ca039a4293cb279409581211ef1279681f81251eed25a631684950c0a180c5318e608d4718fcb6c86a28d5b1ab46fa4907920e452a356d1b1008e699a354c96913ca1aa435692a499d7049420f812b223d31268b59201024244aa2c1cc490b063712673cbbf1b3a5a0461c411f823e4642670cce119ce453c0928fc699cf049c0978fb099c3454c8d081231f9133366669181243a048c8014ccd999a45bc0928fe4999b049c0978fb898c7318c2f885f322b6472c09391bc98c7318c2fc915d2382049c8e94c63a4e2460c093921e8dc3179c2f585ed239908463e1933904221b82629ce5901a65892623c36f3335012eb33804a985b026404d8ab49833090c5a74aeb96d22bacc998c70961352dc1004ae595ca145c5844bdd8a2e2bba08ed193203e04748a346b1a8122f7492086b124792f76a048bdd0d5a48ea5ffc1152a02181a5eec6a928112f268b88fe7024a489a56acad5016d2d36591840320292c8e4778a97083210048024a97883a106c54b48ef91de63dc20f840924cd2c765b3868717d12b6e4fe8bbe95ab5244a938abb821657b2537d6bf0a1926f653789bc89832674260497392e6488a55cd5c105561764666473f8e7e2ae2543d2152456113c83d4a6f86020bd45c849ab8bba26aa515c67d198527f633e8681195125a695492a70d624a4a2c0c1f112d10d0e1a185808fd715b4b3d8577060e1d5cce084df1cfa1faca4a476f85fe1dba4f8d7ad1a612746bd2843e934f15e419b81bb037e2744ae948e3895212c407c48218722269a3f5c79b08565c423edc35314e5194e38f9a6689f313e432985528bab63744f844ef90d65a7c07c446398a630b42318ab509de30a41a8837b020e68ec3f5881116f6201443598b918c63144a2a871f01b2136c2ea819f183117561829567055113be61684630fd62dec1b0830909de0dd41c48381070a0ec46328c1910422ffa277cc2d08c61fac5bd886b18c60c246298107156a51542ea80d918a21f7438f811505521e74aef860688c730b423181611851118e629837b2eba20543f48c2d08c6319473f8c190f9a2ffcb45867b32da311a231c37b2eba204c9978811020e30b44718c510a26129427787db16f621ac2318c628fb7144c3ed44639dc2118c97548e386f65d7496788532d3e318c51b8869171e5bb45bd47eb956a1fac62899331006238c0828c191cfe31941c4828b188d238e967992918ca39fc9dc8c188fd72ad406e827f0ad61fac62984a911c631941c489fd28aa38ac63149fd81fe041477b87571831238e25485770ad61d3c04496931d2e396430283391d725afc48547eb956a1fac6328e7f18320e04d328567188d1fae0838ab501ba0e24a2a8f2518c5186e479861b11c5056e1c4967702b50bbe08282ee8fb70bec0708e068e0f2d9412c81908da30e341b0827314de0a9218fc31f0fd5) (ReplayFast.packedGroup 6 0x9cc1be8bb31cce2154b1182ed07d50df6307836906a601241be8397076e21541d0823f0e82654a307ca1916e1089e31e8351157e61b409c834d069e1ea496682270c1e2ecc4b78b850d9e58f45a346cf98722dec9768c9a8c7b61b4113837d0c7a2eca307ce131765074e0e98b848c0f1e5c523879a873f0e7c3c486cf0afe183c2bb84a92ef6200c3e5439f8f121b3c2bf8bb3073e22043cf860f00fa181a3cfc389187a32741b1816130ee2afc17684dd305661645c283172c7d0e7e1cf87890d9e15fc3cf8c3d187264b4303479f8f121b3c2b5857f0f3e183c2bb84a92ef6200c3fe8b7112ee181a3fec36311320c0c150954b193a03bcbee8abe873f15fc367878917661e7c307857709525dec40187cb11da57cc2b584b5276a62344088d9d19ce0e7c2b288a716f60d8c55f8303054203bcaa547cb915a058455f85672c163014147963d18da22e45bd460f976657cc007860f2c7a0a3c6c8988d19311e7e3cf8bb28f132ecc3c4879f9c262e123c4cbb30d9e15fc3c188ed10a61e243cf9967184262346a5963d334e35323cfd6110e6a1cec0998577141225bc6688c2102c62994bd5478996ba2ecc367857f0f06200c02487890f3e33446108e1d25d91e7e024982316e22afc09c92ed168d1e263678bb30f06214ccb38b968f070e2496792c732521f2cd2a80ff0e6a3bdc09946cf8afe2ecc555896d0d9e2c1438cc5650f3d1b3e2b888348aff2ebc2bf8811325203fc47f8389176669543e587351dee2eb22bfcbaf1766616440296c9157e205c482838934aa1f2c02a87351dee396407f83e11cb5158e32c848b1cc50e7e6c88d8708ee3672113c37d072e1b3c1a682fb073e214c967800d2eba2d320a2cabf10d6252c07b85631a9233746bd802f02fa0d5c2b386f31b1a0514113838910062e14d3292cf33821e0c12a866a8ac72afc006857f0e32158c6a58d470a2e320a2b1d933100e224440192cf0ac60034017817d0de6089ccd88b85338208fc3c18d9f193e5d2c6c14783b39664a43c48c988e3321ac0068b7b19b622e4636457f90d62dc455f993310064b3c335828f0afe61646a7471799b664cc6bd46cf90d600345bd8cd10f06336a362c1611295183e61a95f31875181e0b08abe833f0d4c0cf45a393c600ba29cd8e50ff9116e6cf84358f06360a1f5c35314f50ef629c93e6874b15dc526404b985a2bda011cf8709ce3de2006c7b1001a083436283a50b46008c1d78a0480471ec4352800d041a15b41d285a3005e5a143848509077a58f4054878d0f2219844bd99bf06ce21ac36287a908b6020402586070aee1c941d395c907d60ebc011892087d7183c21a83eb0221008e0d9938f0352008a303c081022a181c21a94991cf119ae0548b11209510d607b866b086a1b3c6758fa908263e8a367d1411f4e105c89a4435815201dc21a8a3120363e0c7de82b9125910d60908fbf1f6e10d47e1466b815203dc4a58b1113ca41222d1c163077b0e943d8800d041a21ac0b0830a874b1ec4006820d10d60e9424a866b0d9e598c2d184f30d9a11ec0b0879b0ea6182409980811cf20ef2367c163074a19ac3d8800d041a1254b1e886b2d0a00bc22d86670cc21b34384808102f61e6c3a989031cf2181a335c717241a1b343ce43bd970a2e5c5db83bd16e1181e07b80a9022a54044a58b11207d0e963d8800d041a2884435861f022a19ac5318eb701020e940b080f70c0d0e9600687b1041a187c510866b14c60204b1e886b0d8a04cc0b185a3074a18841f786dd0f360d7411f8735170a303c52b8b708cd71ec4006820d144215b42c781150a8219ac303953d008e546cc6995e533fd19aea7e8a8301021e7438b8a6a8c0f25fc3038475127913de083884e801b1b3c45786670cc216ac33587190d8a1ea4497813902c20dccb4c85a30e1218841d2800d04c2688c3cd91e10efa13dc585895f0226208227bc92f0b461b1431088af0cce19842d587a902720dcc36787190cd60034130879b0efa183c2b6808b074a63cc0b08b3f04ba1b7450282750b1613dc1f7477d834e5554164400d8d9e003438c88af0cce198449785a32ab619ac1d296990e120dcc0b081390b561b143d480b10efa069c585895f281620823bec719115e19ac49786cf0b4618841d2800d2ab615b4b4c80b106e663cc0a5819302c21df43628b3f04ba1b74502894d21ae68bc03b985e929b25345a3816916b924be45786670cc224bc2d596db0f3524be45786610cd65c345a846cf915e05ac18386670cc216acce086cf0f3522be457856d316522beb3d966302c51b2e81a902b09ca40e2362c6cb31661ec4365820d0d8a67040b547bd915e5ec2365c92f0d8a2ddc365856d144258f4435867b12d23adca788b8d11de3c3458a87bd127e1e6c5cf816112f6252c5b44b9f91de2d745a38ddf172d2e360408969925e3c3438b870912d21422497d663125d2dde31086c10b4624ba5b4cb11015202047bb90430182411a365c6c32cc61ec4365892f04191b2e36196630d962d46ce0816296232c44b6b4b19acc669b4a8d816c962b1c547654b0b872228840b18b0b2cc60e942d186c3034e645411b478396321e0c1bd8b130d4a260c6d087eb157e2c545754b4d966204ca58ccb1904a21a945a682fb12da21ac5b84b4d86f60e5c1d18853259e5d74099816b1663))) (q (ReplayFast.packedGroup 6 0xa0e06080bb20ed093622088ef0039074e0359512836f2a1c839844d20ed061621e88d9003905c673c801c828b0f1400e40dd8a4e186a055c36b119901f61928184803b0c645d780ab02fa01f412699bf003a58f40a28170803b0bdc55f801d175e02acb42864d01ba06dc03e8c0512ee30c20dbc35b012e074c0db424d975e01f400e82f7157e1b140f7871681bb2ebc055807d01ba1b1412640dd975e02ac0be807d05ee2afccdf824d01ba33941cf8cda849b00745d782f7157e07bc4db8c95051e30c20b8cbb305ee2afc5db8389073e336c6be80dd0edd02ae00e82f7157e02acc9b960b0ace3602055c07d05ee2afc00e80aa8287041c28e9107211e4642055cce32fba336a03ec07d003a2ebc17b8abf015605f40a18d8d01be07bc6c14143803a0bdc55f817102862ebc17b8b112c7a0a3c5d8988d16b905c65d7801d05ee2afc6bd96c9186658f41478d87311a325a055c07d003a0bdc55f80ab2ee65f746bd40ab9b16007417b8abf01be05c203ec8ad176a01f45408303003a0bdc55f941f0db203645d985bd01562ebc5db93ab155a5c0ccf7407d85ee2afc00e807d01b2507c456817183de360203ecb8507022ebc0b8824d115a003cbc68817120a01f45db962f176509360b88baf34ce1c7c2b584a909ae699c2bb828332c618241269624850715ac25484d71dee0936a14892a82e32ebc2b5857910ce4eac03e817134ce12a43ac872712860a4405a8e8d2d7d05c6433856b288a1c4c37584d880fb15ac38f83090fba4b840408bfe803b01f45d7817d003a200c967817130b233920b8cbaf00fa15b40be8803258e201458d8bb3176e5dd4126873d170901f603e8803259e5b3c007407d80fa200c96793bb050501f61cd835706fa0c745d9801d10064b3c4028baf05ee2afc399807d02e2337a1abc3571b410e6e00e880910f6200c9678ce5277226045c293b5187e226464f437d97560bdc55f8bb5063a57f45d94357863a2ecc00e880502e2338a18ecbaf10064b3c1be8803259e003c14183070eae1e6c3cb85d1063a2a0447d85930c0206bc12c8632863b1d5c2d98baf003a200c9678ce5325203fc77b839c803b200c9678baf003a0c741ab800f06fb5e343998b851cfe2eda1abc01d10064b3c5d7817d176e1ccc5d6431d803a2ebc403880117660d5c18e817d176e0df440192c7259e1cccb278d9086af203447c82f726022afa18ec2f7157e365428e810715310a0e9dc8b84803b0a0c5d7837d063a0c1c3ab879b0f2e17441c5827f2e4a1d5c3cd87970ba218bc00e81458936272200ec2f7003a0514398431d84fe0c749dd8803176e0bdc07b8baf0d8a2ecc1ab8679120d0d5e2bb9685005e175c39786e72ef50c765d984a927762ebc2bb88032ef60bdc55f8357101a23e4403884510064b3c5d7930101ba0bfc0ae8da1063a168a1bec2f7157e203447c8baf05060df41d083b50aee12a41cd83070eae26d43cd43b586fa1ec40078283175e200c96783b5176639fc3998bb6876b0bdc55f96c106f90e8613f82f701ee2ebc36282830742054c1838b11015241248228081025e3dda1d0c2f7157e0df440688f907374c045d9437d86fa0e6c5da439d8aee0c1c3ab85052d4e26b42a68606873709fc17b80f7175e1b14b1e866a86fb2ebc1be817d2c7a00345db8b470afe2ea21bec2f7157e0d5c40192cf175e0df46d089e7276a32721bec2f7157e0e24575428385062e121bcc09932c105c6709817086a30e04c15434ba11e43d217bc2f7063300745cb42f782c22eba0e9d8cd105905c61268b84803b00740e9843502e1074e46f81710d4a1facc36419f939204ca0b8c34b17660e5cc3682f7157e0c040cf801d06f60de40b88bb7026629e4d1d92cf10a65dbc5879a3b102a20dcc36857906f609143e68a27170a0c64c2d801682e30dec5d98301033e00741a8839b193e360c12281711b420df461f834f01360e7442c883112a2598a0b8cbb330da1ec42b281d302e21fe21cdc301033e61b41e093bb14462e1464e81050fb50de61a5819f15510d461bd819f003a0d4464f8ce5048a5eb448a4351833e61b41e08a23192a32744458c6c85ef067c17b83b516b90bde17b8b85027e0074c368d83177e15e41c987d906a23604b1e861f162202e21a8c19f0bde325217bc35106ee0d2c5d982f706f209141cd8855100a608c0cf8b0086f30d2c5d982f706ee067c7718c948697237c1a5819f07420de464d43a186962b1cc364379959e61b21a5c01d176d089ec11809910121fdc97d41d3833e007464f8da11b1a0de44fc419f90160074c36819f187e279c61c81d3187a2bd41a592d883a71ec4113419fb0da067c4f381d30fd62afa1a9c30113e1074ec36819f072a14bc4f3839706a604cc0e9837b06a20da4d1d8811259e214c72783a117e636721a9d69517660edcbd6837b06a201241d085a106a50edec3689e703a75eb472781d316f5067e00e819f1dae33920cfc01d037601241b494a9157e04e445a8b8506fa067c6d0437d803a61b4b1e845a86a708fc3a08b84844f30e450b8c3c83a761b472489db176639fc5c2401d90162d1c00e82271769007650c8b7106a6074c1cb801d157e04e402492ed32a63a2200eca1916e20df45c2801d06a64b3442a880525ba5d44c118eb1012a19345df8edf0ca232521bec60f06d2) (q (ReplayFast.packedGroup 6 0x5d24153c09b169d05a6153825b047e2d245de816910723b245e242a784b22d7a150c79d0f361bac36e40f5835618540a9830904b638d419a9815066e233c1b181610c6a020407a9601039e1c5c2b5871f0f3a1e5c31086ad09560a8207ac081054e03d438f95c50e2e07e207ac081054e578c3ce86cd34de020438b81ff03f20a9c0c595c501ea1e74cc586cd1dd90a9e15384810e1a18fc08a4717944a265c240463f921223f42da4635940a634c493863f0dd618d238ac07928b6239c4c6434b86964622389c08104991c06a8582090ab51bae37288648413180c104467f8cfe29a494f46e7977e32f46ff8b3310ea37f236cc337329e073a368c23730ea1f44a8e452b8a561f62367c3692f0d1b161b889372f0d1ae604c8475018a1fcc3fa92cf100a16162c2815c81d315ac07441cb8aee072cb12467f89ca138c8cc466b9406493220acba104922d6a1fbc337065620ea1e6c3f707990f961fb83e4803b105400e4417882e0072209c413003911e623c801c88df11bc00e452d8a5a0072248c49100391046208801c881f103c00e441b8836007228dc51b0039102e205801c8813102400e4407880e0072202c4050039100e201801c8803100400e43ff87fe00721fec3fd00390fee1fd801c87f30fe400e441f883e007220ec41d0039106620c801c8c27184c00e433f867e23c22dbd85917a90a7e09c829e84e32b7c138445b88b6191a1bed35706f90d1612b85b686870d141a146518d922b52239c25708e518be12b862e8c9315dc62945d58aca2ac22b8d5c30ba90f162b883c48c8f1b0435c463db4a2248a0e2c33303890dfe43581aa840f0dfc10345b9869a16e20bfc16f02fd18be1c8871a8c3f13c471f45b385f60bd45b644d7a9e669641ae440d8ba622c21d4c013101d0e7632f872c867324a409941cb8ad63bdc2549a670c12135c9b080072c75040e099817d001d040686a99bd21690226080839d0ade5a4c19583352d2a022473f857b0672072cb6e96992cc61c043f5893502061c5426384f32dee12c44e84339820215ec1ce856f0b1e39fc2d987f083970404b4a808903961d3c1d4801d02161e4c19c8894875304042bd839d0ade28042c7439d8b66058a19cc1012d260ce4b4a80890af61d3c4fa856b1cb212a4a488a6e8557103400e41cb839606aa151c39d17910a6ed0697e283971d3c0e5897d021602242fd89c12d2a52aa0e5c74f0b665a544e09693066a0cac1318337011221ac15181cb0f261e6c38e829b29c24b0c1d441cb821617ec319871d03950a8e3299693066e0cac19a89c12d2a02244358e7f0af61d3c3b9861f05560a8c38e879129c23864961862f13da197489492ad23f646e490191e90bee5332317c65d225247ec0958fde8c3f5a4c1958335138202243a7829b2ece2aec3cd429b85361e4c08585fb272d1496292801c8c3704ccb3d800e8c331d2445e460fa4fe49cc8c2850709ce04cc017800e8a7f06ec1b1838d0691084e32c967c83db19242a941af952626140ee879c82b3033408887572815045e08b8a9302b206bc0eed53d087d06be06683f500d61e6c183811082b31e741838309035d045e0ac862b0c5a523c3c5810b02c2045c3ab82d90b56197c1c580cd01e60d8454082a52fd607b454781dd016e1544bc8411782c2045c08a8a130ad627242188a1e82b3056418383090f2206be0b0811781ee045c2b5864682b305840d7860f015a0564547862d071a05840d7860f01ee21ac33a8e350f2e15dcae2800733d650a410987c50da24f1c2a6853f0aa223a2307c9c908563962109c6250c5613c4cc0938105c623dc07b996b067e257c3229508835f197c10941598c4a06bc085862d019a03640b08159085601ac9a8811307161dfc411415981fe0fdc05a80b70c1e2b6c58e860703de200c96781588c1f443488190c921e24fbc8704607959a260c5604213819a04540b087e701e501de307800d020a181c03b9929102220141098bcf2fba2ee2109c577001a0e042b584a9137600741098bc30ace02643db4213870204141af945514b20364bb5982b16e501de30381610aee00341c081050c322b0c56089c913761594236801d3252396c03b87b7102a0f84baf8095185a1fa4cda8213047e16d41b199a526162ada307c00d020a183c30c861b02c22b1230dc57702c22b0422384750f4e64a41f08811102a21e477087e92fe6128ccd28467156a14042818ab70cf60b7c1c68bba8c330584565460f801a041448980df3252204440281ef1785181e006800e8c0301dc00e45ef9dba00722dec619185a2fe22d1d175246604947f5429f86d60a7c0aa40a38c1a01b405145a196ea4332141c283183d15fe3dc84fd05070a0cd0244fd89fa030405d8f8089fb15fc09684fc8aff3e9405f8f76825304a4c33427184e2313227eda0b14cd012e27e804a88b717eca4e8371126e1b9c3e14451a1be630c818444d84966842221cb49087b092c5cc443597422e644c18ba6807b00f41cd43e3945619fc4c743c58e1e5e7a1cec39d025e2a221dbca55076e04840958fba876f44e488d81251f490d761ae844300390ed628e8da287432e8c5d387c117350e7e228981a873b40340938fba87374f7c4d583da86fb4d04a5d823286af0f8c00e431d999e0f7a18cc62326890bde64582f1189d0a4683e80bf245d) (ReplayFast.packedGroup 6 0x3e340ab837531fd06360c180650317441c09590b0830751e4072412380e261d406283950fe64b3c2db40e580ca04dc043816b092a10543a781bb047e039418585b306a21dd41b79a6930ea00e41fb40e5826e021c0b58495082a1d3c0dd823f06d256140fc85db031609dc1a8856f138a69a4bd596990532039439e8ab908ae17143378237012661cc0348775345e04bc09383d51f81019609b808702d6125420a874f037608fc091830b06d201940fc82991262060a032c087026e05ac11f84950e9e10540dd812306160c44ace82e90b1a162c1b4804d273a47840328067033e068448f81fb046206340e88133147a141c2a4852083a304dc043816b092a1f020d0c37f06d21714b87808b26b24c7c4d2833b31a226242a9870d0e3e25620cfc1bb072a0744085891f0bb226ba091c183033e04dc043816b092a10543a781bb047e61849ce98d511ce0aa409b808702d6125420a874f037608fcc3088e7273a63542b78369040a01344e281f903fe176cbd5858b2d320004ae0829f29c219bc39e822d0b5a19042a984b309c206844de879d08563334631804f07ca21cc415812305663f040939018824702ec09195d720990ace043813702d612541ea8fbd05663f421eac12709763eda0d0cced017669dc7f4419f826e021c0b58495082a1d3c0dd823f33d64e74c6a88e703060dbc154962c8307021c09b835102d5021e0b5849d07aa021c0cf94890342524c03c81632712311c498830b0305067e043983107aa61ec099849d026e001c02d8061033e0c2c188849113fe1e3c1de889d0a33058cbb683de89fb1f8487a4291964a28fc27384e322fd067e043805f00c2016cc1883d530f604cc24e8137047e0a440c1819f082a08dca8e8491820e42e2148c3d5026612744de8290887b67ac11b43d58aee4e242c74087826e08fc3cf843d010e0c44248874f082a15dc42088eb03760c2c1b483110aee0e943c7858f06ba62bc2b783d527ee176a248c62d124e23ac4e483a51c2e0d7429083d526ed10f611f81370f3e021c188843d0c5a281434d824c887b04cc24e87c0810f1e7c04388eb05450a463b5873f21c506864de831102661dac39f8290810f11b43cf81a1010e4784031947709010aa60a58480834308fc2368283196e1e7c05f80c1026e26f40c1819f16063dec1598f7913ae13f20cfc62d140a634c3cd85191c2e1baa0c1c137047e2cfc1bb874e826f08fc04082a90c0216543cf8183026e0a0c7f395c31fc6103c1fc8feb2b363f9209bc13708de10f209bc19f06220c2c1bf860105522e640d08a5f1582149409b443d8102165430090128343067c18881830552068439e419f8616067c0c180810b2a1e7c300836b1d2611e47fa88eb1f7610f40a28105171110f60828b868307060c0cfc7eb03560c2a0c1c0810b2a1e7c154823f03060c44141808728ee0c444758480830702042ca879f0c020aa40c1830b1fce3fa4248846f083210045df8feb1fca1884a104183810216543cf8601055208fc38f818305063fa4c7d851b31da04ca0c1c71f04fe12d42ca9753033e165430080810a364034248846f087a060a2cac0810fd60c4424c87f106161654099851b0c2f180480e4595aea61c7c2b5823f0ca612a4c768a1f0d5a103414b95e5014a1d3c22186d7185a02e20c1c77320323f242e58183103e207446d88c50e0a1654371861720361e3c80a47f18c02020480e87eb0622126423686010552146c29281330e7a2e2404487f1049606845a58bd106de22aa3f8c52517351fae30082a930a91f56acc86c7046d0aa63ea89bd0b6632dc176808102921fac38f87f126e20aa4206879c8fe32e0c30091b109b604cc077851b02122af47de80992c8251dc7c147eb8c0205243ea85b305da0204d078b9b0fa314943e847d5848a092c4de85b3196e020411f860105ea2d0c5ac81bb06d21f542c6901d03ee146c2928133143e2e223eac6010102404c23781488b6716cc346cb8305e22dba1bbc00d13ce281431698d30c46249c3469355280e1f5448599dc85670acc5c18251171d0d4624a84150e9e0d441288bbf171e2b241bb8aae86a310d44cd83508fc343ac27290ba8fb73ffc1fd900a8fb3407c2098ffe8fa305147fb47cd9fe6104c80247cb847e68bc3e58409017640d22ddce37037616ea3e5c23f345e3e541fd8f9286a32af45d28b8317320d7c1a847c1b4a609445f7988f171d100e20187c121ee100487747c18832101c8754403a1ea43b420191008f73407480f840720151ede60c8b648f3f08fc548478b8e9e279c59f47898dda1d9a3b7c76f049609145fd476f984a090c6434415940e10523a7c74f049e09445a2474f94922e8239fc73f17221d0c5f64749808606120d0c00d049609145a58b61179e2b0cc0e8bd1034202645dc473d973609445e54733824a413a396d42f07c90ae61de8a3c82f305e415c88e087bb001c1ee471d92aa1c7490e84eb246d1c7627289728e37146c54a4717a60e61d233fcccf2635183e33f860e8e0f1254510463f91760d7230ac4812a7a0d72255c1150cbe502c719428b967a1f84635425b90c24f441f2416984b605a42558c2d0152096405a828b0c7e3dd430a8495010118fe05a8c2d015211d481b84950c010a2e38381ab070a0a2a30ac475206d12ae0b4825b047e05843838475070a))))) (q (q (q (ReplayFast.packedGroup 6 0xbd40828135026214b406c95111801117663e8ef118fd100e74180550a360d5c87640b98172058a079c57906560cdc0e785db0cc61b0c4a187d2817304dc07993ab0d16100c04493bb153611749d5830f119e02e222ec08527561b1c3478169010202e42b8883f02e23bac9b040b9984602e2201c13702d2013407993ab0d16219c2bc87ab08060024005844b2cd613ea201c1370206041c042851b1d0603cc9d586c707b20f549e7919081e704dc9d5868b02d2021402684030ad6219c9d585790f5612a454d87250d2e1c04225848700121c9c0794403826e4eac33d80850206221c2f7415f83761fec1194153b02a187a07ec16b071e05a40d580e3010a054c3d880fd02ca0d941d88141041e268c33c928723fa02fc060909f2032642c882414182d2021431683072fbe332408a80b52185038e0d581530f62100c0718601134619e4040901881c7100c07e814102d6180411f80e30102332408a8fbc828306acc36840302a603f40a09661016a43540b4815e8283100c0a08c5518e638bc65041418806054c3d880fd001e05a40a083ed06ae47b2201c0fd0a4a146c657416da68209320afcc7318b631545b181070ac21bfccd886a102bd054e0b698b5041a61b40b68c5f18b205a44a9816502a6268c33c81391966149c1dc80b5220905b6106986d02da003462c816901c505b609b820d30da03f40b68c5f001e310c62c8cb3094a05a44a98511197619e420197430e6a4e9a201ccb5016a090c86c416d8726043407e845d099e1a4c05a857b080605b433385090ce209ec3eb85410f7a1bc20b6c6df2cc605a40b6440387da100a2bdc6c1316503f607e93bb041903f60d587b10af602244d1867902d60e3c0b493a92d224eec5b2899f0fae1cd42ce80b5026e18a486c90fd0dbe090c07e86690a2a305a2cec0b5171644122caca4307bd07b626695b8812302440f645818402175c2c045498b560baa019c033118a4cdc40e971d079911362268c028a631804cec452b8a6214aa29dcd411a2e661469f45318fb6102400e92508a57407492f83ff24e905e62fb81788a5314a49298ff50812492a294c529003a0ffc9324529a0020fec8064021804224eca4845218e7625d21b4d39906d214841db8ff52b4e0fec800452188020aac7f98fa32b4e04847db44bb9162134424ec59b0933099c0089360890f12a42bb86ad0b36099c00893610a0614043b19350883b3cdc20e8f448887121c2218411081e3faa243d2111fce105c91444439fc61074909440ba30246242028fbc87ef0fd49a082e287d7166c315875087ab0f5492d83eb24990f561ea83eb082e0fda1eac3d507f60ffc80a43fd8aee52647238a3c87ef1f3480143eb880e102c1fe8ff687ab493c937801d20090eb65c78aa11a56195c60940918122154a1cfc73f123106de543839f036d099e2ce844a8393072455a865904cd0e8629587d686d304ac00e841f083644cc9cc913a86a30d4492f928b082240721a8c35124b2106c7ff43518556007480942ff8eae1dfa159c3050e3e665a153c51b053f180409a4299810a5f2214acb23195909de0b4819084d70bfc17b41d98f720764204840b253109063439907110a17ba118c1bb07224bb424341ff84aa0e340dd836308be5c2409d99eb261607e414a962883b3402c93b841f24e907461b1996e836b0caca43419f88c243820c1d16b09ca47c20bac47515f904de042849881fb11d462b4085892a06ac09b8169009a11b407e80850772074433d8182810b04dc0b480852f9d03f624a808508da03f45b283852e920a9c5de40fd892a021409b80fd0f6208b207ec17501fa2f820bacbbd169e05d45f1417fa78221da0adc5b51829021624a816502b6067c24a8137047e0d94cb7838b009a11b40d581ff04621ea402096992cc60ec42eb864d16f21edc28781b5169e2f7c5de818317c60d5404d844730b21a0c34287a30712584447288110e6e01cc41780850fbe0764135817e846308fc0ff822d969e2f8443e8bbc83ff06ac1b2996f08da07443bb80b516ca07fcc6483bb05a217220ffc3850a7630740ae881125ba07fc45385310aca255c57e41ff98ae25c4622419b87220dbc0dd863082b712545fe849503562de424a819f041a04dc178826906b21e8408293b90702081c408881310f221240ad82bb033616a45a741d1871a0e620cfc49508da19ec0cf869303432d944a48bbc833f19ec24a846d03072ef40c18be2831b2b8c6588183888e29820add7f3177904de24a816a82470e440dd98b081d715dcb1940e58a521e2c0758ba7168a0394c2c881110f25fcc22140eb81ca019459f83910a521e2c125837b16ae058c09c812316a60fac17682fb168209cc07596ed06d604cc5a594531d0e1f1439a8a4482470dec1808d31224e214c3c18b4a81cb1d3c294878b167e0194072824b16ae2d540068b53001a0c04af981330e0e0204300852d1fe2056c189816301fe24441d640e58e9e14a459f8065047e03941c88b9b174a0034456831302c60dccb4c96630e421c3c2d88509034e08dc11a8a11067a2a5c67887650cbe5004d3440e5896a1d3c294878b174a00341d081330e0e058c3008081096a09043e88b98810f5e045ed406581ca02540328137010e05ac24a84150e9e06ec236823f0246060c0c68f8b018a3e643f98121259e) (ReplayFast.packedGroup 6 0x1e6c36e8793074e05040bd894513a664820a0c5a70f5a1ba44d8413781c6064409a890902d606ac0b481410f2606440b581690356038c09a8141010219a410687b1026e6774bbb807d07b60d7209bc16b032205a40d580e3026a0504040870b0ae204dc1ae41418102242408783630c42394424785b502820ec419b817503f225942bf4175829602d45458f8b025a16820a0c4af01021e440ba86f1067a0cb40fb814b016a136c1b48a8a826b038c0b5819106c606ac0b48141026a1884313878f0f2229b419e81bf0e8d05d6ad59947328a0f3c0aa413582d606440b48134828305ac1b181ab032205a41d89601039e651c09ac1370dbd038e0b5810f032205a4664811501c604640408fc48233021448d40e3832205ac6648115023202140d58169021e05d4ca08363031a431431686dd0cf619a4326805501c6052c8538077028232e4bae881125ba04d46228559195904d61068359050e1eec2b28bbc81c701540c8816b02d2043c6648115023205d4326820d06c606ac36c83b105da050465c975d0262204c06c880102aa04d42b98513198e038c4808c78831b4f84c8581f882eb021431686dd1f1a1a6c220411980aa05ac08780810a363ef2071cc452d3a317206dc16b02ca043c0c8816900fa036c2708cc9022a1c0c3b5918b22d23f0c05f90c13216415206dc20d03560a5406d8c8b19561c6464040db83221a94106816b03560a541ac8165021e1e840e3839702321bec709817515fa4ee417980e33176159422385151032038406d82530a6a1ce441e411982d6064435281ab052a09a40b2810f0232071c1cb8cb1197204149dc84751cb6204c0c698bb1092120c15d420fa7ba0cfa060c0c100e23f6405d9052823309ac17b82f91959043e087820f02c206accf580b512ce052cace8118841f01040b0822c821f0584300819102d2021408741198c0209dc08c80850321030605e80c10e6641aa08cc071076e030413a410f80e23bb4545814b14b6030409590a881632f044c18bec810709640c8407d826e0642020c161032204dc09c96630516058413b83650aea1f0c2eb87a90f6208341c583b1032206ac08c850f067a1984006804100fa043cb36899880fb0a2c0b081ab03220d943d8820d2cc609dc1c583b1023204e42ba87c30bae1ea428781c1040a020c0588a9080830a2c0b081ab03220d943d8820d2cc609dc1c583b1023204e42ba87c30bae1ea428781c1040a020c330800d008201f410780b1151501f609c83652cc615d43e185d70f521ec4106838b0762064428781c10cc21c3c03e88970b62029c3be843c808301042ba87a902726404130844b0afa18e40d6428b8aea058441a425f82d2058a121c4b1147909061b89645267224dc37288bc840f0f8c35a41d183a2081c92f84172531081e20f801d24c107463ec901c82af106c20082ab1fe5054e0a981571e76107c7124157883610647164153883a38a2078c74b060e0e2c1b0871f04e62a043ee82b301e21f9c3ce82a50eaa379cb39958302a616ac54785510ca25e4207ac1690612285431a40b9a30e139c94040779c2e0a82025c259010a04dc300800508da012c03b88e5018a1fcc96793b9054e032405480b906ce5a1404086cd1eea3e147c199eb08260e6c7bf40c989ba2a3a05cc169000a0214300825908da01dc47280c50fe64b3c9dc82a715021fd44028acd2ea20a2c68640778096096404a82071845012e12c8085026e180405a804b2c7a02a40408f991eea14b4120404b84b20214300800508da012c47280c50fe61fd4967880500ee5d449da8cc480ef4ed4579404b82d201dc1788a81016a09640428601000a11b402581d101023e642968bc101322bbc4b88b3a809709c461685bd00966164298824310222ad44b08c4a80ef096404281370c0200142368381020a055c4088815102620143fb880101920314267824100ee09c416180f504be2cf45798afb0f4202e212fc0991b9264dc6794241ac7a003456e4077810a04dc3008381020a055c408880508da20543fb80c510262004267881904be1ae43f48077194a37141208687235e5dcc6d884690e6a369c1f08e5880ef021430086b904b201dc2de8ca701ea64dc6374077826e021403b425f84b204dc042825f163e2b9c03bc24100ed097e09b810504b202142368c2d1cb625c4b1e83e106ae2bc45778ae9119203d42bb84a315c2097c28040b986b202e2178c259010a04dc300800508da0a9c472892d2c7a616440a87e914e2616440a87e91022201430086b918ee34ac34391af2ee611a42f787351a420f8472c8d22854f2c1c35c8d2c84b3058409b420786c661dc56c86c303fd03cece88be281c7041405c94d1339902e613482f1040d001605c89e7000a08343d8808502ca05ac12c836514366324664800f05da14e415340058172279c04280e30aba108400796610d2605940b5836530ee0eec16980810c0200140838fbc817302e409b80b5010a100c0428601026e02e40b0856f0af211b404493bb0782117424393b50a622054409823f04861fdc40080c5012a13ec2678d0f01e63042267c105099d13ee0448137017205842bc846d1aaa30ac079c94901e661f2267c52d33e1121e3008c8f18ea14b417c8bd327711176300837b2f2a5d7c40a8813259e091412587f71002214c062809508ba)) (q (ReplayFast.packedGroup 6 0x66401186c50bca180c53f823d0266239c083915922ea3ed48a785c303e9008e0c680218082002c079831305ce06ec1c8836f0ade0084473893f04790086020836f055269a2005c041001603cc01083c906260dbcd34809f0ade311c09c8023005a273c4fb402d80820dbc0059a69027203cc2b78c47013e008418983c90046262c099999900820b64bb8402383760e4418d9131004600b4a2d81291fe100b61c882e709021d9c4738150804744c44e791790242047a010c04100160dbcd34809f0ade311c1c881bb1cfe00842bb8a65139e1d5c2838a0907d201840af8067070e095c11e849b2bde0d72010c0411cfe0dbc0059a69012a06ec1c880f302660084016994b047e095c01180a1018d00b641286470469008602080f302660dbc2b7800b34d20254623802100e201e4091823f04ae02840208e7f0196008e3f992cf347664fc5d3402180820dbc0059a69013e39fc01080f3072206ec09c802d25d207ec12b804f0046109403780a188ea11fc5df406f876e229413c83491c4e3ce40958ea2804701041b79a690266146c011806b1399013e020813903760dbc0798391001615bc73f802d25d269a404f802103f6095c12680a1026607642c58773188e0abc1028131069209e40a085990552013c08e806f281e089430e83310dc205520a0c0411cfe0e44847823d27364c6c1ef84c9058a1e72098ceaf025638ea050c9cd203a3d548a28349058a04a2016c0f302660dbc09c81bb07220c6c0168257068a02141be851b07a900b60208e7f001615bc623836f34d20e44079802d0142043621f8170814301041b781bb34d2027c73f802103f615bc623863f02720e4418d80a12a1e08f2050c04106de162c0999a69038e18142c88161093627cc009806b0966120425a84db0f1a273405084e702424532050c16522ad008e1c8836f037604e42cc827900920d22010c391037611cc0f985c526b208d2005c13903760e441b7831b0042008c005800701da02840228039008e04340fc820133ba05040ba8131096606440cdc7930eaa05820c8c0410ade04e43c785cf05d60d040c8819b0b160a4a0cdc43b19950646b8593832d5504c61c8875702621e4a0bac0410cbe0b4c16283490a9603ac3c981598b9e243a0a0c0470072001c0a081590f2d04c60dd813082830e440dd82e709be1d5400381610263191c460402387220dbc09c802302820084011813903760e441b7831b01e6039c0b58175031a0434100864701fa08f409988e72baa3bbc666988109ca04c40978fc482cb05948be418d81e651e20bac021004605ac079879d09a6133431f9479008204e40dd839106de0c6c2b7810d0402162ca5b416b92ca57143ce4165806a567a0aac19d0b864f6cc37402d837607ac0cc931b0469008e02081bb06de0e4409c816506920b140108231281e055418d82af01e615bc10294790c5e00b401185410b1613543c8863e805b56d44b28792804701044208ef7026612d41b781c70ade04e410094b7099a1e4c66584370856116c47b804f0c3a183c198863b02ea172c0b781a303ea209c54a93370ef2008c371802d079a3ff20b2c04102aa00841c880f306de06ec2b781390a960d04000816509aa51e43178581026d05963d78341338e06b4a02854905d6166c0c4875702c34d8c1f9817082ab03cc1b781bb25d205540b083de82ab0084974839101e60dbc0dd81550f5e05942d581618bb205820b2c13906de0c6c3d781652a7a1e4a0b2c8f70819055602084cb00424ba4a9e813903760e441b7831b055e03cc0e3856f040a0d24a0782c51dee04cc0aa81650b6a1764a7094b70cde08f431d8ad32976013c30e860f0b1605bc2e58291066205ac0fa81758be617dc2fc927a82d72a540b585f30bf2401a0b5c1a3104e20a43bc88710dc63f0cabb900882cb06ec1b792e901e60586a3c820082ab54f41b7859b07b639842e294792f0d008609c81bb07220dbc18d82af01e6071c01080ed0142011401c8047021a080433c83130b8a0f24a9686fd2386469490b8fed247e17b43f641518c0608f20a0c231280a0d041704137837658ac98541358c6e0762010c0f3062604e40dd839106de0c6ca3c810d00420b841a0823101fa0f241899999026504c68bc84e52449043e24d8442821b2eec2d8866915b100861c880210c6e01240209405019a2a4c0799479037604e407e940b114a5754008824d02e208f49cd858b09a10086a0280cd152603cca3c8391037603f4aea8021047903f6020836f0ade04e42bb88e311462c22010c04106de06ec452899304021714a7080fd00424d6207ec2d902ce4f72079c1610081038e1ca87b481b7550c5294083800e53ea03ec7270dd50106020807d045901060b5804102c901f60c8816b02d20d8cb7780db07160594087807d01fa0ee4c6493bb0ae604345b282ed00aa0e140838131010603642da815503ce0c6a041c19102d605a403e816501065bbc1dc86db0cf6068423a8bbc80fb01f40c8816b02d2036c0b296ef01c603cc5b240e387160d8c0cd81bb04721a4418d815080fb05ac06d816507165bbc1b181ab032205a405a99eb00fa066c0dd89670d220c6c47391e10b6a16c4033994b03f617840c240db832205ac0d580e3061e233c06d40e382ca06440b5816901c6022409a86630cd2242409b80850c5a) (q (ReplayFast.packedGroup 6 0x58f402040f9856e0102076d3ff0081036e0be804081af4eac02040cd8aee0102063c56b0081027e2bc80408127163c020406d8b1a0102034c58b0081017e2b78040806f15b4020401593920102005ca7500810006020856f027206ec1b780f3001600dc02f98f3000269a42cc801507220c6c0d3827915660d242a591ad01ae0b7c7899943079100561858115055100060798001062600dc02f940b02660f24ccc4001808215bc1b7805f31e600dc00580f3002a0c2c1b781bb02720b240d3947909e200040dd836f0c5e080416085d90bae066a00ac041006e017ca05856f06de63cc00580f3037604e403485b307220c6c0d3801505ae0c842cc80db043a01b40b5820080db010449c99f902f6024c07699dd0f2d00561a0800109e20b940c4801506de1764010820080d300dc02f940b06de03cc099800b037604e49a0871d0c1606c416b8f011e0a139475a405f813e03cc00581a50b660c2c0d4805f00d201b4009803702660dbc09c80c700421c7406d87712b761eb49b3409f8016017c03480f3034a0c2c24040378082002c079836f0ade00dcd348c4729be027c0d280690616008204fc0410b32299425883fc806f01040058037000e01b403488e3147900de0208037001603cc1b781bb0ade04e4c79859901b6095c10d80cd013e03e427780fc813f010409c836f01e6002c01b856f31e6166406d821b0aee027c06681bb01da0114100810f26ce261c2a587ad07fa141428099dd059e05643cc410f8376080404f8257068226cc13d82d50592069ca4a86c533ba1e64b88842b0213028415140cd8626033416a805281b70dbc0dd813701da282a066c31303760d241e48f12813f0b7ca318052806f002c00998310962033401b81b1013e0b44029409f808215dc2824037808215dc305860d0a150086a3c8480802b4d04086400b8082002c0798037061a268400a80210376165c0298ff124724d44b0b9429022a06b491289c9081251e424a80fc806f005404f85970082002c0849429280a036c2bb809f002a0084079836f037615bc2c79479006e03f2084c09f002a014ec4088dd025e1f8a01bc04104ae125408488eb33d6120401b80528213010424a8257037638dc11b81fb1196177a06dc00b022a03cc099809f002a0dbc09c8481018e036cc478b8310d22db206dcb8110d2694a063c041127656ec4c5409f801603cc185408b939a01bcc518fc480df04ac092912080c726bc8f040378082162ca3c85bb03b623ac74d88e30a0900b60839162802b010400580f306de15bcc31801531e6016c2d9830b0266041c85b402380c2544a00ac0410016618c2b78577002a00e447185030a3e163a00ac0410016618c038802101e60dbc0dd9a69012a008c11f82572912018451e84a106ea0104283873506160ae4236802d002a44c48bc8121247100b65c78b7b01961fcc4238924802b1a340a482fb002a2dfa011c04106de69a42b7990b0aee002cc31802101e606ec09c8237046656fc19a833b072a1afc2a9806114ee12bc28393150616020402082b9086e125498d8a5c8043002c0108023005a010401b986300f201844f78a3c805b010401b80f3061a26841b78af500f2018402740238082008c00580f300420c344d0836f15ea00b40274053808215dc12184812c4a03e2027c133022a1dac38e402d808258f42bb802d2fda27bc280402d808215dc3d4856f027204342798e5934e613e400892e28047010400580f300420c344d0836f15ea58f43d481c70ade04e41f08023005a13cca3283d1084a013c2bb83e90952154c9b2805301fe4d44d34808b2b7e1ac472d8bbe80a70aa4228404f861a268409981150ed60e7c02785a30bda4712016c0410046002c0798021061a26841b78af5038e00b42f2859b0bfe18241f38133022a013e240818f0b46338439f85c322ee3fbc8e2810903e900b60208023001603cc010830d0f5215bc016857707d2013c4e5872502220902027c0410aee1ea42b7813910b612a41e296b50aa605ec2248324805b0104b1e8115268a120400381ad10b60f140cc94790d89008e020800b01e6008418689a12c7a008c01681e5021d00b60208023061a2684b1e85ff021d008e020836f09e65ddc1cd40218016008402089390c1217fc0798ad68043010449c85a52d3e13cc2b796f12c8e58f400580f3004204343c885fd11ee008c59881148047141c66681330a361c6c1ff866a8043010449c85a52cc65a7cb1e800b01e60dbc0dd802106160204ce3862501b669a43cd81f30da1008601b969f00b60852005c04103760e4400580212d3e24e42798023006e67ac11e85fb0c0a0432011c0410042002c49c969f09e6598c0f0839106de06ec277876134d207cc11a9357024617ec08640218082002c0f08391027206ec4c380f306de00840119a690b32018c54e81f300a5008e0208391027206ec005898700420b640f0963d06de15bc01184ed0d3a17fc11e95d51cb20842011c021001603cc0f0813903760e441b7831b00465ddc42d819900822a4cb1e94790d8a0104016849b2c8a07741f388a4805b01041ae824d07366484452402380820dbc2b7813904210086020800b07220dbc0dd856f0272008462380ed04210086020800b2c7a03cc18982e710ae0f241b787a9027206ec1c8831b055e071c010823110b6) (ReplayFast.packedGroup 6 0x54f410e908f1106257408e41b184ba5ddc0f8863e82db18b400680850722000415c97db122e1c540b6823c82b7021431686d505321d542d597db02b6190c10c825d072208f4a6f816c81eb42bc870812d220503b607680770c5a003404280f50b3606c4c698e6105da0c143ab82cd058e003c0b193892f62024c66785d90a8a08fc36a89b1181a25aa0d8c0f50b3618b4042938905021ef207ac0770c5a00340429389012603d42d387551cc21e6c182873081eb0334bf340ed801a02140b1805f0502003c042805f050201dc316800d036203b407a41b19ac2355c6bc9859094a1e8cbc740f5836235646a880f519a506c62b281b11ac633642528513088e03845ce41b18aca06c4c2c84e91022321c43c80012fe630920d8c4a508fa616207ac84b0e9a2232076c305055101de13480ed00ee022c042828100be005407b80f502c501de042807704d203b4140805f0332033430c834504be0a6433d81b10e6a0ad4138892d0706383c3e742b5810a078421480cd0c320d14140805f01520fa400a862d04ee0e9c71a863f292667ac16d902884ef02140a94219965a239c12641019dda040421486cb017e13f2080ceed08520402076c62d010a01dc13b889d13fe068c15a80f501da188cbed851881db0ad4316808500ee09dc44e89ff0346003412b82b926aa508c27887712fb65ba407683df0daa024c26c82230432151ca3e42b98d22192a15ac62d010a01dc13b889d13fe003416182570572634c9aa82b50c950b0e3168085001a046414c804d1c2e188c33b85b109e20004376853f02c509de31680851cc21e6c15b82772fb668f4a9f890b0572385a160c42909210ae60b4830a84ef18b400680850b4e1a4413b42b78c5a0034042835d08725ec401185a704ef1b541a296d884d30454316808504d20fd450e945b049909a6042862d04d2618c1ae4269810a398400a9429347901de316808504ee09a415b824d057605a403b8153022901de042827703320034316808500ee09dc13482b7049a0aec0b4863d047e39842ee82ed057214f4bed804707a6169c1db873102a211d45608bb909262e6215dc62d010a2a1414c42b984ee3984134807702d254fc18542b7810a068c00684290016003c08a80b5092109a603b862d010a0d7421c8061056e1814134948929260c2c0a88162856f18b4042843906ba01843f2934502d2054a13bc62d010a09dc14087530fca0ace0b4938884ef50fc042862d04d222744ff80770f1a068c9c4816304ee283cbed83df2d9a136213bc1a306165db43ae40778c5a0214c69879b05660a044ff943f113a01dc134816304ba07c636a826904ee07c4a9e811c856718b43cd8085018e29ac02f860904be1f92154d8d30f361d543de42a79f263e641fd8f94854b1dac30187670dda0b82150c0db02c50a564dc8d728527041c0828d32852346342079192851f17eca2b428b8cfa1a045794287840e443a140c0cd012509ee132896304c509dea95826284eb0154597426982d21b72121c09f074107d605b93dd0b5d06de0db8b4880ff0cec03f8242806300c4811927908124a6a018c0312046007494d4031806207d47b2926303373afc066826903420024003936110da166c1eb84c9033507d67ab8f1d0ba6243a018cf650c023fec718803120421774bbe83db0012001c75f886d03e900c67188f6500624ab4135c48d0c12240c1349361000e0682018c6e3202e1e047188f6526e23f2c74c84b500623eac75f80cd04d312ec9cf425987de0fb42cd83dc84a7041457f42438626267418840d189520342120c08329f6093211cc239251640742029274847308e420d840924d908e68058401202508c632f808a845b08e41168230847308b49524231a5521abc904422d845a1a9c359920a845b4a9c355920684374e640ec41ab99123214223846f06ae119201ec479007a08b40998153819a03a69c48092810703a4041936881d306ac75f80490952033406381530aa612741ed88b1000e03a20d5d39907ae125c1ec859b2e5e093201ec22d007a06ac10d407b819a01ea0d5c0cd0356093424b807b818e01ea0d5c015273100f6007803706ce086c0d587c7007a197c1db422d8a360d5c932421b8102055e2948157042b14a410a8ff707f2400a10ac529080a10449264211972a2e0c5c980651d11083631b8a2f0312108a102d131024245e2074c0c701d2054c004885c84034b3469f41fb86f221dc43f92cf101a16120fcc4a9039507d606684c8831317440c4879683e7114c5df404184860102078c0f1008103d607a804083d70ff402041e7a67601020f2da730081078615c804083b718d402041cf947a0102074c0e90081072ea85804081d703ac02041b186ee0102051c0a30081045e08b8040835b072c020403d807a01020d5c39b008106a62ad8040834f59140204103820601020d1c3bd008106864958040833b1924020419b8d5a01020ccc3a5008106464208040831f269c020418d9cde0102085c10b008105f649c804082f711ec02041758a5e01020b8c28f008105ae140804082cb28e4020416195ea01020afc4770081056625f804082ab3bdc0204151926201020a4c9e70081050673f8040826f219c02041319cb20102094d1b10081048ed338040805f00bc020411db4d20102088d7710081043eb42804081fb)))) (q (q (ReplayFast.packedGroup 6 0x464c21691870bd64644014912110be4cdc46293c3003a3f1401f9193232200ac8c68045086645f4096917910be21849e8842d230e17ac28e877b07ca467402c885122c100a60139157008a00ac8c6801d1f8a10b48c3843322fa464401f9193007201e4014851d0f0e076c8bc829d034100a601a85eb0b824f0c9ba88c504fe4cdc0d083cd096a144c02a80f6804f00747e2803b00b50076038808b007e464c015918d00e200748c3810d23220014a9e919b00a2455c014812f11ae231440e88b7038e009c8b589d904c9014601f919300564634038801d021a17848c8812f0dea45e2022d191007e464c2098407083e01448be403f80564634002803f086e126a01fcfc5005646340028ec51d8e126c2159191007e08fc029812f13b20994131804503761e3c0ec4045808a461a00bc09f002d00fe8b5803f1f8901168ce850703e204ca01fc08b004f02ec013402b814200fc8be80450056109c8c394fd1f8a11b4230808b232e430c17486c9018100ae23680450056093450e805b91ce430a015c045007e45f4214802a80a33f14a7c9186807f0284015803f008a430c02d846d034610bc0e7919107860034a4994892242072c82b84bd089e0ed46d34045810200aa01fd0c3232600ac2368291008a00fc8b5820322c217b41e180a132561a94a589056808b00ac8c3804508c2415c8cb90c3017e45ac11294d4808b11b414883c300c6430a01fd191055600ac23680bf20ae0f0c6db843880573f1405e905721860ba404540278056415a00ecfc5232204ac8908fc52322107c00e919d084a45f40159057004e3b14763805300d201b401f91610bda065c8cd86e5008a13d40f68552808b07cc04790c2807f007499a919c80570ba4861401d8856464c212917d0b8210b47e2802b232217a43bd808b003a415cc3788c5266e0f3425a81de803b4644215919300d210b4212917d011617a439a8fc50056065c8cd803f22c24d044d6850500a6007414e88e2807f3f1401585c10bd246443bd986f11861a7c0cb919b01160144a62946901760abc02989d9053a0c2a00ec01d0856464c212917d0b8210b47e2802b00a6464403780051d8a3b1c0048007007e011482b915703e607dc2a9919d0bd21dec0cb986f2336231414e84cd103a03dcac988b701e655748b541f789ea4d1a0f9c00527365a6c8cb91950d4e07ca00ed191003a2a0c8be841307e2464a00ed1911f8a007420f917d2326103404541f189d6138c8c841eb98ca092c6b941df8296265a0edc055001e0ea445698ea805f04cc017800e83b3058c1b782b0809f26f4188804e839b0b9ca068769041d070625881ea837f141c09941b78a5a0a7a0d8d6cf274e2054299964c82af10ec0ab41ad86c20c241c582730eae275417f829b2e4906ae33789910ce506a617c8f88830f170c0c341a191c6073a0cec6cf04c9066e9668d768307060c90040b9817249d20a2c521028905ee212800a82db0a2c52741459a521d0c6e34123882a4bb43a740fdabe604ca073c4e1001a146c073825901fa0014006871281fb003404084e10a36039c0029a593412197c083840a81cf003400284d70102085206cc245197d0316002849a8097012c61680971641012e6168c4a800b012c00240859136117c0544005818a05b4002808501b20744042934f0da61f5206cc0850a550316062804701b1031604280c51d7e05b4a7d81d881b303140b68230818b021406281a10086021406281a102c604e40b6811d02a20984199819b043612a409181ad026250a40759410818b01a40b1805f02720214002814d10364e7c45898e30952039c0628553010a0122062c59b0a9e099c24c948d00220704b12819d25760d22002c0850c0211b402580050ffe036406289eb2ebd0316002804b0ffe0214300846d2ebe05ec00280d900961ffc0428601016a11b40ae88150fee1fa4062809503520f842328447195209146ac40d982f602d4042860108da001402587ff2ebe03f41228b5f010a1804236800500961ffcbaf80fd049609140ae92cf10a620543f48811111e239404a844708ca0f841ab8055035203640a880b317e1036611f894101b2536c03d81cf0ede128c29281450abe130a0d4c23f010a0dbc08e95e701021f2a07ec00500961ffc0ae88150fd20214300846d11ca0254baf823f1032017c0d480fd06de047403481b112e2111c64881ab08ca23241f084a30a060d0ca6d81f7054d06c60258a508353292c4b8844c82f7012c0b1416d810a02020b5c35d010609320adda590a5504660fe81cd036d03b607b859681875b64b74876680ef118486f4015820e196a006c0850c5a003404f808902f605ac0c880150566046200ad7db26ee5ec2006c077001a05a4183811931a6175c0ed400d80ee02140d180ed002a06441f5874b0a8615142a38163001a634c73081a9059a0b1c2d5815b029a633a006c0850322058c03b801506721d2c1f5862d02da16c4006836f2eee18fca9e811d036208243c68e17037e08fc0ef861500e20254c8d80c283bf151c2a282dd05b20d220d8c16306de18b4042863f2a7a04742a3854500ee1e6c0d881df28e2022c05a82c0836318b405a808505760934a2d8490801b003412e86a3023105b6042819102c65bb42a1874b002a0fac316800d05321b540ad81b100020ae415b816d2fb6) (q (ReplayFast.packedGroup 6 0x584469c4011822a0072004c1451141000e00480c100060e34079816901523bac0dd8a8f019207fcc6d91e1046500260018169000a65f40018169000a4c1c44f4007b152014a001c1630006020402f8009000e001412081570502135a004c003010200140b593690079000e004801100050026006801906220c4c139836b0182002412b800300be09dc9a2934705fa01fc452401980060034002801902a603041c893410042423c0e9895f07ed00869a080c107220524260940d0c121e2200cc003293200344de80050042008c00c939d00ce4784c6a82a319da054c09980bd093d008e02f80c1000a4c1c03098f3065e08f4140802280430024001805f01820cac110801900c263ca00cc00d137a001413b811500421142004c0030012004603583e90025002600180c100be001414083188007003402f8139018209dc0168011009e000c00c831306d663cc00491e100860174043400986d60014311805f01565eac004852300ca01142784043801a0064189836b0006030413b802d009e017c00898f3000a478402e80a70086055a02ec0050c460524b59852309e219fc022c6290309006606080050006188c0068277009e00b40088045003201e400080830f7e423c02e811281070304016804f003201e4000813300be020c05d407982720dacad0940b09560714ae34045818200140018623001a09dc02781490b3e527c3c484f1008a0dac3a097ea808b0034060814904ee00140018623293e5a643c487670b3e013c0168011026604e400083c9032a030c36d8045281a08bc114831b029e040408c405d800a60c4d118eec808b017c060908f0226502c16f81b5323d000e0068277009e00b400880c10292001412b805d00060c4c1e48045043e0064152865f022601e4d1180d48033222426040038182095c027802d00be0524002836b31e600640018083822601fea05991e800709cc1b5813901820014260821f00064d9a00cc36b0272167c00c890d01a227ec05394470e91006600480190ed901760068277009e00b40088139018205240029307042e087484791e10982020c2cf805d06260a34a3e82972f560a742ca807f0309017600680c102920014a068a0f0f1100b609c80c1000a0cac19b833b07220ac44de802d0442088c0224011802209dc009c0bb02650046060801104ae09dcc808013037a423c08e4011802609dc00680c102920014311811f005a03a42a2805d211e06f454e801113626404047405d800a03a42a280c1005a0694099814909821e244d880e50305004600380650182003413b802d034a004c0088139000a423c0de805d036a18a45ed99011dd90196002831c805b04cc18889bd022a0194016411f81825da400286db0c46001c13b800d00be068c02789dd034a65fc11a832f03861e54cab404f81820524027411d800a40f487f80bd1f39035600284508007000c7a140d180be02aa060c0d1001a0354060811d174e2fb44b78b6a823b047423a8aa4823b02d400290fe81a302d406840d581824e24002815881a3001404084790c023e5a060c0f3000a05a405a8a9130e2227a05fc1150177041c00e408f800a5eac18983c90505020e08e815106261da203dc08f294901de02d800d0142020c03b807b15062a7c19c89ed005d01ee02d8025087101de02d800d0142027c041835d076e54f4017807706fe0c141848587042101de1ae800d01420edc126807b02c601dc7ec8265011f0004131407b81e601ea041c05b001a02840f08025112501ee07b83a909a64d1c3c9407781ca000420a406f833a0c2a031c1051a35016e02d849b010200a202dc081000a00a202bc6010a5a184c03d86372029014608a98d501aa002a024c5f90e590116022921b00ee48b2022c19f21b900fe27f947e80734c1c883402b804e009450e88e7004a078400e8039220e00ac09981270fdd00e601281e1221200e400e90f321b6441c86580570bd61adcabb8e8510e621c4889882b118e520caeb942511ae43942e482af2c4e444201cc0252a92009a012c02500c2524c01a4025804a009c2168061003a00e40909493291244fc82580bf18920ebc5eb4039804e10bc94c842924be10b4945802500c2524ca4490a1017e3124883869b04064a74b8091d4804b009c2168061085210bc00e8199292618fca448039004a00d4428804502424a2c92f90a1007e4752022d13f226e412c891803f8142113c2f686a5129d00d601a801c8077028457c4039855a451a01ac11f024e0812018c1a91a7e0c0468a40278102009a015d10709ca43ca013c027005308e40418350804f009c0e8800500920074045881b008e185c28d85250a5a0494017901f0f7238e481280cd26e209acb8b85bf1f9a409c3c98505286600c458c816f0bd21b8c6eb8ddd11c6193c13f8744804f001401383e10a56022c029881b008e68240f2802f0a3607c4951878f0c6d009e00e802b004e00a4003936a805749d4d2c84e1000a18dc3b9801d00a61e3c3c892a325421b8c9a7817923a900a6002801d29f614ac2ff863702b6033404580532b561e3c3c885052866290406888e3034e03cc0a583051ca25e1c08283ad0061009e092900a803b00ac8c6803f232601148c8801d1f8a10cc216917d230e17ac0139157006a00a40cb919a805300ac8c68045003a3f14219917d007e) (ReplayFast.packedGroup 6 0x19e001865c80c3031c34b405d8006118a028c037127d013e0018be8808b0154595404380062f9a020c003159100fe0018ba0807b000c5e5403b80062f9201cc00304c900d60018262805f031c26a4023800624ca00cc3810aa9003643e8c2a800f037418a88f2800b00141838007022a13dc00e4007804603cc0028309000e03dc183800d03822a8c045400d801200141d583af004600641c680070112016c0068309060e00d4cda80390a0e002c02894292ade153411b9453263623dc0174039800a0ebc0118019071a03cc184800701ee022402d800d060e17d4475808a806b00141d583af004600641c680f30612001c07b808900b6003418383e907ce022c4759353046e5b44a298698804700641c68089000a016c0068307075e618c983871715a2070c2fa82372e6a141a00cc0b5000a016c0068089016e03cc184800701ee0c1c00c9863144a008c0b68adb01323dd481c812b2051008e7cd9103025642ba00cc00500b6003404480b701e60c2400380f7006a05b456d8099004661c401c8009000a016c0798309000e03dc0068089016e00d40b68adb0132008c05481b30ad20c1c00c85070a0601043c6878f0a9615341d783ab074e1bbcaaa8a3503c6029201ad0bf220604848574023a05640e409090288033001402d80f30612001c07b842d0115001e004800500b60644003943303ca1e342128128800f00242548191018e0014184805b01e6045c75c81f90f1a05ea002c009000e064400280230032045424d811703f210cc2cb402f87be0432003c007004600bcc318596805f00d4003c02f022e03cc003402f81e600bcc75802326a2009a017c023004e64942cb402380461d5c3cd818901e6000c01781ad010218cc2ff813101d900be01187570f3600bc08b803b034603ac1f885968077008c3ab879b005e045c21b8596805f000c283819908560832011c023003300d40798053003262a2011d4c10b2e197c079839d01e202b200cc00903220204c188437068e64ba004c0cd0046027c29b804f00c2186c02a8003001200640178339060e155c07b80690076019c9ac828f116500ee0668061000614dc30d864d00aa2cac0fd8bbe805f00f4034803b0012000c066853700c2186c0178023013e4c74516952f2e6e0934a60930705ce0ebc0fa403d80d2006401180090716000c066806100aa028401e8399010a20cc84c403d80060334030809f016a02dc08d80448077027c0668061005e527c30480190a6e186c2eb86e50e5e48c4a23800327ba008c004838b0a8201a41268a7d00764b6c10c811b0142011201dc05d019a018401780190a6e186c2eb86e50e5e027ca238069293e1824126803b0a8229f4918800327ba008c004838b00aa0ebc98382e1007e22fc08d80f48077006401180090716000c0668061001e0d9c29b861b005e151c2a280d305a64df4021401980120334030802f001e008c04f837f00761c44034949f288e48c43048a33007a0932004c0190011019e23f867d22790026066806100aa003c004837f067203dc2ab81150006094c595847f00d2446a00cc061019a003c004837f0a6e186c326802f0de6013c1c4815d03f620444218ce912b6348a004c0cd0a6e018430d864d00aa027c00c81e903f60022030c00300d20182032c1ff151d018605080cd020e007484790fe80bb033404f80ce809f033404f8537009e186c02e8274809f0334034804f0006041c050834a809f000c011804f0a3a03cc289809f1bfe376c59b96cf337e204470088052fba2efa027c04f00c25b3c40a87f7009e0184b6788150fd2019404f8bc480cb07ec04c8bd932d90186066809f0a6e186c02ec64d03f636d2027c02301e6027c566404580d243ea021c3b1004500ee011838b019a151c2c987e704e60d84181865f13bd00ae12781808047000c021802b0076008c0668133311e0802015c03b019a04cc0158b7c808700ec06680fc807f033404f81cc805700ec0158023019a04cc04f87350e7600fc05182e701fe229413c82e30722081c975403f807e43cc01f80cd0266138c883403f819a423c009403b800600ec04f8023007e0c045f6403f813e2e9a01dc03b013e008c06681330a3a35dc4d48dfe807700ac91c403981420eda015c02b000601a40668115058a0b2c84780230a8e1514a6094dd152100a6001948e804b000c0504023819a14dc01180a3004a00a401c805b001a00ec08a908f00d622940e9940b05964d14256827b0b36169421280a1046e082c0d586a916cd00ee014803900d201da01cc0290046033401c94f3078e10b444e879a807300a40128023130a1e7424084d300d20d72014c0250046033429b85410bfe0fc4d2c8427268a003421584d500d61e4408440258046033401480250bfe0fc43c8934500d600e2012c0230076009401ec0cd298100ee01480cd00d20d74015865f347900ae06680128053008c01480cd0266039c034802b0bfe4d1403580390f1e033401d81328073033409980e700d20422015c023019a04cc3ce8793007e02ea014c069019a53cc1f883c712f1008e0348023019a04cc0148023019a04cc015802d803a02e427281f1254500ae011878f003a014c07d81270071008e0348023001a0284066908f00d243fa014c24d00562a7a011c0cd299e00a2010c003177d006600880bf020a))) (q (ReplayFast.packedGroup 6 0x4dc1c787ab06c62a3c12a80dd009a02aa005c7730005002603f8050800b093c1ad809700560c7cc1240038006001400582510012004400d8d2880230014001800b04a2089c008802d000a0dec0058b1304a2000c11380111672007c55a837102c22f72008c00506f6002c58980090006094400889c705090046002837b003e0024001800b04a2004400d8c1a8023002c2458009000a004c00a80113042234200ac00b0012000c00a89831a85005600589bf0009004e002800306f6002c051848b001209441cb89a100020e8c041802710b204cc46a80131986350c1778d0a80275a64040966313de5ab4326933f01a10046001800500160944b4c872303ce193433286bb0cf6283400a8010801300141bd800900162c4c001839702c6004c5f54009800a000c0058009330a3712004c0090006002c1b68165259a371a004c003000a002c128800919de0d3496b4009800a0dec00480030016397458980291a122ce40008bc7198100a6002837b00163974004800301f200a4016c983167500a600480f90006001400080271a162f1c6614009800a00244058b48801300141bd800300163974589801f156a319c013800918d1009e4c1800a803f002c245800504a20d3cd3086590136215442c882f10f21fdc46a81d503ae11640658563077e05bc19181b90b82105c2f3986f118a00cc99b881d0ef242740c386f70b71004e1b98165000601da004c37302c9000e005800501da000c0048013003e10cc4ca401f80260314218801f035e165a009c397004e007421884250866014c045814b005a011c009949503ca57041ef85d9017a01bc116400981e20012001c00501e2001400580ed0012000c014801f0f3653043ab98628053002408683f50f36007e17689a8800703b423680050016016c014842d0116052c029801d001209441cb801f085a049401a8f55047626bc05a8221011a000a01ac125220d00a6002800b01da11b40048251005100b60448bd680530434038801f86f65d7a004c05b072e18ac00480f108da10dc00f8053005200b40df401f8c4a042c1288397006a045447580cd11ee012401c817d0422184412882f5256203ec42c948d11aa0efc00f86bc809348047f08941025651e489540358c56189427882af006a48047f091f1025e478c07d82cf015e01248dd400980b60e5c215800881e30e5c0044035806a021c01c40ed91be001203dc13d260a3a32001c00300f503a600181ea80af000c02b4009801203a2075c003024500c6001803081cf000cbf4409180120242072c00329210386001818e81bb000c22b40d98006526a06ac00913c1034e004872481a3002424240cf80061432066c009336903260019436818f0024ba040c380065c1a060c00328bd02f6001931a8177000c6b940b98006380205bc0030ce902ce0018b8e8163000c6ae40a780062c9a022c003008902860018b7a813f000c586409d80062bb2049c0031669023e00180b680bb000c6b8403b8012024a00fc67b0c9a5e42006c5c70799002e002803b001a000c5df80a1003e5e544058447102a206402e8c650fd21e8cb0884650e6a0f84098800b05123142006c397001a058a00fc0030112050408a829300390036bd6800306f602cc5bd837f001a2e3c51b8042801b000c1bd80b316f60dfc0a0808f0006003404f8e01003e32fa006c06b259500160018009001a029c002809d16662efc0fd864d021e37f4058835f06524ea2058c003001a029c0028dff177e02745998dfd0dce1e94c9e8c60814f058c04ec003001a2efc23a809c811f04e4047409d8012000c0068bbf01e635bc0538d73071202746b8837f2d3e5a64b318b7b1aba1bcc32680e10abe13140998971088e3234238800110ee1a2204ec003177e03cc0538d7307121e8c09c856512e2111c0ae887d2c223234408881518521cd4000884d0fd21d6c2518465052a0f840058132801b000c04e80f3001a02c496680a7192602d405b974c8163027400680b101e64b3405c8d59014f050405340b98172029c68d8c2f0702093c0b940b98012000c09c805f028230bc43e8d790f520dfcb4f969919b2598c6b1870906aa0f2c4a3855309460c9a058c00102721d6c00180f3014e10d2031d2cd00c5029e0448095822a004a006c003013a03cc05887ab1aaa122c28b8447191e0e540c68d750f4200342b286550002021c29d80a72772025440897ab10f24b744268d5f08aa12dc3d940b1813a03cc0cd40a5820a007204ec163000a029404e92cd167602e40b880b08173000c00280b5016e0a1a058c0051c0664b46e3409d814a00149668b3b18d202746e340a58006001406d80a515ba02a433a90a50b06084c0e4992d18cd02b61b18137071e1eac1d7940f0e5609f2052c0090006063c1b193a9026e0e3c06d87ab014a0954547804d08ae02aea078eeb31f102960048003026e4ea430180db000a02d4a2f910b014a145c5e040878272021a053c0031ade05fc2ea400d801a000c47a998518c102965538ca48147094402f80372f322c4c59c409f8006094406c408f8eb60002043d2ed0001020ebf29a3a810300241b884a9006e0ecc24485a7098e3bca03fd7a50219001e17c800680f3000c9e7813480ef02c401d406f800601ba028c0510b1100ce2e6803280d7000c58e406980be064a024c0590091) (q (ReplayFast.packedGroup 5 0x60008017000e002404e93b5102a4b3c3f4885305420084049996d2f4e19ec06b809e8013000c00380b5002e002400082a1003604dc06b8e8d220e1d7c06185270182191488580611652195458b401b8052001c0008ae4800f005c003801901ae19ec06d800100222ad405480b711a6084c59040198002058a003c003002e0e540008007013e202cbca8301156a4b3c0ba88531a62024a003c0030016005c004800101b64eec09b80d701c6024c05987350d2a04140038515003a029c050942907ea01e41e8807d0251005e00080410002181a004c009020609d496680448013050c00140018002002401280168013002405f80548013002c001800101e604e42708009003212d40308445004a008400d803101660e049dc8105102a204c96788190f4e1fa4400884910a60f8423381b7026217c439a8515057e0af40508059062e09bc13688ad07ca64c4437805d094e232200dc763151a0554098867b01fe0f84235401980360024005800308da00040798021002e111c01880b3018e0e049dc81050e6a204c00e884911d60af488383170a4e29cc05840098016000c00080f308fe0064014801b002e00240bb801f0046032401385271a22354417c83812772041422385171026031c64388490e6a60340b340278006441c95088eb0df200740828d108047000c01185272536441c32a88eb014a343a011cd111aa2041432a801d11d6442a00fc003016e007c5fa966e801311fc00b802901e61f241b99699031a0584b31802328d600242eb9467020a5d345258b3f0bc5007e6b08c2510fa354200dc05f0501006600080190016000c02b83d100be00ec07184310866109405a97bf1f3a07740c5401980160004254813908fe03cc3d5805f005e07e40a680ef002e5cec73489a1012251ac8724001800603cc00092cd1c2602cc966803f000661649678853259a0c04bb18d3113b6028400c92cd0085006609c801e80030004014804e800303cc05d8001185e006c6ac979d01361fd4c1a882f147500060798027000602ec1b987a900be598cb4c802b0cca021c0008d5900c6025468d85b7115a111c00e80d3102201a46b198d521d2157c00c8e8f0971009e079802700522e9a015c0b5011e5d346494029848e000a013c00301720d4c05d401780064eec088801700aa1cd433d851d0361008e68d8d0f02c2145c63a401f8f5203aa004c3730f5200dc9dd808109e6598c332866d01a6033c50680d92dee002200dc0e904a2093c617401584aa01340dd838d06c62a3c0ff80e70e56395c4f48a290045004e9dd800f020e007408882d9072603843d5836300f60d22008c0e101ae) (ReplayFast.packedGroup 4 0xa000401081fb000e193433d8003016a0064087806500cd000e000813f02c6001401080070cf6035c0008003001e07bc40192cf30b2013a001c003000a016c0058021000e00040fd8099001201d403984b5002e10ac2188011207240d4819851d0be2096c0064011800a0084003867b01ae000409f808500d5003e002800101be00f2005c005000204fc012802121fe026444d90988013001400086b90041001600c800b01b64b34004800502e202d44fe808f221d002e000813f02c6000c005801501ae19ec09b87350012000409f800f002600446958ca704924b9a007c009000204fc625804b049e006a005c0030016005406b838f0012000409f88a9313257d400780b5027608ac4e18011180e31041b080610485003e0018001313222a400a8137001211fc87f8e8d00da441c28e800f0ec600746098c412772057c408401d8016000c09b875901ae180c1c787ab000204fc1b180e100220d2406180e50182191406a8061015a1ca43c2401580024b34004813f003a22a46268015016a32a4047974c803b4b340048dc8803711fc0009749304a0c54c1c40058012000406d810f189a193400240178002159c04c8ed91012205473b81468013000404c81fb000e1aacc1298350fea0c54bc940078002218ccb683151239)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37314 : (runProg 6 (evenMask 217) (s37314,get4 s37314 0) p37314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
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
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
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
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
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
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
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
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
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
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h20 h39 h64 h72 h76 h79 h80 h84 h102 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s37314 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,Z6848,(R u1 Z3 1)⟩,⟨Z1146,(R Z4519 u102 102),(R (R (R Z7672 u64 64) u108 108) u128 128),Z1146⟩,⟨Z1823,Z5428,Z1823,Z1823⟩,⟨(R u113 Z2605 113),Z5871,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3680,Z6992,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1321,Z4684,(R (R Z7796 u64 64) u128 128),Z1321⟩,⟨Z2041,Z5531,Z2041,Z2041⟩,⟨(R u39 Z2797 39),(R Z6148 u7 7),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3883,(R (R Z7152 u7 7) u108 108),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u12 Z1432 12),Z5133,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R Z2236 u108 108),Z5642,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2967,Z6500,Z2967,Z2967⟩⟩,⟨⟨Z901,Z4332,(R Z7363 u108 108),Z901⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5351 u20 20) u84 84),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2446,(R Z5759 u102 102),Z2446,Z2446⟩,⟨Z3066,Z6723,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,Z6875,(R u65 Z32 65)⟩,⟨Z1182,Z4564,Z7702,Z1182⟩,⟨Z1839,Z5454,Z1839,Z1839⟩,⟨Z2659,Z5994,Z2659,Z2659⟩⟩,⟨⟨Z290,Z3733,(R (R (R Z7021 u64 64) u108 108) u128 128),Z290⟩,⟨Z1353,Z4718,(R (R (R Z7831 u64 64) u108 108) u128 128),Z1353⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z5552 u102 102),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R Z2838 u103 103),Z6200,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u12 Z569 12),Z4162,(R (R Z7187 u64 64) u128 128),(R u12 Z569 12)⟩,⟨(R u29 Z1476 29),(R Z5163 u102 102),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2254,(R Z5673 u102 102),Z2254,Z2254⟩,⟨Z2989,Z6560,Z2989,Z2989⟩⟩,⟨⟨(R Z960 u20 20),Z4399,(R Z7515 u108 108),(R Z960 u20 20)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5369 u20 20) u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z5788,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6752,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,Z6903,(R u65 Z67 65)⟩,⟨Z1203,(R Z4602 u102 102),Z7723,Z1203⟩,⟨(R Z1869 u108 108),(R Z5474 u102 102),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2713 113),Z6034,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3773,(R Z7066 u7 7),(R u8 Z372 8)⟩,⟨Z1385,(R (R (R Z5079 u20 20) u84 84) u102 102),Z1385,Z1385⟩,⟨Z2157,Z5584,Z2157,Z2157⟩,⟨Z2867,Z6284,Z2867,Z2867⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z4256 u20 20) u84 84),(R Z7272 u108 108),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5314 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),Z5705,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3012,Z6624,Z3012,Z3012⟩⟩,⟨⟨(R u93 Z1082 93),Z4446,Z7584,(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5387 u20 20) u84 84) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),(R Z5812 u102 102),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3206 u128 128),Z6776,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,Z6962,(R u65 Z118 65)⟩,⟨(R Z1251 u72 72),Z4652,(R (R Z7758 u64 64) u128 128),(R Z1251 u72 72)⟩,⟨(R u39 Z1983 39),Z5503,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2762,Z6092,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z475 12),Z3857,(R Z7124 u7 7),(R u12 Z475 12)⟩,⟨Z1407,Z5102,Z1407,Z1407⟩,⟨Z2189,Z5612,Z2189,Z2189⟩,⟨Z2893,Z6440,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4295 u20 20) u84 84),(R (R Z7331 u64 64) u128 128),(R u80 Z819 80)⟩,⟨(R u93 Z1527 93),(R (R Z5333 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2335 45),Z5736,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3043,Z6676,Z3043,Z3043⟩⟩,⟨⟨Z1125,(R Z4479 u102 102),Z7641,Z1125⟩,⟨Z1765,(R (R Z5410 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z5853,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3325,(R (R Z6828 u64 64) u128 128),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3455,Z6854,(R u65 Z20 65)⟩,⟨Z1153,Z4535,(R (R Z7681 u64 64) u128 128),Z1153⟩,⟨Z1827,Z5437,Z1827,Z1827⟩,⟨(R u113 Z2615 113),(R Z5958 u7 7),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3697,Z6996,(R u65 Z226 65)⟩,⟨Z1330,Z4695,(R Z7801 u108 108),Z1330⟩,⟨(R u8 Z2045 8),Z5536,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2809,(R Z6160 u7 7),Z2809,Z2809⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4126 u20 20) u84 84),(R (R (R Z7162 u7 7) u64 64) u128 128),(R u12 Z522 12)⟩,⟨Z1452,(R Z5139 u102 102),Z1452,Z1452⟩,⟨(R Z2240 u108 108),Z5650,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2973,Z6516,Z2973,Z2973⟩⟩,⟨⟨Z908,Z4362,(R Z7370 u108 108),Z908⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5356 u20 20) u84 84),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z5771,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R Z3075 u64 64),(R (R Z6730 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R Z6884 u7 7),(R u1 Z38 1)⟩,⟨Z1187,Z4572,Z7706,Z1187⟩,⟨Z1848,Z5460,Z1848,Z1848⟩,⟨Z2666,(R Z6002 u108 108),Z2666,Z2666⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3739,(R Z7041 u7 7),(R (R Z297 u72 72) u102 102)⟩,⟨Z1357,Z4726,(R (R Z7845 u64 64) u128 128),Z1357⟩,⟨(R u109 Z2110 109),(R Z5558 u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2843,Z6216,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z579 12),Z4171,Z7233,(R u12 Z579 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5176,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u12 Z2260 12),(R Z5677 u102 102),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2993,(R (R Z6568 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z981,Z4406,(R (R Z7530 u64 64) u128 128),Z981⟩,⟨(R u80 Z1640 80),(R (R (R Z5373 u20 20) u84 84) u102 102),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2513 113),(R Z5800 u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6758,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R Z6910 u108 108),(R u65 Z71 65)⟩,⟨(R u8 Z1211 8),(R Z4607 u102 102),(R (R Z7731 u64 64) u128 128),(R u8 Z1211 8)⟩,⟨(R u109 Z1917 109),(R Z5478 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2726 113),Z6052,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R u8 (R Z378 u7 7) 8) u16 16),Z3813,(R Z7103 u7 7),(R (R u8 (R Z378 u7 7) 8) u16 16)⟩,⟨Z1391,(R (R Z5084 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2170,(R Z5589 u102 102),Z2170,Z2170⟩,⟨Z2873,Z6356,Z2873,Z2873⟩⟩,⟨⟨(R Z696 u13 13),(R (R Z4266 u20 20) u84 84),(R (R Z7289 u64 64) u128 128),(R Z696 u13 13)⟩,⟨(R u93 Z1499 93),(R (R (R Z5318 u20 20) u84 84) u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),Z5710,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3028,(R Z6636 u108 108),Z3028,Z3028⟩⟩,⟨⟨Z1096,Z4452,(R Z7590 u108 108),Z1096⟩,⟨Z1733,(R (R Z5398 u20 20) u84 84),Z1733,Z1733⟩,⟨(R u49 Z2530 49),(R Z5816 u102 102),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3211,(R Z6799 u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,Z6971,(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),Z4660,Z7771,(R u29 Z1255 29)⟩,⟨(R (R u39 (R Z2002 u7 7) 39) u47 47),Z5507,(R (R u39 (R Z2002 u7 7) 39) u47 47),(R (R u39 (R Z2002 u7 7) 39) u47 47)⟩,⟨Z2773,(R Z6102 u7 7),Z2773,Z2773⟩⟩,⟨⟨Z495,Z3866,(R (R (R Z7136 u7 7) u64 64) u128 128),Z495⟩,⟨Z1411,Z5109,Z1411,Z1411⟩,⟨Z2205,(R Z5619 u102 102),Z2205,Z2205⟩,⟨(R u113 Z2928 113),Z6452,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R (R Z4302 u20 20) u84 84),Z7341,(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u93 Z1531 93),(R (R Z5337 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2339 45),Z5741,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3047,Z6692,Z3047,Z3047⟩⟩,⟨⟨Z1132,Z4491,Z7647,Z1132⟩,⟨Z1800,(R (R Z5414 u20 20) u84 84),Z1800,Z1800⟩,⟨(R u49 Z2577 49),Z5857,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3335,(R Z6832 u108 108),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,Z6858,(R u65 Z24 65)⟩,⟨(R Z1172 u7 7),Z4546,Z7689,(R Z1172 u7 7)⟩,⟨Z1831,Z5443,Z1831,Z1831⟩,⟨Z2628,Z5968,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z239 65),Z3710,Z7004,(R u65 Z239 65)⟩,⟨Z1341,Z4703,(R (R Z7811 u64 64) u128 128),Z1341⟩,⟨(R u8 Z2049 8),Z5540,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2820,(R (R (R Z6168 u7 7) u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4143,(R (R (R Z7171 u7 7) u64 64) u128 128),(R (R Z559 u76 76) u79 79)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5148 u102 102),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2245,Z5656,Z2245,Z2245⟩,⟨Z2979,(R (R Z6530 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z929,Z4370,(R (R (R Z7382 u64 64) u108 108) u128 128),Z929⟩,⟨(R u93 Z1590 93),(R (R Z5360 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),Z5775,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3093,(R Z6737 u7 7),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3531,(R Z6890 u7 7),(R u1 Z43 1)⟩,⟨Z1194,Z4583,(R (R Z7711 u64 64) u128 128),Z1194⟩,⟨Z1856,(R Z5464 u102 102),Z1856,Z1856⟩,⟨(R Z2676 u84 84),Z6012,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3759,(R (R (R Z7052 u7 7) u64 64) u128 128),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1362,Z4731,Z1362,Z1362⟩,⟨(R u109 Z2122 109),Z5573,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2852,Z6246,Z2852,Z2852⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4178,(R (R Z7247 u64 64) u128 128),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1487 93),Z5184,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z5693,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2997,Z6596,Z2997,Z2997⟩⟩,⟨⟨(R Z986 u84 84),Z4416,(R (R Z7545 u64 64) u128 128),(R Z986 u84 84)⟩,⟨(R Z1654 u128 128),(R (R Z5378 u20 20) u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2517 113),(R Z5804 u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3158,Z6765,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,Z6921,(R u1 Z91 1)⟩,⟨(R u8 Z1221 8),(R Z4612 u102 102),(R (R Z7740 u64 64) u128 128),(R u8 Z1221 8)⟩,⟨Z1940,Z5490,Z1940,Z1940⟩,⟨Z2742,Z6068,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z441 65),Z3826,(R Z7109 u7 7),(R u65 Z441 65)⟩,⟨Z1395,Z5090,Z1395,Z1395⟩,⟨Z2180,Z5598,Z2180,Z2180⟩,⟨Z2882,Z6408,Z2882,Z2882⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4276 u20 20) u84 84),Z7311,(R u80 Z712 80)⟩,⟨(R u29 Z1503 29),(R (R Z5323 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2326 109),(R Z5718 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3032,(R (R (R Z6650 u64 64) u108 108) u128 128),Z3032,Z3032⟩⟩,⟨⟨Z1111,Z4462,(R Z7612 u108 108),Z1111⟩,⟨Z1752,(R (R Z5402 u20 20) u84 84),Z1752,Z1752⟩,⟨(R u113 Z2550 113),Z5844,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3255,(R Z6811 u108 108),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z141,Z3649,(R (R Z6981 u64 64) u128 128),Z141⟩,⟨Z1278,Z4670,(R Z7778 u108 108),Z1278⟩,⟨(R u39 Z2032 39),Z5515,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2782,(R Z6122 u7 7),Z2782,Z2782⟩⟩,⟨⟨Z505,Z3875,(R Z7141 u7 7),Z505⟩,⟨(R u12 Z1416 12),Z5113,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2212 u47 47),(R Z5623 u102 102),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2942,(R Z6468 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4308 u20 20) u84 84),Z7345,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1535 93),(R (R Z5342 u20 20) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),Z5748,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3051,(R (R Z6708 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z1136,Z4498,(R (R Z7659 u64 64) u128 128),Z1136⟩,⟨(R Z1814 u103 103),Z5418,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2587 49),Z5861,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3363,(R (R Z6838 u64 64) u128 128),Z3363,Z3363⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3467,(R Z6866 u108 108),(R u65 Z28 65)⟩,⟨Z1178,(R Z4554 u102 102),(R (R Z7696 u64 64) u128 128),Z1178⟩,⟨Z1835,Z5450,Z1835,Z1835⟩,⟨(R Z2651 u20 20),Z5984,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u8 Z262 8),Z3719,(R (R Z7015 u64 64) u128 128),(R u8 Z262 8)⟩,⟨Z1347,Z4714,(R (R (R Z7822 u64 64) u108 108) u128 128),Z1347⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5545,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R Z2834 u103 103),Z6188,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4151,Z7177,(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1470 29),(R Z5159 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2249 12),Z5661,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2985,(R Z6544 u108 108),Z2985,Z2985⟩⟩,⟨⟨(R Z933 u84 84),Z4379,Z7395,(R Z933 u84 84)⟩,⟨Z1617,(R (R (R Z5364 u20 20) u84 84) u102 102),Z1617,Z1617⟩,⟨(R u49 Z2505 49),Z5780,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3102 u108 108),(R (R Z6741 u7 7) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3542,(R (R Z6894 u7 7) u108 108),(R u65 Z63 65)⟩,⟨Z1198,(R Z4594 u102 102),(R (R (R Z7717 u64 64) u108 108) u128 128),Z1198⟩,⟨(R Z1865 u108 108),Z5469,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2680 u84 84),(R (R Z6026 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3764,(R Z7059 u7 7),(R (R Z352 u79 79) u103 103)⟩,⟨Z1380,(R (R Z5075 u20 20) u84 84),Z1380,Z1380⟩,⟨Z2145,Z5578,Z2145,Z2145⟩,⟨Z2863,Z6264,Z2863,Z2863⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4184,(R Z7265 u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),Z5190,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),Z5697,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3003,(R Z6604 u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u29 Z1051 29),Z4426,Z7573,(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5383 u20 20) u84 84) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),(R Z5808 u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3182 u64 64),Z6770,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,Z6946,(R u1 Z104 1)⟩,⟨Z1236,(R Z4618 u102 102),(R (R Z7747 u64 64) u128 128),Z1236⟩,⟨Z1947,Z5498,Z1947,Z1947⟩,⟨Z2750,Z6078,Z2750,Z2750⟩⟩,⟨⟨Z459,Z3843,(R Z7115 u7 7),Z459⟩,⟨Z1402,Z5097,Z1402,Z1402⟩,⟨(R Z2185 u108 108),Z5607,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2889,(R Z6424 u108 108),Z2889,Z2889⟩⟩,⟨⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),(R (R Z4286 u20 20) u84 84),Z7321,(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1507 29),(R (R Z5328 u20 20) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),(R Z5724 u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3037,Z6660,Z3037,Z3037⟩⟩,⟨⟨Z1120,Z4470,Z7635,Z1120⟩,⟨(R Z1760 u102 102),(R (R Z5406 u20 20) u84 84),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2554 113),Z5848,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3261 u128 128),Z6821,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3672,(R Z6985 u108 108),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1292 93),Z4677,(R (R Z7790 u64 64) u128 128),(R u93 Z1292 93)⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5526,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R Z2786 u102 102),(R Z6136 u7 7),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R Z509 u76 76),Z3879,(R Z7147 u7 7),(R Z509 u76 76)⟩,⟨(R u12 Z1423 12),Z5121,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2231,Z5638,Z2231,Z2231⟩,⟨Z2958,Z6484,Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4318,(R (R Z7352 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z5347 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2411 109),Z5752,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3056,Z6715,Z3056,Z3056⟩⟩,⟨⟨Z1142,Z4507,(R Z7667 u108 108),Z1142⟩,⟨Z1819,(R Z5422 u102 102),Z1819,Z1819⟩,⟨(R u49 Z2591 49),Z5867,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3397,Z6842,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3451,(R Z6849 u108 108),(R u1 Z6 1)⟩,⟨Z1147,(R Z4520 u102 102),Z7673,Z1147⟩,⟨Z1824,Z5430,Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z5872,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3682,Z6993,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1322,Z4687,(R Z7797 u108 108),Z1322⟩,⟨Z2042,Z5532,Z2042,Z2042⟩,⟨(R u39 Z2801 39),(R Z6152 u7 7),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3884,(R (R Z7154 u7 7) u108 108),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1440,Z5135,Z1440,Z1440⟩,⟨(R Z2237 u108 108),Z5644,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2969,Z6504,Z2969,Z2969⟩⟩,⟨⟨(R Z905 u20 20),Z4347,Z7366,(R Z905 u20 20)⟩,⟨(R u29 Z1566 29),(R (R Z5352 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z5760 u102 102),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3067,(R Z6724 u108 108),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R (R Z6877 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1183,Z4567,Z7703,Z1183⟩,⟨Z1840,(R Z5455 u102 102),Z1840,Z1840⟩,⟨Z2660,Z5996,Z2660,Z2660⟩⟩,⟨⟨(R Z294 u72 72),Z3735,(R (R Z7026 u64 64) u128 128),(R Z294 u72 72)⟩,⟨Z1354,Z4719,(R (R (R Z7832 u64 64) u108 108) u128 128),Z1354⟩,⟨Z2083,(R Z5553 u102 102),Z2083,Z2083⟩,⟨(R Z2839 u103 103),Z6204,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z573 12),Z4163,(R (R Z7226 u64 64) u128 128),(R u12 Z573 12)⟩,⟨(R u29 Z1477 29),(R Z5164 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2255 12),(R Z5674 u102 102),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2990,Z6564,Z2990,Z2990⟩⟩,⟨⟨Z962,Z4400,Z7517,Z962⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5370 u20 20) u84 84),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R Z5796 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6754,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,Z6905,(R u65 Z68 65)⟩,⟨(R u8 Z1204 8),(R Z4603 u102 102),(R (R Z7726 u64 64) u128 128),(R u8 Z1204 8)⟩,⟨(R Z1870 u108 108),(R Z5475 u102 102),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2714 113),Z6036,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u8 (R Z374 u7 7) 8) u16 16),Z3793,(R (R (R Z7067 u7 7) u64 64) u128 128),(R (R u8 (R Z374 u7 7) 8) u16 16)⟩,⟨Z1388,(R (R Z5081 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2158,Z5585,Z2158,Z2158⟩,⟨Z2869,Z6286,Z2869,Z2869⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z4258 u20 20) u84 84),(R Z7275 u108 108),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5315 u20 20) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),Z5706,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3018,(R (R Z6628 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u93 Z1083 93),Z4447,Z7585,(R u93 Z1083 93)⟩,⟨Z1712,(R (R (R Z5388 u20 20) u84 84) u102 102),Z1712,Z1712⟩,⟨(R u49 Z2526 49),(R Z5813 u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3207 u128 128),Z6777,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R Z6964 u108 108),(R u65 Z125 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4655,(R (R Z7762 u64 64) u128 128),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u39 Z1989 39),Z5504,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2764,Z6096,Z2764,Z2764⟩⟩,⟨⟨Z478,Z3858,(R Z7126 u7 7),Z478⟩,⟨Z1408,Z5103,Z1408,Z1408⟩,⟨Z2197,Z5615,Z2197,Z2197⟩,⟨(R u49 Z2895 49),Z6444,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z4296 u20 20) u84 84),Z7332,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1528 93),(R (R Z5334 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2336 45),Z5737,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3044,Z6680,Z3044,Z3044⟩⟩,⟨⟨Z1127,Z4486,(R (R Z7642 u64 64) u128 128),Z1127⟩,⟨(R u39 Z1770 39),(R (R Z5411 u20 20) u84 84),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2574,Z5854,Z2574,Z2574⟩,⟨Z3328,Z6829,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R (R Z6855 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1155,Z4538,(R (R Z7684 u64 64) u128 128),Z1155⟩,⟨Z1828,Z5438,Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R Z5960 u7 7),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3699,(R (R Z7000 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1335,Z4698,(R (R (R Z7802 u64 64) u108 108) u128 128),Z1335⟩,⟨(R u8 Z2046 8),Z5537,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2815,(R Z6164 u7 7),Z2815,Z2815⟩⟩,⟨⟨(R u15 Z531 15),Z4134,(R (R (R Z7166 u7 7) u64 64) u128 128),(R u15 Z531 15)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5142,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2241,Z5651,Z2241,Z2241⟩,⟨Z2975,Z6520,Z2975,Z2975⟩⟩,⟨⟨Z926,Z4366,Z7375,Z926⟩,⟨(R u93 Z1580 93),(R (R Z5357 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2470 80),Z5772,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3080,(R Z6731 u7 7),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,(R Z6885 u7 7),(R u1 Z39 1)⟩,⟨Z1190,Z4574,Z7707,Z1190⟩,⟨Z1850,Z5461,Z1850,Z1850⟩,⟨Z2668,(R Z6004 u108 108),Z2668,Z2668⟩⟩,⟨⟨(R Z298 u102 102),Z3741,(R Z7042 u7 7),(R Z298 u102 102)⟩,⟨Z1358,Z4727,(R (R Z7847 u64 64) u128 128),Z1358⟩,⟨(R u109 Z2115 109),Z5567,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2844,Z6220,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z580 12),Z4174,(R (R Z7237 u64 64) u128 128),(R u12 Z580 12)⟩,⟨(R u93 Z1484 93),Z5179,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2261 12),(R Z5678 u102 102),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2994,Z6572,Z2994,Z2994⟩⟩,⟨⟨(R Z983 u84 84),Z4410,(R Z7532 u108 108),(R Z983 u84 84)⟩,⟨(R u80 Z1644 80),(R (R Z5375 u20 20) u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2514 113),(R Z5801 u102 102),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6759,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3589,(R (R Z6916 u64 64) u128 128),Z87⟩,⟨(R u8 Z1215 8),(R Z4608 u102 102),Z7733,(R u8 Z1215 8)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5479 u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2731,Z6056,Z2731,Z2731⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3816,(R (R (R Z7106 u7 7) u64 64) u128 128),(R (R u8 Z379 8) u16 16)⟩,⟨Z1392,(R (R Z5086 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2171,Z5592,Z2171,Z2171⟩,⟨Z2876,Z6384,Z2876,Z2876⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4270 u20 20) u84 84),(R (R Z7291 u64 64) u128 128),(R u80 Z708 80)⟩,⟨Z1500,(R (R Z5320 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u109 Z2323 109),Z5713,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3029,(R Z6640 u108 108),Z3029,Z3029⟩⟩,⟨⟨Z1099,Z4454,(R Z7598 u108 108),Z1099⟩,⟨Z1735,(R (R Z5399 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z5838,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6801,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R Z6975 u108 108),(R u65 Z129 65)⟩,⟨(R u29 Z1260 29),Z4663,Z7774,(R u29 Z1260 29)⟩,⟨(R (R u39 (R Z2003 u7 7) 39) u47 47),Z5508,(R (R u39 (R Z2003 u7 7) 39) u47 47),(R (R u39 (R Z2003 u7 7) 39) u47 47)⟩,⟨Z2775,(R Z6106 u7 7),Z2775,Z2775⟩⟩,⟨⟨Z502,Z3868,(R Z7137 u7 7),Z502⟩,⟨Z1412,Z5110,Z1412,Z1412⟩,⟨Z2209,(R Z5620 u102 102),Z2209,Z2209⟩,⟨(R u113 Z2933 113),Z6456,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z4304 u20 20) u84 84),(R (R Z7342 u64 64) u128 128),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1532 93),(R (R Z5339 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2356 109),Z5742,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3048,Z6696,Z3048,Z3048⟩⟩,⟨⟨Z1133,Z4492,(R (R Z7651 u64 64) u128 128),Z1133⟩,⟨Z1811,(R (R Z5415 u20 20) u84 84),Z1811,Z1811⟩,⟨(R u49 Z2578 49),Z5858,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3337,Z6833,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R (R Z6862 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z1173 u7 7),Z4547,Z7691,(R Z1173 u7 7)⟩,⟨Z1832,(R Z5445 u102 102),Z1832,Z1832⟩,⟨Z2645,Z5978,Z2645,Z2645⟩⟩,⟨⟨Z244,Z3712,(R (R Z7008 u64 64) u128 128),Z244⟩,⟨Z1343,Z4706,(R (R Z7814 u64 64) u128 128),Z1343⟩,⟨(R u8 Z2050 8),Z5541,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2822,Z6170,Z2822,Z2822⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4147,(R (R (R Z7172 u7 7) u64 64) u128 128),(R (R Z560 u76 76) u79 79)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5150,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u12 Z2246 12),Z5658,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2982,(R (R Z6532 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R Z930 u84 84),Z4374,(R (R Z7387 u64 64) u128 128),(R Z930 u84 84)⟩,⟨(R u93 Z1592 93),(R (R Z5361 u20 20) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2492 49),Z5776,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z6738 u7 7),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3533,(R Z6891 u7 7),(R u1 Z44 1)⟩,⟨Z1195,Z4584,(R Z7712 u108 108),Z1195⟩,⟨Z1857,Z5466,Z1857,Z1857⟩,⟨(R Z2677 u84 84),Z6016,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3761,(R Z7055 u7 7),(R (R Z349 u72 72) u103 103)⟩,⟨Z1368,Z4732,Z1368,Z1368⟩,⟨Z2133,Z5574,Z2133,Z2133⟩,⟨Z2853,Z6250,Z2853,Z2853⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4179,Z7249,(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1488 93),Z5187,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),Z5694,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2998,(R (R Z6598 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z988,Z4418,(R Z7550 u108 108),Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5379 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),(R Z5805 u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3179 u64 64),Z6766,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,Z6924,(R u1 Z92 1)⟩,⟨(R Z1223 u20 20),(R Z4614 u102 102),(R Z7741 u108 108),(R Z1223 u20 20)⟩,⟨Z1943,Z5495,Z1943,Z1943⟩,⟨Z2743,Z6072,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z446 65),Z3827,(R Z7110 u7 7),(R u65 Z446 65)⟩,⟨Z1396,Z5092,Z1396,Z1396⟩,⟨Z2182,(R Z5599 u102 102),Z2182,Z2182⟩,⟨Z2885,Z6412,Z2885,Z2885⟩⟩,⟨⟨Z714,(R (R (R Z4277 u20 20) u84 84) u102 102),(R Z7313 u108 108),Z714⟩,⟨(R u29 Z1504 29),(R (R Z5324 u20 20) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2328 109),(R Z5719 u102 102),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3033,(R (R (R Z6651 u64 64) u108 108) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z1114,Z4463,(R Z7614 u108 108),Z1114⟩,⟨Z1753,(R (R Z5403 u20 20) u84 84),Z1753,Z1753⟩,⟨(R u113 Z2551 113),Z5845,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3258 u128 128),Z6818,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3651,Z6982,(R u12 (R u8 Z146 8) 12)⟩,⟨(R u93 Z1281 93),Z4671,(R Z7779 u108 108),(R u93 Z1281 93)⟩,⟨(R u39 Z2033 39),Z5516,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R Z2783 u102 102),(R Z6124 u7 7),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z506 u76 76),Z3876,(R (R (R Z7144 u7 7) u64 64) u128 128),(R Z506 u76 76)⟩,⟨Z1417,Z5114,Z1417,Z1417⟩,⟨(R Z2215 u47 47),(R Z5624 u102 102),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2946,Z6472,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4310 u20 20) u84 84),(R Z7346 u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1536 93),(R (R (R Z5343 u20 20) u84 84) u102 102),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2362 109),Z5749,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3052,(R (R Z6712 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z1137,Z4502,(R Z7660 u108 108),Z1137⟩,⟨Z1815,Z5419,Z1815,Z1815⟩,⟨(R u49 Z2588 49),Z5863,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3392,Z6839,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3488,(R Z6867 u108 108),(R u65 Z29 65)⟩,⟨Z1179,(R Z4555 u102 102),Z7697,Z1179⟩,⟨Z1836,Z5451,Z1836,Z1836⟩,⟨(R Z2652 u20 20),Z5988,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u8 Z263 8),Z3721,(R Z7016 u108 108),(R u8 Z263 8)⟩,⟨Z1348,Z4715,(R (R (R Z7826 u64 64) u108 108) u128 128),Z1348⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z5547,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨Z2835,Z6190,Z2835,Z2835⟩⟩,⟨⟨(R Z564 u79 79),Z4152,Z7180,(R Z564 u79 79)⟩,⟨(R u29 Z1472 29),(R Z5160 u102 102),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u12 Z2251 12),Z5662,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2986,Z6548,Z2986,Z2986⟩⟩,⟨⟨Z936,(R Z4386 u102 102),(R (R Z7396 u64 64) u128 128),Z936⟩,⟨(R Z1627 u16 16),(R (R Z5366 u20 20) u84 84),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2506 113),Z5781,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z6744 u7 7),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3543,(R Z6896 u7 7),(R u65 Z64 65)⟩,⟨Z1199,(R Z4595 u102 102),Z7718,Z1199⟩,⟨(R Z1866 u108 108),Z5470,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2681,(R (R Z6028 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z365 8),Z3765,(R Z7060 u7 7),(R u8 Z365 8)⟩,⟨Z1381,(R (R Z5076 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2150,Z5579,Z2150,Z2150⟩,⟨(R Z2864 u64 64),(R Z6266 u108 108),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4187,Z7266,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),Z5191,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z5699,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3005,Z6606,Z3005,Z3005⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4434 u102 102),(R (R Z7577 u64 64) u128 128),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5384 u20 20) u84 84) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,(R Z5809 u102 102),Z2522,Z2522⟩,⟨Z3183,Z6771,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,Z6948,(R u65 Z115 65)⟩,⟨Z1242,(R Z4619 u102 102),(R Z7748 u108 108),Z1242⟩,⟨Z1948,Z5499,Z1948,Z1948⟩,⟨Z2752,Z6080,Z2752,Z2752⟩⟩,⟨⟨(R u12 Z462 12),Z3847,(R (R (R Z7117 u7 7) u64 64) u128 128),(R u12 Z462 12)⟩,⟨Z1404,Z5098,Z1404,Z1404⟩,⟨(R Z2186 u108 108),(R Z5608 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2890 u128 128),Z6428,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R Z4287 u20 20) u84 84),Z7323,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1508 29),(R (R Z5329 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2332 45),Z5733,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3038,Z6664,Z3038,Z3038⟩⟩,⟨⟨Z1121,Z4471,(R Z7636 u108 108),Z1121⟩,⟨(R Z1761 u102 102),(R (R Z5407 u20 20) u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2555 113),Z5849,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3263,(R Z6822 u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3675,Z6987,(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1293 93),Z4678,Z7792,(R u93 Z1293 93)⟩,⟨(R u39 Z2038 39),Z5527,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2787,(R Z6138 u7 7),Z2787,Z2787⟩⟩,⟨⟨Z510,Z3880,(R Z7148 u7 7),Z510⟩,⟨(R u12 Z1425 12),Z5126,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2232,Z5639,Z2232,Z2232⟩,⟨Z2959,Z6488,Z2959,Z2959⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4322,(R Z7355 u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z5348 u20 20) u84 84),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2420 109),(R Z5754 u102 102),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3060,Z6718,Z3060,Z3060⟩⟩,⟨⟨Z1143,Z4510,(R Z7668 u108 108),Z1143⟩,⟨Z1820,Z5424,Z1820,Z1820⟩,⟨(R u113 Z2602 113),Z5868,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3399,Z6843,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3452,Z6850,(R u1 Z18 1)⟩,⟨Z1148,Z4526,Z7676,Z1148⟩,⟨Z1825,Z5433,Z1825,Z1825⟩,⟨(R u113 Z2613 113),Z5954,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z218 u7 7) u13 13),Z3684,(R Z6994 u108 108),(R (R Z218 u7 7) u13 13)⟩,⟨Z1323,Z4690,(R Z7798 u108 108),Z1323⟩,⟨(R u8 Z2043 8),(R Z5533 u102 102),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u39 Z2804 39),(R Z6154 u7 7),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3885,(R (R Z7155 u7 7) u108 108),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1443,Z5136,Z1443,Z1443⟩,⟨(R Z2238 u108 108),Z5645,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2970,(R Z6508 u108 108),Z2970,Z2970⟩⟩,⟨⟨(R Z906 u20 20),Z4351,Z7367,(R Z906 u20 20)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5353 u20 20) u84 84),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z5769,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3068,Z6725,Z3068,Z3068⟩⟩⟩,⟨⟨⟨Z35,Z3498,(R (R Z6882 u64 64) u128 128),Z35⟩,⟨Z1184,Z4568,(R (R Z7704 u64 64) u128 128),Z1184⟩,⟨Z1845,Z5457,Z1845,Z1845⟩,⟨Z2662,Z5998,Z2662,Z2662⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3737,(R (R Z7030 u64 64) u128 128),(R (R Z295 u72 72) u102 102)⟩,⟨Z1355,Z4722,(R (R Z7836 u64 64) u128 128),Z1355⟩,⟨(R u45 Z2084 45),(R Z5556 u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2840,(R Z6206 u108 108),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z574 12),Z4166,Z7227,(R u12 Z574 12)⟩,⟨(R u29 Z1479 29),Z5172,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u12 Z2257 12),(R Z5675 u102 102),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2991,(R (R Z6566 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨Z979,Z4402,Z7519,Z979⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5371 u20 20) u84 84),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R Z5798 u102 102),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6756,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,Z6906,(R u65 Z69 65)⟩,⟨(R u8 Z1209 8),(R Z4604 u102 102),(R (R Z7729 u64 64) u128 128),(R u8 Z1209 8)⟩,⟨Z1871,(R Z5476 u102 102),Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z6038,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u8 (R Z375 u7 7) 8) u16 16),Z3794,(R (R (R Z7094 u7 7) u64 64) u128 128),(R (R u8 (R Z375 u7 7) 8) u16 16)⟩,⟨Z1389,(R (R Z5082 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2159,Z5586,Z2159,Z2159⟩,⟨Z2870,(R (R Z6290 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z4260 u20 20) u84 84),(R (R (R Z7277 u64 64) u108 108) u128 128),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5316 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),Z5707,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3023,(R Z6630 u108 108),Z3023,Z3023⟩⟩,⟨⟨Z1091,Z4450,Z7586,Z1091⟩,⟨Z1723,(R (R (R Z5389 u20 20) u84 84) u102 102),Z1723,Z1723⟩,⟨(R u49 Z2527 49),(R Z5814 u102 102),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3208 u128 128),(R (R Z6778 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,Z6966,(R u65 Z126 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4656,(R Z7769 u108 108),(R (R Z1253 u72 72) u84 84)⟩,⟨(R (R u39 (R Z1999 u7 7) 39) u47 47),Z5505,(R (R u39 (R Z1999 u7 7) 39) u47 47),(R (R u39 (R Z1999 u7 7) 39) u47 47)⟩,⟨Z2769,(R (R Z6098 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z491,Z3860,(R (R (R Z7127 u7 7) u64 64) u128 128),Z491⟩,⟨Z1409,Z5104,Z1409,Z1409⟩,⟨Z2198,Z5616,Z2198,Z2198⟩,⟨(R u113 Z2921 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z4298 u20 20) u84 84),Z7335,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1529 93),(R (R Z5335 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2337 45),Z5738,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3045,(R (R Z6686 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨Z1128,Z4487,Z7643,Z1128⟩,⟨Z1789,(R (R Z5412 u20 20) u84 84),Z1789,Z1789⟩,⟨Z2575,Z5855,Z2575,Z2575⟩,⟨Z3331,Z6830,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R Z6856 u108 108),(R u65 Z22 65)⟩,⟨Z1157,Z4539,(R (R Z7686 u64 64) u128 128),Z1157⟩,⟨Z1829,Z5441,Z1829,Z1829⟩,⟨(R u113 Z2617 113),Z5964,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3707,(R Z7002 u108 108),(R u65 Z232 65)⟩,⟨Z1336,Z4699,Z7806,Z1336⟩,⟨Z2047,Z5538,Z2047,Z2047⟩,⟨Z2817,(R (R (R Z6166 u7 7) u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨Z554,Z4138,(R Z7168 u7 7),Z554⟩,⟨(R Z1462 u76 76),Z5144,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2243,Z5652,Z2243,Z2243⟩,⟨Z2976,Z6524,Z2976,Z2976⟩⟩,⟨⟨Z927,Z4367,(R (R Z7376 u64 64) u128 128),Z927⟩,⟨(R u93 Z1581 93),(R (R Z5358 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2476 80),Z5773,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3082,(R Z6732 u7 7),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3527,(R Z6887 u7 7),(R u1 Z41 1)⟩,⟨Z1191,Z4576,Z7708,Z1191⟩,⟨Z1851,Z5462,Z1851,Z1851⟩,⟨Z2671,Z6006,Z2671,Z2671⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3756,(R Z7045 u7 7),(R (R Z299 u72 72) u102 102)⟩,⟨Z1359,Z4728,(R (R Z7848 u64 64) u128 128),Z1359⟩,⟨(R u109 Z2116 109),Z5569,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2846,Z6224,Z2846,Z2846⟩⟩,⟨⟨(R u12 Z581 12),Z4175,Z7240,(R u12 Z581 12)⟩,⟨(R u93 Z1485 93),Z5180,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u12 Z2262 12),(R Z5679 u102 102),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2995,(R Z6576 u108 108),Z2995,Z2995⟩⟩,⟨⟨(R Z984 u84 84),Z4414,Z7537,(R Z984 u84 84)⟩,⟨(R u80 Z1646 80),(R (R Z5376 u20 20) u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2515 113),(R Z5802 u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6761,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z6919,Z88⟩,⟨Z1216,(R Z4610 u102 102),(R Z7734 u108 108),Z1216⟩,⟨Z1936,(R Z5480 u102 102),Z1936,Z1936⟩,⟨Z2734,Z6060,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z3821,(R Z7107 u7 7),(R u65 Z434 65)⟩,⟨Z1393,(R (R Z5087 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2172,Z5593,Z2172,Z2172⟩,⟨Z2878,(R (R Z6400 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4272 u20 20) u84 84),(R (R Z7292 u64 64) u128 128),(R u80 Z709 80)⟩,⟨(R u29 Z1501 29),(R (R Z5321 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2324 109),Z5715,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3030,(R Z6644 u108 108),Z3030,Z3030⟩⟩,⟨⟨Z1107,Z4458,Z7601,Z1107⟩,⟨Z1736,(R (R Z5400 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z5839,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z6805 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,Z6977,(R u65 Z130 65)⟩,⟨(R u29 Z1266 29),Z4667,(R (R Z7775 u64 64) u128 128),(R u29 Z1266 29)⟩,⟨Z2030,Z5511,Z2030,Z2030⟩,⟨Z2778,(R Z6108 u7 7),Z2778,Z2778⟩⟩,⟨⟨Z503,Z3873,(R (R Z7138 u7 7) u108 108),Z503⟩,⟨Z1413,Z5111,Z1413,Z1413⟩,⟨(R Z2210 u47 47),(R Z5621 u102 102),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u113 Z2934 113),Z6460,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4306 u20 20) u84 84),Z7343,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5340 u20 20) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),Z5745,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3049,(R (R Z6700 u64 64) u128 128),Z3049,Z3049⟩⟩,⟨⟨Z1134,Z4494,(R Z7653 u108 108),Z1134⟩,⟨(R Z1812 u103 103),(R (R Z5416 u20 20) u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2579 49),Z5859,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3339,Z6836,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3464,(R Z6863 u108 108),(R u65 Z26 65)⟩,⟨Z1175,Z4550,Z7692,Z1175⟩,⟨Z1833,Z5448,Z1833,Z1833⟩,⟨Z2649,Z5980,Z2649,Z2649⟩⟩,⟨⟨Z247,Z3715,(R Z7009 u108 108),Z247⟩,⟨Z1344,Z4707,(R (R Z7816 u64 64) u128 128),Z1344⟩,⟨Z2073,(R Z5542 u102 102),Z2073,Z2073⟩,⟨Z2828,Z6172,Z2828,Z2828⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4148,Z7175,(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1468 29),Z5155,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2247,Z5659,Z2247,Z2247⟩,⟨Z2983,Z6535,Z2983,Z2983⟩⟩,⟨⟨(R Z931 u84 84),Z4376,(R (R Z7391 u64 64) u128 128),(R Z931 u84 84)⟩,⟨(R u93 Z1594 93),(R (R Z5362 u20 20) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2496 49),Z5777,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3100 u128 128),(R Z6739 u7 7),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3534,(R Z6892 u7 7),(R u1 Z45 1)⟩,⟨Z1196,Z4587,(R Z7715 u108 108),Z1196⟩,⟨Z1860,Z5467,Z1860,Z1860⟩,⟨(R Z2678 u84 84),Z6020,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3762,(R Z7056 u7 7),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1369,(R (R Z5073 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2136,Z5575,Z2136,Z2136⟩,⟨Z2856,Z6252,Z2856,Z2856⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4182,(R Z7250 u108 108),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1489 93),Z5188,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z5695,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z2999,(R (R Z6600 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z1042,Z4420,(R (R (R Z7551 u64 64) u108 108) u128 128),Z1042⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5380 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),(R Z5806 u102 102),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3180 u64 64),Z6768,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,Z6930,(R u1 Z102 1)⟩,⟨Z1229,(R Z4615 u102 102),Z7742,Z1229⟩,⟨Z1945,Z5496,Z1945,Z1945⟩,⟨Z2748,(R Z6074 u108 108),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z447 65),Z3829,(R (R Z7111 u7 7) u108 108),(R u65 Z447 65)⟩,⟨Z1400,(R Z5093 u102 102),Z1400,Z1400⟩,⟨(R Z2183 u108 108),Z5603,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2887 u128 128),Z6416,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z722,(R (R (R Z4278 u20 20) u84 84) u102 102),Z7318,Z722⟩,⟨(R u29 Z1505 29),(R (R Z5325 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,(R Z5722 u102 102),Z2329,Z2329⟩,⟨Z3034,(R (R (R Z6652 u64 64) u108 108) u128 128),Z3034,Z3034⟩⟩,⟨⟨Z1118,Z4466,(R (R (R Z7617 u64 64) u108 108) u128 128),Z1118⟩,⟨Z1754,(R (R Z5404 u20 20) u84 84),Z1754,Z1754⟩,⟨(R u113 Z2552 113),Z5846,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3259 u128 128),Z6819,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3656,Z6983,(R u12 (R u8 Z152 8) 12)⟩,⟨(R u93 Z1286 93),Z4672,(R (R (R Z7781 u64 64) u108 108) u128 128),(R u93 Z1286 93)⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5521,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R Z2784 u102 102),(R Z6128 u7 7),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R Z507 u76 76),Z3877,(R (R Z7145 u7 7) u108 108),(R Z507 u76 76)⟩,⟨(R u12 Z1419 12),Z5117,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2229,Z5632,Z2229,Z2229⟩,⟨Z2947,Z6476,Z2947,Z2947⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4312 u20 20) u84 84),Z7347,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,(R (R Z5345 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u109 Z2365 109),Z5750,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3054,(R Z6713 u7 7),Z3054,Z3054⟩⟩,⟨⟨Z1139,Z4503,Z7662,Z1139⟩,⟨(R Z1817 u103 103),Z5420,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),Z5864,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3393,Z6840,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3489,(R (R (R Z6868 u64 64) u108 108) u128 128),(R u65 Z30 65)⟩,⟨Z1180,(R Z4556 u102 102),(R Z7698 u108 108),Z1180⟩,⟨Z1837,Z5452,Z1837,Z1837⟩,⟨(R Z2653 u20 20),Z5990,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z267,Z3722,(R Z7017 u108 108),Z267⟩,⟨Z1349,Z4716,(R (R (R Z7829 u64 64) u108 108) u128 128),Z1349⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z5549,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨(R Z2836 u103 103),Z6192,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4155 u102 102),(R Z7181 u108 108),(R u12 Z567 12)⟩,⟨(R u29 Z1473 29),(R Z5161 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2252 12),Z5666,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2987,Z6552,Z2987,Z2987⟩⟩,⟨⟨(R Z957 u20 20),Z4397,(R (R Z7397 u64 64) u128 128),(R Z957 u20 20)⟩,⟨(R Z1628 u64 64),(R (R Z5367 u20 20) u84 84),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2507 113),Z5784,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R (R Z6747 u7 7) u64 64) u128 128),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3545,(R (R (R Z6900 u7 7) u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1200,(R Z4596 u102 102),Z7719,Z1200⟩,⟨Z1867,Z5471,Z1867,Z1867⟩,⟨(R u49 Z2682 49),(R Z6030 u7 7),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3767,(R (R Z7061 u7 7) u108 108),(R u8 Z366 8)⟩,⟨Z1383,(R (R Z5077 u20 20) u84 84),Z1383,Z1383⟩,⟨Z2151,Z5581,Z2151,Z2151⟩,⟨(R Z2865 u64 64),(R Z6268 u108 108),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4188,Z7268,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),Z5192,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z5701,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3006,Z6608,Z3006,Z3006⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4435 u102 102),Z7579,(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5385 u20 20) u84 84) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),(R Z5810 u102 102),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3202,(R Z6772 u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R (R Z6958 u64 64) u128 128),(R u65 Z116 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4620 u102 102),(R Z7752 u108 108),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1949,Z5500,Z1949,Z1949⟩,⟨Z2754,Z6084,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z471 12),Z3852,(R Z7119 u7 7),(R u12 Z471 12)⟩,⟨Z1405,Z5099,Z1405,Z1405⟩,⟨Z2187,Z5610,Z2187,Z2187⟩,⟨(R Z2891 u128 128),Z6432,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),(R (R Z4288 u20 20) u84 84),Z7328,(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1509 29),(R (R Z5330 u20 20) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2333 45),Z5734,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3041,Z6668,Z3041,Z3041⟩⟩,⟨⟨Z1122,Z4474,Z7637,Z1122⟩,⟨Z1762,(R (R Z5408 u20 20) u84 84),Z1762,Z1762⟩,⟨(R u113 Z2556 113),Z5850,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3318,Z6823,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3677,Z6990,(R (R Z190 u72 72) u84 84)⟩,⟨Z1304,Z4679,(R (R Z7793 u64 64) u128 128),Z1304⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5529,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u39 Z2795 39),(R (R Z6142 u7 7) u108 108),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R Z511 u76 76),Z3881,(R Z7149 u7 7),(R Z511 u76 76)⟩,⟨Z1426,(R Z5129 u102 102),Z1426,Z1426⟩,⟨Z2234,Z5640,Z2234,Z2234⟩,⟨Z2962,(R (R Z6492 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4326,(R (R Z7361 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),(R (R Z5349 u20 20) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z5755 u102 102),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3061,Z6720,Z3061,Z3061⟩⟩,⟨⟨Z1144,Z4515,(R Z7670 u108 108),Z1144⟩,⟨Z1821,Z5425,Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z5869,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3432,Z6846,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3454,Z6852,(R u65 Z19 65)⟩,⟨Z1149,Z4531,(R (R Z7677 u64 64) u128 128),Z1149⟩,⟨Z1826,(R Z5434 u102 102),Z1826,Z1826⟩,⟨(R u113 Z2614 113),Z5956,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3688,Z6995,(R u65 Z221 65)⟩,⟨Z1327,Z4691,(R Z7800 u108 108),Z1327⟩,⟨Z2044,Z5535,Z2044,Z2044⟩,⟨(R u39 Z2807 39),(R Z6156 u7 7),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3886,(R (R (R (R Z7157 u7 7) u64 64) u108 108) u128 128),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1446,Z5137,Z1446,Z1446⟩,⟨(R Z2239 u108 108),Z5646,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2972,Z6512,Z2972,Z2972⟩⟩,⟨⟨(R Z907 u20 20),Z4358,(R (R Z7369 u64 64) u128 128),(R Z907 u20 20)⟩,⟨(R u29 Z1568 29),(R (R (R Z5354 u20 20) u84 84) u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z5770,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3072,Z6729,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R (R Z6883 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1186,Z4571,(R Z7705 u108 108),Z1186⟩,⟨Z1847,Z5458,Z1847,Z1847⟩,⟨Z2665,Z6000,Z2665,Z2665⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3738,(R Z7037 u7 7),(R (R Z296 u72 72) u102 102)⟩,⟨Z1356,Z4723,(R (R Z7839 u64 64) u128 128),Z1356⟩,⟨Z2107,(R Z5557 u102 102),Z2107,Z2107⟩,⟨Z2841,(R Z6208 u108 108),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z575 12),Z4167,(R Z7231 u108 108),(R u12 Z575 12)⟩,⟨(R u29 Z1481 29),Z5174,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u12 Z2258 12),(R Z5676 u102 102),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2992,(R (R Z6567 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨Z980,Z4403,(R (R Z7521 u64 64) u128 128),Z980⟩,⟨(R u80 Z1638 80),(R (R Z5372 u20 20) u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2512 113),(R Z5799 u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6757 u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,Z6909,(R u65 Z70 65)⟩,⟨Z1210,(R Z4606 u102 102),Z7730,Z1210⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5477 u102 102),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2720 113),Z6048,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u8 (R Z377 u7 7) 8) u16 16),Z3799,(R Z7099 u7 7),(R (R u8 (R Z377 u7 7) 8) u16 16)⟩,⟨Z1390,(R (R Z5083 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2161,Z5587,Z2161,Z2161⟩,⟨Z2872,(R (R Z6292 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z4262 u20 20) u84 84),(R (R Z7282 u64 64) u128 128),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5317 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),(R Z5708 u102 102),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3026,(R Z6632 u108 108),Z3026,Z3026⟩⟩,⟨⟨Z1095,Z4451,(R (R Z7587 u64 64) u128 128),Z1095⟩,⟨Z1730,(R (R Z5397 u20 20) u84 84),Z1730,Z1730⟩,⟨(R u49 Z2528 49),(R Z5815 u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3209,Z6795,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R (R Z6970 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1254,Z4658,Z7770,Z1254⟩,⟨(R (R u39 (R Z2001 u7 7) 39) u47 47),Z5506,(R (R u39 (R Z2001 u7 7) 39) u47 47),(R (R u39 (R Z2001 u7 7) 39) u47 47)⟩,⟨Z2771,(R (R Z6100 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z492,Z3861,(R Z7129 u7 7),Z492⟩,⟨Z1410,(R Z5106 u102 102),Z1410,Z1410⟩,⟨Z2199,(R Z5618 u102 102),Z2199,Z2199⟩,⟨(R u113 Z2927 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R Z4300 u20 20) u84 84),(R Z7336 u108 108),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1530 93),(R (R Z5336 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2338 45),Z5739,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3046,(R (R Z6688 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨Z1131,Z4490,Z7646,Z1131⟩,⟨Z1799,(R (R Z5413 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u49 Z2576 49),Z5856,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3333,Z6831,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,Z6857,(R u65 Z23 65)⟩,⟨(R Z1169 u7 7),Z4543,(R (R Z7687 u64 64) u128 128),(R Z1169 u7 7)⟩,⟨Z1830,Z5442,Z1830,Z1830⟩,⟨Z2626,Z5966,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z233 65),Z3708,Z7003,(R u65 Z233 65)⟩,⟨Z1337,Z4702,(R (R Z7807 u64 64) u128 128),Z1337⟩,⟨(R u8 Z2048 8),Z5539,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2818,(R (R (R Z6167 u7 7) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z558,Z4142,(R (R (R Z7169 u7 7) u64 64) u128 128),Z558⟩,⟨(R (R Z1463 u76 76) u84 84),Z5146,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2244,(R Z5654 u102 102),Z2244,Z2244⟩,⟨Z2978,Z6528,Z2978,Z2978⟩⟩,⟨⟨Z928,Z4368,(R Z7380 u108 108),Z928⟩,⟨(R u93 Z1583 93),(R (R Z5359 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5774,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3087,(R Z6736 u7 7),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3528,(R Z6889 u7 7),(R u1 Z42 1)⟩,⟨Z1193,Z4579,Z7710,Z1193⟩,⟨Z1854,Z5463,Z1854,Z1854⟩,⟨Z2675,Z6008,Z2675,Z2675⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3758,(R Z7049 u7 7),(R (R Z347 u72 72) u79 79)⟩,⟨Z1360,Z4730,Z1360,Z1360⟩,⟨(R u109 Z2121 109),Z5572,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2847,(R (R Z6232 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u12 Z585 12),Z4176,Z7245,(R u12 Z585 12)⟩,⟨(R u93 Z1486 93),Z5182,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),Z5688,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2996,Z6592,Z2996,Z2996⟩⟩,⟨⟨(R Z985 u84 84),Z4415,(R (R Z7538 u64 64) u128 128),(R Z985 u84 84)⟩,⟨(R u80 Z1649 80),(R (R Z5377 u20 20) u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2516 113),(R Z5803 u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6763 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3595,Z6920,(R u1 Z90 1)⟩,⟨(R u8 Z1217 8),(R Z4611 u102 102),Z7735,(R u8 Z1217 8)⟩,⟨Z1937,Z5489,Z1937,Z1937⟩,⟨Z2736,Z6064,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R Z7108 u7 7),(R u65 Z440 65)⟩,⟨Z1394,Z5088,Z1394,Z1394⟩,⟨Z2179,Z5595,Z2179,Z2179⟩,⟨Z2879,Z6404,Z2879,Z2879⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4274 u20 20) u84 84),Z7309,(R u80 Z711 80)⟩,⟨(R u29 Z1502 29),(R (R Z5322 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),Z5716,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3031,(R Z6648 u108 108),Z3031,Z3031⟩⟩,⟨⟨Z1108,Z4459,(R (R Z7604 u64 64) u128 128),Z1108⟩,⟨Z1737,(R (R Z5401 u20 20) u84 84),Z1737,Z1737⟩,⟨(R u113 Z2549 113),Z5840,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3237 u47 47),Z6809,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨Z139,Z3644,Z6980,Z139⟩,⟨(R u29 Z1267 29),Z4668,(R Z7776 u108 108),(R u29 Z1267 29)⟩,⟨(R u39 Z2031 39),(R Z5512 u102 102),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2781 u102 102),(R Z6120 u7 7),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z504,Z3874,(R Z7139 u7 7),Z504⟩,⟨Z1414,Z5112,Z1414,Z1414⟩,⟨(R Z2211 u47 47),(R Z5622 u102 102),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u113 Z2939 113),(R Z6466 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4307 u20 20) u84 84),Z7344,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),(R (R Z5341 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),Z5747,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3050,Z6704,Z3050,Z3050⟩⟩,⟨⟨Z1135,Z4495,Z7654,Z1135⟩,⟨(R Z1813 u103 103),(R (R Z5417 u20 20) u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2586 49),Z5860,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3341,Z6837,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3465,(R Z6864 u108 108),(R u65 Z27 65)⟩,⟨Z1177,Z4551,Z7694,Z1177⟩,⟨Z1834,Z5449,Z1834,Z1834⟩,⟨(R Z2650 u20 20),Z5982,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u8 Z261 8),Z3718,Z7011,(R u8 Z261 8)⟩,⟨Z1345,Z4710,(R (R Z7817 u64 64) u128 128),Z1345⟩,⟨(R (R Z2077 u102 102) u103 103),Z5544,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z2831,Z6184,Z2831,Z2831⟩⟩,⟨⟨(R Z562 u76 76),Z4150,Z7176,(R Z562 u76 76)⟩,⟨(R u29 Z1469 29),(R Z5158 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2248,Z5660,Z2248,Z2248⟩,⟨Z2984,Z6536,Z2984,Z2984⟩⟩,⟨⟨(R Z932 u84 84),Z4378,(R (R Z7394 u64 64) u128 128),(R Z932 u84 84)⟩,⟨Z1606,(R (R Z5363 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u49 Z2499 49),Z5779,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6740 u7 7),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,(R Z6893 u7 7),(R u65 Z62 65)⟩,⟨Z1197,Z4588,(R Z7716 u108 108),Z1197⟩,⟨Z1863,Z5468,Z1863,Z1863⟩,⟨(R Z2679 u84 84),Z6024,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3763,(R Z7057 u7 7),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1370,(R (R Z5074 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2144,Z5576,Z2144,Z2144⟩,⟨Z2859,Z6256,Z2859,Z2859⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4183,(R (R Z7256 u64 64) u128 128),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1490 93),Z5189,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z5696,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3000,(R Z6602 u108 108),Z3000,Z3000⟩⟩,⟨⟨(R u29 Z1044 29),Z4422,(R (R Z7560 u64 64) u128 128),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5381 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2520 113),(R Z5807 u102 102),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3181 u64 64),Z6769,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R (R Z6931 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1231,(R Z4616 u102 102),Z7743,Z1231⟩,⟨Z1946,Z5497,Z1946,Z1946⟩,⟨Z2749,(R Z6076 u108 108),Z2749,Z2749⟩⟩,⟨⟨Z455,Z3830,(R Z7112 u7 7),Z455⟩,⟨Z1401,Z5096,Z1401,Z1401⟩,⟨(R Z2184 u108 108),Z5605,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2888 u128 128),Z6420,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),(R (R (R Z4280 u20 20) u84 84) u102 102),(R (R Z7319 u64 64) u128 128),(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5326 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2330 45),(R Z5723 u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3035,Z6656,Z3035,Z3035⟩⟩,⟨⟨Z1119,Z4467,(R (R Z7632 u64 64) u128 128),Z1119⟩,⟨(R Z1759 u102 102),(R (R Z5405 u20 20) u84 84),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2553 113),Z5847,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3260 u128 128),Z6820,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3671,Z6984,(R u12 (R u8 Z159 8) 12)⟩,⟨(R u93 Z1287 93),Z4675,(R (R Z7786 u64 64) u128 128),(R u93 Z1287 93)⟩,⟨(R u39 Z2036 39),(R Z5523 u102 102),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R Z2785 u102 102),(R Z6132 u7 7),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R Z508 u76 76),Z3878,(R Z7146 u7 7),(R Z508 u76 76)⟩,⟨Z1420,(R Z5118 u102 102),Z1420,Z1420⟩,⟨Z2230,Z5633,Z2230,Z2230⟩,⟨Z2956,Z6480,Z2956,Z2956⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4314,Z7351,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),(R (R Z5346 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),Z5751,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3055,Z6714,Z3055,Z3055⟩⟩,⟨⟨Z1140,Z4506,(R (R Z7666 u64 64) u128 128),Z1140⟩,⟨Z1818,Z5421,Z1818,Z1818⟩,⟨(R u49 Z2590 49),Z5866,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3395,(R Z6841 u108 108),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3493,(R (R Z6873 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1181,Z4563,Z7701,Z1181⟩,⟨Z1838,Z5453,Z1838,Z1838⟩,⟨(R Z2654 u20 20),Z5992,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z281,Z3724,(R Z7019 u108 108),Z281⟩,⟨Z1350,Z4717,(R Z7830 u108 108),Z1350⟩,⟨(R (R Z2081 u72 72) u103 103),Z5550,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R Z2837 u103 103),Z6196,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4156 u102 102),Z7182,(R u12 Z568 12)⟩,⟨(R u29 Z1474 29),(R Z5162 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2253,Z5667,Z2253,Z2253⟩,⟨Z2988,Z6556,Z2988,Z2988⟩⟩,⟨⟨(R Z959 u20 20),Z4398,Z7501,(R Z959 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5368 u20 20) u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z5785,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3105,Z6748,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3559,Z6901,(R u65 Z66 65)⟩,⟨Z1201,(R Z4599 u102 102),Z7720,Z1201⟩,⟨(R Z1868 u108 108),Z5472,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2708 113),(R Z6032 u7 7),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3771,(R Z7064 u7 7),(R u8 Z369 8)⟩,⟨Z1384,(R (R Z5078 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2156,Z5583,Z2156,Z2156⟩,⟨(R Z2866 u64 64),Z6276,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z671,(R (R Z4254 u20 20) u84 84),(R (R Z7271 u64 64) u128 128),Z671⟩,⟨(R u93 Z1494 93),(R (R Z5313 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z5702,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3009,Z6620,Z3009,Z3009⟩⟩,⟨⟨(R u93 Z1077 93),Z4442,(R Z7581 u108 108),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5386 u20 20) u84 84) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R Z5811 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3205 u128 128),Z6773,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,Z6961,(R u65 Z117 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4651,(R (R (R Z7753 u64 64) u108 108) u128 128),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1950,Z5501,Z1950,Z1950⟩,⟨Z2757,Z6088,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z472 12),Z3854,(R Z7120 u7 7),(R u12 Z472 12)⟩,⟨Z1406,Z5101,Z1406,Z1406⟩,⟨(R Z2188 u108 108),Z5611,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2892 u128 128),Z6436,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R (R Z4294 u20 20) u84 84),Z7330,(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨(R u29 Z1510 29),(R (R (R Z5331 u20 20) u84 84) u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2334 45),Z5735,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3042,(R (R Z6672 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨Z1124,(R Z4478 u102 102),Z7638,Z1124⟩,⟨(R Z1763 u102 102),(R (R Z5409 u20 20) u84 84),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2557 113),Z5852,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3321,Z6824,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3679,(R (R Z6991 u64 64) u128 128),(R (R Z191 u76 76) u84 84)⟩,⟨Z1307,Z4683,Z7794,Z1307⟩,⟨(R u39 (R u8 Z2040 8) 39),Z5530,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨Z2796,(R (R Z6144 u7 7) u108 108),Z2796,Z2796⟩⟩,⟨⟨Z512,Z3882,(R (R (R Z7151 u7 7) u64 64) u128 128),Z512⟩,⟨(R u12 Z1429 12),Z5132,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2235,Z5641,Z2235,Z2235⟩,⟨Z2965,Z6496,Z2965,Z2965⟩⟩,⟨⟨Z900,Z4329,Z7362,Z900⟩,⟨(R u29 Z1564 29),(R (R Z5350 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,(R Z5757 u102 102),Z2435,Z2435⟩,⟨Z3062,Z6721,Z3062,Z3062⟩⟩,⟨⟨Z1145,(R Z4518 u102 102),(R Z7671 u108 108),Z1145⟩,⟨Z1822,Z5427,Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z5870,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3433,(R (R Z6847 u64 64) u128 128),Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37314 ok37314)
