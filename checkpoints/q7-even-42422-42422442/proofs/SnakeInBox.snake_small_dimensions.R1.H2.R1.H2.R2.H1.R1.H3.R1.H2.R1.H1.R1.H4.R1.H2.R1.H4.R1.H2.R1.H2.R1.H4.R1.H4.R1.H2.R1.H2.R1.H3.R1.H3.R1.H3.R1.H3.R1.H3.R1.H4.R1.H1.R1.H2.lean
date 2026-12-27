import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s41429 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211577) (lf 1107967981235650582) (lf 57349)) (node (lf 15772016811) (lf 1144024269602144328) (lf 1062958370959065158) (lf 15772016811)) (node (lf 1035945575395639430) (lf 7379562419573154644020) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 1130494776001740822) (lf 7449944167) (lf 7449944167))) (node (node (lf 4899020807) (lf 3228009) (lf 792714904183635988) (lf 4899020807)) (node (lf 12953460911) (lf 8264916049926136627228) (lf 12953460911) (lf 12953460911)) (node (lf 130306960629957) (lf 9372080996614564446262) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 1130538758749208632) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801187861) (lf 136350381867036) (lf 6494001601647080685604) (lf 46732801187861)) (node (lf 171528109367348) (lf 9371954881531346681884) (lf 171528109367348) (lf 171528109367348)) (node (lf 1098999269653364884) (lf 1117010369559838804) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775440087) (lf 792711608869978120) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1843393) (lf 136351521988660) (lf 828759095439196208) (lf 1843393)) (node (lf 16980091037) (lf 1135043457082949676) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 792710508485935116) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 666609717644263436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 3293509) (lf 828759097989333040) (lf 1597575)) (node (lf 95119232770189) (lf 963886874261880899) (lf 1099008059235991656) (lf 95119232770189)) (node (lf 48933166948361) (lf 1117004869854134324) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365720617126) (lf 882795697320525860) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155085) (lf 3211639) (lf 9076861015148939018260) (lf 1155085)) (node (lf 1482805) (lf 7084360458003596869660) (lf 1482805) (lf 1482805)) (node (lf 183625824419910) (lf 1117009268706017344) (lf 183625824419910) (lf 183625824419910)) (node (lf 7986913395) (lf 1130517868967493702) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136348821) (lf 918828892922937388) (lf 891802892078989348) (lf 117110136348821)) (node (lf 1581241) (lf 7084360466799689891884) (lf 1581241) (lf 1581241)) (node (lf 135804116164807) (lf 9372081019704308629600) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 8707610875103090622472) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11611185285) (lf 136351656992822) (lf 936845485422542896) (lf 11611185285)) (node (lf 17114325175) (lf 7896026214343152943150) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 1130534357749841932) (lf 17114587351) (lf 17114587351)) (node (lf 3457297) (lf 747674510937079820) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 107761669701700) (lf 4630683653)) (node (lf 61026184060967) (lf 1135024762163740707) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663051) (lf 7379562420672666271798) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1130533259983028262) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 3408255) (lf 9076545764274534137878) (lf 112711552835717)) (node (lf 6936804533563976614036) (lf 9297978754052024352796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 9298077857433082495048) (lf 1728595) (lf 1728595)) (node (lf 136905641320629) (lf 1071971070926241872) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1515671) (lf 864786796906020910) (lf 792724800862027814) (lf 1515671)) (node (lf 2056381) (lf 9371765739143089799212) (lf 2056381) (lf 2056381)) (node (lf 53332287332425) (lf 792718755695558664) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072701) (lf 891787499989942280) (lf 2072701) (lf 2072701))) (node (node (lf 15503581351) (lf 963875884313002048) (lf 7674728341350577111096) (lf 15503581351)) (node (lf 1614019) (lf 8265042160611307880494) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 138001863786564) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 8707745985290935238668) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 9530310744) (lf 4764803079)) (node (lf 8781505959783715651750) (lf 138555109113923) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344237589254090412032012) (lf 8265060179407863906358) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484301) (lf 1062946279485440048) (lf 16980484301) (lf 16980484301))) (node (node (lf 5436219405) (lf 819740898585133084) (lf 882787997316579350) (lf 5436219405)) (node (lf 93696104730988573316399126) (lf 7822338307344378200092) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327403610181) (lf 7896161338824648720460) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298262528114529304756) (lf 1108015261108060268) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10537312397) (lf 1144009973803499566) (lf 8781541983078813581350) (lf 10537312397)) (node (lf 8389140541) (lf 8265060173910305767468) (lf 8389140541) (lf 8389140541)) (node (lf 2056415) (lf 1071941932593037320) (lf 2056415) (lf 2056415)) (node (lf 1148555359906676926) (lf 675618018826567692) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12416589961) (lf 1144021520621748288) (lf 7674737355146901635140) (lf 12416589961)) (node (lf 125908377247941) (lf 9298122879135705120814) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 698140415546802196) (lf 7047258181) (lf 7047258181)) (node (lf 3375405) (lf 747678911533727764) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155655) (lf 3473723) (lf 936838891976654884) (lf 155655)) (node (lf 59926672416811) (lf 963882476215304259) (lf 1107994367903989830) (lf 59926672416811)) (node (lf 57729259987013) (lf 8265006135112823734324) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986864231) (lf 1130511268676403222) (lf 7986864231) (lf 7986864231))) (node (node (lf 13490004103) (lf 3195245) (lf 9002803822876323872788) (lf 13490004103)) (node (lf 1581233) (lf 6641611578635998052380) (lf 1581233) (lf 1581233)) (node (lf 8117504253868195217548) (lf 8265042170506912530496) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712696983726) (lf 936856485035114564) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10537312403) (lf 1144003926019784732) (lf 7305703376888051138596) (lf 10537312403)) (node (lf 12953526455) (lf 6641611587432091074604) (lf 12953526455) (lf 12953526455)) (node (lf 1761367) (lf 9371954912317672259668) (lf 1761367) (lf 1761367)) (node (lf 140204310421687) (lf 78074453229576) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 352291) (lf 1144021519816441908) (lf 882802290967740464) (lf 352291)) (node (lf 532543) (lf 7084360467899201519662) (lf 532543) (lf 532543)) (node (lf 15101305037) (lf 882790748511567884) (lf 15101305037) (lf 15101305037)) (node (lf 3482023) (lf 675616916899020812) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3260743) (lf 96766553423920) (lf 1335443)) (node (lf 130304007577741) (lf 136353670258772) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874249) (lf 1117009267900710964) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621353597059760200) (lf 1062939682415673380) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1946263557) (lf 3342711) (lf 7674584207470803320854) (lf 1946263557)) (node (lf 64324987412517) (lf 7896017197248293535772) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223433) (lf 1117010368217661504) (lf 6510223433) (lf 6510223433)) (node (lf 16443662515) (lf 138001997692998) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777044238822162438) (lf 963864889196724268) (lf 936838889426518052) (lf 10256777044238822162438)) (node (lf 516157) (lf 7896017206044386557996) (lf 516157) (lf 516157)) (node (lf 122609976533143) (lf 129752774959212) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905708437688) (lf 792708307113869320) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 15369281669) (lf 1144014371850010678) (lf 9002947953457562779696) (lf 15369281669)) (node (lf 4362592305) (lf 9371765740242601426990) (lf 4362592305) (lf 4362592305)) (node (lf 6510288977) (lf 137998642561044) (lf 6510288977) (lf 6510288977)) (node (lf 3277077) (lf 7305703363693911605260) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3473749) (lf 936857583674327110) (lf 11074084997)) (node (lf 11142328850567662002218) (lf 1144031961552699459) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 13758980235) (lf 8265006136212335362102) (lf 13758980235) (lf 13758980235)) (node (lf 68726792429613) (lf 828759098861748272) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 918828891447050372) (lf 3211649) (lf 792716003695263766) (lf 918828891447050372)) (node (lf 9002857884217955877012) (lf 7822284264148849655836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7718232147) (lf 9298113886230101524552) (lf 7718232147) (lf 7718232147)) (node (lf 139104933028053) (lf 16845176920) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416360585) (lf 900827139535339566) (lf 9002839861568947552294) (lf 12416360585)) (node (lf 2056383) (lf 7896071249239915102252) (lf 2056383) (lf 2056383)) (node (lf 761939) (lf 882790748243132424) (lf 761939) (lf 761939)) (node (lf 139104664527037) (lf 936823496263729160) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 100617059360903) (lf 1008911880586788928) (lf 7674737348549831868472) (lf 100617059360903)) (node (lf 1613893) (lf 7822338317239982850094) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 114359612325968) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 8707754992490189996044) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 135249460641880) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 139654621323390) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 8265096208204882935862) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590573) (lf 1130537658700693552) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 149538950479884) (lf 900805692213452828) (lf 8707754997987748134934) (lf 149538950479884)) (node (lf 135801968418983) (lf 9298077833243826683932) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632900) (lf 9371900864724097204300) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 65428660084791) (lf 639588122027458568) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 14832607389) (lf 864790088998453300) (lf 8707800042780114944038) (lf 14832607389)) (node (lf 4094009373) (lf 7896161321232462676012) (lf 4094009373) (lf 4094009373)) (node (lf 1728667) (lf 1107970729612066824) (lf 1728667) (lf 1728667)) (node (lf 8523620417) (lf 828740406157443084) (lf 8523620417) (lf 8523620417))) (node (node (lf 101166211170440) (lf 954873085252239432) (lf 936856480538820676) (lf 101166211170440)) (node (lf 8412634141899923931268) (lf 9371954891426951331886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 1130504671472320532) (lf 7315693605) (lf 7315693605)) (node (lf 3522861) (lf 936830095883632660) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 882796795959738406) (lf 1106053)) (node (lf 59926672416805) (lf 136353133387852) (lf 1062963868517204048) (lf 59926672416805)) (node (lf 44535120453641) (lf 7527172400960118521908) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798631) (lf 137998776467478) (lf 7986798631) (lf 7986798631))) (node (node (lf 1138699) (lf 3244399) (lf 882786896731209748) (lf 1138699)) (node (lf 7717969971) (lf 7527055294175667142684) (lf 7717969971) (lf 7717969971)) (node (lf 8707854109071898083468) (lf 7822338327135587500096) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906513073) (lf 107762542248004) (lf 15906513073) (lf 15906513073))) (node (node (lf 10537312389) (lf 878297596391964716) (lf 8707655926492527198244) (lf 10537312389)) (node (lf 16711622839) (lf 7527055302971760164908) (lf 16711622839) (lf 16711622839)) (node (lf 48934106488855) (lf 1117015867252277334) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310192311) (lf 9002677715489687502856) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1400995) (lf 900827140072210486) (lf 9076680886557006659632) (lf 1400995)) (node (lf 8523341879) (lf 7896017207143898185774) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 936833944040112140) (lf 16980353237) (lf 16980353237)) (node (lf 3178761) (lf 7674584201973245181964) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3375437) (lf 1107982274886811696) (lf 872488965)) (node (lf 6936768500368374268044) (lf 1135023662652096579) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 110514274869385) (lf 1117010367412355124) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742795) (lf 1130511269750145062) (lf 7315742795) (lf 7315742795))) (node (node (lf 5167751181) (lf 3375485) (lf 7231871356900223533078) (lf 5167751181)) (node (lf 64324987297813) (lf 9371756723147742019612) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 9298167925027583557696) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 1130534361642156102) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642887) (lf 136350985904172) (lf 9076734923155465437220) (lf 14429642887)) (node (lf 516139) (lf 9371756731943835041836) (lf 516139) (lf 516139)) (node (lf 999917328870719638) (lf 137998239858696) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1024123) (lf 7305793433487435923464) (lf 1024123) (lf 1024123))) (node (node (lf 30239724199943) (lf 918839888039215168) (lf 1071953475720118320) (lf 30239724199943)) (node (lf 12953575609) (lf 7896071250339426730030) (lf 12953575609) (lf 12953575609)) (node (lf 123709958095056) (lf 91269868142630) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375389) (lf 8707655913298387664908) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 1071965572495687750) (lf 13221601413)) (node (lf 131403519221927) (lf 1135030262339436640) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928820162635) (lf 7527172402059630149686) (lf 59928820162635) (lf 59928820162635)) (node (lf 16980484331) (lf 891809493645049904) (lf 16980484331) (lf 16980484331))) (node (node (lf 95667109314694) (lf 774708756574732316) (lf 9002803823975835500566) (lf 95667109314694)) (node (lf 31339772698647) (lf 9298023790048298139676) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916691) (lf 9298122893429356281928) (lf 14295916691) (lf 14295916691)) (node (lf 136905641074869) (lf 138005219033176) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1269907) (lf 963865988708352046) (lf 882796793409601574) (lf 1269907)) (node (lf 1400987) (lf 9371810775139363586092) (lf 1400987) (lf 1400987)) (node (lf 1558312547454173258) (lf 936833943771676680) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 1139548160517701820) (lf 1098953083654438920) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12416508069) (lf 136352327295040) (lf 9076689898154307928120) (lf 12416508069)) (node (lf 97926681079912863791333380) (lf 9298077843139431333934) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 16845488216) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 76972793987084) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134610055) (lf 3473761) (lf 6493992585651732906004) (lf 10134610055)) (node (lf 4362477615) (lf 6420241642551826022428) (lf 4362477615) (lf 4362477615)) (node (lf 130305886871749) (lf 1117010367546572854) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 1130512370469748792) (lf 1957999) (lf 1957999))) (node (node (lf 10109185075051545919507) (lf 918841536836894748) (lf 936831192845123606) (lf 10109185075051545919507)) (node (lf 9076653869361651925158) (lf 9298113862040845713436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470319301) (lf 9371909871923351961676) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798700558169410289718) (lf 7305541231908302716936) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 19193643030) (lf 954862087988478004) (lf 91266445148198) (lf 19193643030)) (node (lf 12953559213) (lf 9371900847131911159852) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 698139315498287116) (lf 1810525) (lf 1810525)) (node (lf 211114689036352) (lf 78074721533964) (lf 211114689036352) (lf 211114689036352))) (node (node (lf 3154485291) (lf 1008916274136809539) (lf 1062957271447437380) (lf 3154485291)) (node (lf 5839069255) (lf 7084369478396991160372) (lf 5839069255) (lf 5839069255)) (node (lf 16443613413) (lf 1130512368053829652) (lf 16443613413) (lf 16443613413)) (node (lf 3506479) (lf 792716007319142422) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 91268995416102) (lf 1597573)) (node (lf 90673421238059478307651620) (lf 1135019269370642508) (lf 129749620686936) (lf 90673421238059478307651620)) (node (lf 48933703852101) (lf 9371846808334429126708) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 1130537656955863062) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3473779) (lf 891794097059708948) (lf 13624254603)) (node (lf 12282388627) (lf 1116988375568859164) (lf 12282388627) (lf 12282388627)) (node (lf 1504262754050588742) (lf 9298077853035035983936) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 130857723101360) (lf 1130534361507938372) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 14295408773) (lf 864785690951942188) (lf 7305793448880598712356) (lf 14295408773)) (node (lf 136902151184565) (lf 1116988376642601004) (lf 136902151184565) (lf 136902151184565)) (node (lf 12618104419557713788998) (lf 1144050659156279382) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9372063017957968232630) (lf 6493992579054663139336) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10773348927599370608674) (lf 954863182198366262) (lf 8707755012281399296048) (lf 10773348927599370608674)) (node (lf 12953575607) (lf 9371756733043346669614) (lf 12953575607) (lf 12953575607)) (node (lf 16980353181) (lf 85221547245580) (lf 16980353181) (lf 16980353181)) (node (lf 3358987) (lf 6494001588452941152268) (lf 3358987) (lf 3358987)))) (node (node (node (lf 1409392645) (lf 3539277) (lf 101164599935032) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 1008923970718318659) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936859236700815496) (lf 9371954894725486215220) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726059) (lf 1130517866820010022) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479093899) (lf 3506557) (lf 747680008495218710) (lf 112710479093899)) (node (lf 101716973625493) (lf 7822239228152575868956) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 9372081002112122585152) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 138002668650576) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237141) (lf 1144008874291871788) (lf 7231916401692590342182) (lf 1237141)) (node (lf 1564861) (lf 7896026213243641315372) (lf 1564861) (lf 1564861)) (node (lf 9076798001593970114710) (lf 1130485978969063432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 8707745983091911983112) (lf 2072827) (lf 2072827))) (node (node (lf 10847144907794593103878) (lf 954868685058244672) (lf 9076861030542101807152) (lf 10847144907794593103878)) (node (lf 565315) (lf 9371810776238875213870) (lf 565315) (lf 565315)) (node (lf 876611) (lf 138000521609264) (lf 876611) (lf 876611)) (node (lf 3490077) (lf 7305793435686459179020) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7231862348606289805445) (lf 3277145) (lf 114358739599440) (lf 7231862348606289805445)) (node (lf 105015105872015) (lf 1144037461594194016) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388872717) (lf 9298059833138968330294) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 96767425839152) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11678113926) (lf 783712101566103580) (lf 9076626829067826954262) (lf 11678113926)) (node (lf 65424633159703) (lf 8265042150715703230492) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 9371954905720602493000) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 138005084799080) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1279072873654419468) (lf 136351120121902) (lf 7674737338654227218470) (lf 1279072873654419468)) (node (lf 1548349) (lf 9298059827641410191404) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 85221278810120) (lf 2056413) (lf 2056413)) (node (lf 14093884496544902529086) (lf 1107960283043528712) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416508041) (lf 1135014321366990912) (lf 1098979471933505592) (lf 12416508041)) (node (lf 125907840344261) (lf 9298113871936450363438) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 130852286742638) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260711) (lf 1098955282677825548) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 7674593213570546450452) (lf 13355901063)) (node (lf 106114751783085) (lf 7379472334386467536924) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323589) (lf 9298167919530025418806) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503584176538450182190) (lf 1130533261190987832) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 7748434236364146507923) (lf 963856087936163868) (lf 1098960780235833366) (lf 7748434236364146507923)) (node (lf 1515577) (lf 9298122869240100470812) (lf 1515577) (lf 1515577)) (node (lf 134705007206549) (lf 1135043459230433356) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775538359) (lf 8707493781512778776584) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 19193643030) (lf 1008905283517022260) (lf 7231952435987167510576) (lf 19193643030)) (node (lf 12685058205) (lf 9371909854331165917228) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 738675560435449868) (lf 6510321693) (lf 6510321693)) (node (lf 3219847) (lf 6493920523659648335884) (lf 3219847) (lf 3219847))) (node (node (lf 11745468587) (lf 136352865214536) (lf 936857581124190278) (lf 11745468587)) (node (lf 1035945575462789314) (lf 8264961099116549947444) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547813) (lf 85222084116500) (lf 16443547813) (lf 16443547813)) (node (lf 3391797) (lf 82472902262806) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155653) (lf 3277113) (lf 792723703900536868) (lf 155653)) (node (lf 15771984011) (lf 954875282128011340) (lf 1098987168514900038) (lf 15771984011)) (node (lf 1646665) (lf 7527136372163099492404) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 792718756635082774) (lf 7986815079) (lf 7986815079))) (node (node (lf 1188989884648439812) (lf 3260777) (lf 792714905257377812) (lf 1188989884648439812)) (node (lf 12953460909) (lf 1116987276057215004) (lf 12953460909) (lf 12953460909)) (node (lf 121509793800333) (lf 7527172407557188288576) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718383) (lf 891820488761327684) (lf 17114718383) (lf 17114718383))) (node (node (lf 10182836931262867980292) (lf 136349911375900) (lf 7674593222366639472676) (lf 10182836931262867980292)) (node (lf 106115288719541) (lf 1135043456009207836) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098995421161226388) (lf 9298122900026426048596) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775440055) (lf 891790800672309256) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15033958556) (lf 1135006073083625524) (lf 7305793455477668479024) (lf 15033958556)) (node (lf 1564735) (lf 1144050656337707052) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 1130500272888872972) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 6051207673089068548108) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3342661) (lf 882802293517877296) (lf 1204363)) (node (lf 130303739125925) (lf 963886881576763476) (lf 1108015258624950376) (lf 130303739125925)) (node (lf 57729259970569) (lf 9298077846437966217268) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760200) (lf 891802896575283236) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1946263563) (lf 3228023) (lf 6125057705276382412822) (lf 1946263563)) (node (lf 31339638579237) (lf 7379508363183486566428) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712209) (lf 9298113881832055013440) (lf 1712209) (lf 1712209)) (node (lf 111830139851395719213236274) (lf 108862053744710) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7822230220957683957892) (lf 918828887084392492) (lf 891802893152731172) (lf 7822230220957683957892)) (node (lf 16711688377) (lf 7379508371979579588652) (lf 16711688377) (lf 16711688377)) (node (lf 118211661586583) (lf 1144052860461236348) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712122612) (lf 7231916385199915925512) (lf 16712122612) (lf 16712122612))) (node (node (lf 15369347237) (lf 136351656206390) (lf 936845486496284720) (lf 15369347237)) (node (lf 17114325167) (lf 8264961095818015064110) (lf 17114325167) (lf 17114325167)) (node (lf 139653010940118) (lf 1130537656284774412) (lf 139653010940118) (lf 139653010940118)) (node (lf 3490065) (lf 8707610877302113878028) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 107761669832772) (lf 4630814725)) (node (lf 61026049810471) (lf 1135024764781297750) (lf 61026049810471) (lf 61026049810471)) (node (lf 630859) (lf 7527136373262611120182) (lf 630859) (lf 630859)) (node (lf 68726792478797) (lf 1130534359494672422) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552966797) (lf 3473791) (lf 7231916392896497319958) (lf 112711552966797)) (node (lf 9002857885867424759972) (lf 9371765730346996776988) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 9371864833728054919240) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576213) (lf 1130534362313244752) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416376969) (lf 864786790463569966) (lf 8781442903887011250214) (lf 12416376969)) (node (lf 1564851) (lf 7379562415175108132908) (lf 1564851) (lf 1564851)) (node (lf 1549287205854937160) (lf 1130500272620437512) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 8389566573) (lf 8707754990291166740488) (lf 8389566573) (lf 8389566573))) (node (node (lf 12282290311) (lf 963875879145463872) (lf 882806687940509752) (lf 12282290311)) (node (lf 1630403) (lf 1117002670428192814) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 108862054187078) (lf 1876163) (lf 1876163)) (node (lf 3473695) (lf 7674737324360576057356) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617434119) (lf 3440987) (lf 129751902421080) (lf 2617434119)) (node (lf 8781442908838841073806) (lf 138555109695612) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827885064449117683724) (lf 1117004869988352054) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484269) (lf 1071953478740197424) (lf 16980484269) (lf 16980484269))) (node (node (lf 5436219401) (lf 864780749122306076) (lf 7674737329858134196246) (lf 5436219401)) (node (lf 101717107957927) (lf 7896125283639350624284) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 8265096220299510841420) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298276040562678857908) (lf 1108015258960576620) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12684861589) (lf 1144009971319988270) (lf 9076689888258703278118) (lf 12684861589)) (node (lf 4094074925) (lf 1117004869317263404) (lf 4094074925) (lf 4094074925)) (node (lf 1826971) (lf 1130534357481406472) (lf 1826971) (lf 1826971)) (node (lf 9408965512754617893054) (lf 738668413609869324) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 828759099600830600) (lf 918844286085726280) (lf 891820484265033796) (lf 828759099600830600)) (node (lf 117111747289221) (lf 9371909855430677545006) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 1130494775867523092) (lf 7047258149) (lf 7047258149)) (node (lf 3391789) (lf 792714907807514644) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286727) (lf 3506491) (lf 90169483657252) (lf 286727)) (node (lf 59926403964965) (lf 963882483530252364) (lf 9076861042636729712710) (lf 59926403964965)) (node (lf 40136939708425) (lf 1116998272784269364) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 1130512368188047382) (lf 7449927751) (lf 7449927751))) (node (node (lf 1122437) (lf 3244397) (lf 9076590799171296296980) (lf 1122437)) (node (lf 1466419) (lf 6715398554930970476572) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 1117002671636152384) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960209) (lf 107762542116932) (lf 16040960209) (lf 16040960209))) (node (node (lf 12147925139) (lf 1144000075715338268) (lf 7674638258362913259556) (lf 12147925139)) (node (lf 12953526455) (lf 6715398563727063498796) (lf 12953526455) (lf 12953526455)) (node (lf 48934106587207) (lf 1135043459767304276) (lf 48934106587207) (lf 48934106587207)) (node (lf 135805995245751) (lf 1071934785767456776) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 417827) (lf 864791194952532022) (lf 8707746005082144538672) (lf 417827)) (node (lf 8523358271) (lf 7379508373079091216430) (lf 8523358271) (lf 8523358271)) (node (lf 16980386013) (lf 1130511268005314572) (lf 16980386013) (lf 16980386013)) (node (lf 3514795) (lf 6125057699778824273932) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3293511) (lf 96766553554992) (lf 1597587)) (node (lf 103915460010125) (lf 136353669611587) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745161) (lf 9298113875234985246772) (lf 57730333745161) (lf 57730333745161)) (node (lf 197919140266056) (lf 792724804284579878) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 5167489029) (lf 3449251) (lf 738672808166719510) (lf 5167489029)) (node (lf 31339638464533) (lf 8264952078723155656732) (lf 31339638464533) (lf 31339638464533)) (node (lf 663625) (lf 9298122889031309770816) (lf 663625) (lf 663625)) (node (lf 16577880275) (lf 1062958374113345606) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159251) (lf 1008900885470511148) (lf 8707800041680603316260) (lf 12282159251)) (node (lf 499763) (lf 8264952087519248678956) (lf 499763) (lf 499763)) (node (lf 135804653068439) (lf 698134917183275016) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712122552) (lf 792708308187611144) (lf 16712122552) (lf 16712122552))) (node (node (lf 125906229502117) (lf 900825489529700416) (lf 9076734929752535203888) (lf 125906229502117)) (node (lf 4362575921) (lf 7379562416274619760686) (lf 4362575921) (lf 4362575921)) (node (lf 1585320401323098192) (lf 85222218645526) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162391) (lf 7674638245168773726220) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3539285) (lf 108861181329478) (lf 13221568645)) (node (lf 11142328850567662002214) (lf 136354475565152) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 15772246155) (lf 1116998272918487094) (lf 15772246155) (lf 15772246155)) (node (lf 68726792233005) (lf 1130504673351368752) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828892453707914) (lf 3244417) (lf 792716004769005590) (lf 918828892453707914)) (node (lf 9002857885867424645268) (lf 7896071240443822080028) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839151123) (lf 9371900862525073948744) (lf 5839151123) (lf 5839151123)) (node (lf 139104933028021) (lf 129752774836312) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1515657) (lf 918829992434565166) (lf 7305793449980110340134) (lf 1515657)) (node (lf 1466539) (lf 8265006130714777223212) (lf 1466539) (lf 1466539)) (node (lf 761931) (lf 1130511267736879112) (lf 761931) (lf 761931)) (node (lf 1139548161054703836) (lf 8707800026287440527368) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 127005875364007) (lf 1008911876090257472) (lf 891813887195267128) (lf 127005875364007)) (node (lf 46734412161093) (lf 7896125293534955274286) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 114358739755088) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 9002902897670079692812) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 1108015260235645036) (lf 10134560903)) (node (lf 1450033) (lf 1144052854756982908) (lf 1450033) (lf 1450033)) (node (lf 114912724082885) (lf 1117009268034928694) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307497500845) (lf 1107982275759226928) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 149538950479880) (lf 900827138327379996) (lf 8781541974282720559126) (lf 149538950479880)) (node (lf 135802505322663) (lf 9371864809538799108124) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762089264516544363790356) (lf 8265105227498765598796) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826975031351) (lf 5534653800828964536328) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 103914386137229) (lf 900827139937992756) (lf 8781587019075087368230) (lf 103914386137229)) (node (lf 8389107757) (lf 8265096202707324796972) (lf 8389107757) (lf 8389107757)) (node (lf 2056395) (lf 1130538755527983112) (lf 2056395) (lf 2056395)) (node (lf 8389402689) (lf 882783601685987340) (lf 8389402689) (lf 8389402689))) (node (node (lf 101166882275464) (lf 963880282359513160) (lf 936856481612562500) (lf 101166882275464)) (node (lf 8412670170696942895236) (lf 1135043457217167406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 882790749048438804) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 1098959682469265428) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 891803995214495782) (lf 1138821)) (node (lf 59926672416781) (lf 136353132675139) (lf 1107999865461997648) (lf 59926672416781)) (node (lf 57730333745223) (lf 8265042163909842763828) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 1062934734277804054) (lf 6912794663) (lf 6912794663))) (node (node (lf 1197998185629450251) (lf 3285391) (lf 882786897804951572) (lf 1197998185629450251)) (node (lf 12282405043) (lf 7822203199355556839452) (lf 12282405043) (lf 12282405043)) (node (lf 7449747531) (lf 7896125303430559924288) (lf 7449747531) (lf 7449747531)) (node (lf 15973843152) (lf 138001863475268) (lf 15973843152) (lf 15973843152))) (node (node (lf 12147990677) (lf 810742501865848876) (lf 8781442902787499622436) (lf 12147990677)) (node (lf 16711622839) (lf 7822203208151649861676) (lf 16711622839) (lf 16711622839)) (node (lf 65426915254295) (lf 9298167937122211463254) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805189939383) (lf 6124994647185017716744) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1466531) (lf 918834390481076278) (lf 7674737344151785357360) (lf 1466531)) (node (lf 516143) (lf 8264952088618760306734) (lf 516143) (lf 516143)) (node (lf 14832803997) (lf 85221547114508) (lf 14832803997) (lf 14832803997)) (node (lf 3211529) (lf 738667310608580620) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 882806691564388408) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 1135023667417153620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614601) (lf 9298122882434240004148) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960491) (lf 891803996086911014) (lf 7449960491) (lf 7449960491))) (node (node (lf 42334217805837) (lf 3391869) (lf 7305658333195195957270) (lf 42334217805837)) (node (lf 93091568025198314593337364) (lf 7084369465202851627036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 9371954901322555981888) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 1130537660177088582) (lf 2007157) (lf 2007157))) (node (node (lf 14429905047) (lf 136350985117740) (lf 90166933520420) (lf 14429905047)) (node (lf 1007679) (lf 7084369473998944649260) (lf 1007679) (lf 1007679)) (node (lf 1108007568553951382) (lf 698139315229851656) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1040507) (lf 7674728314962298044424) (lf 1040507) (lf 1040507))) (node (node (lf 56628540203047) (lf 918839882200670272) (lf 1098975073886994480) (lf 56628540203047)) (node (lf 12953575601) (lf 8265006131814288850990) (lf 12953575601) (lf 12953575601)) (node (lf 843877) (lf 137999850520614) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 9076590794773249785868) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3539287) (lf 1098987170259959878) (lf 11074183301)) (node (lf 105015240155279) (lf 1135030259721961539) (lf 105015240155279) (lf 105015240155279)) (node (lf 42336231399437) (lf 7896107283534492270646) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726093) (lf 1130512369932877872) (lf 15906726093) (lf 15906726093))) (node (node (lf 9597698182) (lf 774704902311346204) (lf 7305739397988488773654) (lf 9597698182)) (node (lf 65424767508519) (lf 9371810766343270563868) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309215443) (lf 9371909869724328706120) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461525) (lf 129752774836328) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269899) (lf 1008901984982138926) (lf 8707745999584586399782) (lf 1269899)) (node (lf 2056363) (lf 7527172396562072010796) (lf 2056363) (lf 2056363)) (node (lf 1827037) (lf 1130517864806744072) (lf 1827037) (lf 1827037)) (node (lf 9335178535360133824700) (lf 1107960283043397640) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11208532105) (lf 136352529645632) (lf 936849883469054008) (lf 11208532105)) (node (lf 97926681115941660810297348) (lf 9371864819434403758126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 10403037288) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 1062926485121859596) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 7305649324896429572116) (lf 11208351879)) (node (lf 4362477613) (lf 6641602571436743295004) (lf 4362477613) (lf 4362477613)) (node (lf 112713566560397) (lf 9298122883533751631926) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960495) (lf 1130517868027969592) (lf 7449960495) (lf 7449960495))) (node (node (lf 10134659219) (lf 954852741669879836) (lf 9076734915458884042774) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 9371900838335818137628) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112149942421) (lf 1117015866581188684) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798732086115580952630) (lf 7674476113383164837896) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 2342934) (lf 954862082686738484) (lf 1062940778773020710) (lf 2342934)) (node (lf 12953559197) (lf 8265105209906579554348) (lf 12953559197) (lf 12953559197)) (node (lf 6510321749) (lf 1130484879725854732) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 78074721665036) (lf 3162371) (lf 3162371))) (node (node (lf 3154468875) (lf 1008916280780783688) (lf 1062957271447568452) (lf 3154468875)) (node (lf 98531217821732469624815622) (lf 7379517383576880857140) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 1130517865612050452) (lf 15906676933) (lf 15906676933)) (node (lf 3522863) (lf 882787999866716182) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1062940781054885926) (lf 1138823)) (node (lf 90673421184014633310388236) (lf 1144026466477916236) (lf 135247849914456) (lf 90673421184014633310388236)) (node (lf 57729796874309) (lf 7822338320538517733428) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 1130538756467507222) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 3277173) (lf 81370840498196) (lf 11476787339)) (node (lf 16308953267) (lf 9297942725255005323292) (lf 16308953267) (lf 16308953267)) (node (lf 183623811153990) (lf 9371864829330008408128) (lf 183623811153990) (lf 183623811153990)) (node (lf 15973613744) (lf 1130537660042870852) (lf 15973613744) (lf 15973613744))) (node (node (lf 14295670933) (lf 878307491996762156) (lf 7674728330355460833316) (lf 14295670933)) (node (lf 1515701) (lf 9297942734051098345516) (lf 1515701) (lf 1515701)) (node (lf 12617969311018801217558) (lf 9372081014206750490710) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 9150697582724241866934) (lf 7674584199774221926408) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10773348923200854310916) (lf 963870381587324982) (lf 8781541988576371720240) (lf 10773348923200854310916)) (node (lf 12953575599) (lf 7084369475098456277038) (lf 12953575599) (lf 12953575599)) (node (lf 9298167940976408625308) (lf 137998105378828) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3244301) (lf 7231871351402665394188) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 1098979473678565432) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 1008923977362178134) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 110514207752328) (lf 1135043457619820596) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040943819) (lf 137999850078246) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835723) (lf 3539325) (lf 8707610882799672016918) (lf 112711552835723)) (node (lf 134702591025317) (lf 7896026204447548293148) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206733) (lf 7822338331533634011208) (lf 15101206733) (lf 15101206733)) (node (lf 13724904574675183108148) (lf 114359612014672) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10134659209) (lf 1144008871808360492) (lf 7305703377987562766374) (lf 10134659209)) (node (lf 1548467) (lf 8264961094718503436332) (lf 1548467) (lf 1548467)) (node (lf 53332287348821) (lf 738675560167014408) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089211) (lf 9002893888271801679880) (lf 2089211) (lf 2089211))) (node (node (lf 10847144912192639614982) (lf 954868679756505152) (lf 9076870037741356564528) (lf 10847144912192639614982)) (node (lf 581699) (lf 7527172397661583638574) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 101165472792632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 7674728317161321299980) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3293529) (lf 1062963870799069264) (lf 1105927)) (node (lf 131403384938639) (lf 1144037459110920259) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 9371846809433940754486) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484325) (lf 138000521166896) (lf 16980484325) (lf 16980484325))) (node (node (lf 95667109314694) (lf 878297595318222876) (lf 7305793441184017317910) (lf 95667109314694)) (node (lf 93694038668630720082395158) (lf 1117002669220233244) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933972369477) (lf 1135043458961997896) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298276040563618513076) (lf 138005219033192) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1279072875734867988) (lf 136351119335470) (lf 891803991590617126) (lf 1279072875734867988)) (node (lf 4362575925) (lf 9371846803936382615596) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 137997836943368) (lf 1810587) (lf 1810587)) (node (lf 1148555360443678942) (lf 9003074032256896827400) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12416589989) (lf 1144019866924613667) (lf 1107986671322464312) (lf 12416589989)) (node (lf 112713432342661) (lf 9371900848231422787630) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 138004682358894) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 9076861010750892507148) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 7231916391796985692180) (lf 13356032135)) (node (lf 11879702701) (lf 7527046286976412385308) (lf 11879702701) (lf 11879702701)) (node (lf 114912724033677) (lf 9371954895824997842998) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718443) (lf 1130534360702631992) (lf 17114718443) (lf 17114718443))) (node (node (lf 1220629) (lf 963877533110681628) (lf 1062931982680129558) (lf 1220629)) (node (lf 35737953558581) (lf 9371909845535072895004) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 1144050658485190732) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204444672231) (lf 9002641686692668473352) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1581213) (lf 1008905279020490804) (lf 7305739412282139934768) (lf 1581213)) (node (lf 16980091061) (lf 1117015864433705004) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 747682759690207244) (lf 6241820749) (lf 6241820749)) (node (lf 3252619) (lf 7305577262904345001996) (lf 3252619) (lf 3252619))) (node (node (lf 11611234443) (lf 1135017068199903304) (lf 8781587036667273412678) (lf 11611234443)) (node (lf 963880284776317062) (lf 1116992775226048564) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15369543845) (lf 137998642249748) (lf 15369543845) (lf 15369543845)) (node (lf 3424565) (lf 82472902393878) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 882795696448110628) (lf 548869)) (node (lf 8633859947400709554314) (lf 954875276826345539) (lf 1107994367903858758) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 7822284277342989189172) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 1130500273559961622) (lf 7047274567) (lf 7047274567))) (node (node (lf 1122439) (lf 3309929) (lf 8707655917696434176020) (lf 1122439)) (node (lf 1450157) (lf 9297933718055750565916) (lf 1450157) (lf 1450157)) (node (lf 130305886822541) (lf 7822320312737077985344) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773485231) (lf 891820486613844036) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10182981046450943836164) (lf 1134996726765027356) (lf 6789194542823244169252) (lf 10182981046450943836164)) (node (lf 12416639157) (lf 1144050655263965212) (lf 12416639157) (lf 12416639157)) (node (lf 9003002017000365523092) (lf 1117015867118059604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775308983) (lf 936826796946096136) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 303139) (lf 1135006070465912884) (lf 7674728336952530599984) (lf 303139)) (node (lf 4362592311) (lf 9372080991117006307372) (lf 4362592311) (lf 4362592311)) (node (lf 8389369885) (lf 828747552983023628) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 6124994649384040972300) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3162439) (lf 891809492772634672) (lf 1335435)) (node (lf 97318390243469) (lf 1008922871206674499) (lf 9076870070726705397868) (lf 97318390243469)) (node (lf 57730333810761) (lf 9371864822732938641460) (lf 57730333810761) (lf 57730333810761)) (node (lf 197919140266084) (lf 1130512369127571492) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 3020005387) (lf 3252619) (lf 6493992586751244533782) (lf 3020005387)) (node (lf 31339638579221) (lf 7527082315773431414812) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223437) (lf 9371900858127027437632) (lf 6510223437) (lf 6510223437)) (node (lf 16577896691) (lf 138001997561926) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 918841537910636588) (lf 9076689887159191650340) (lf 1237015)) (node (lf 16711688377) (lf 7527082324569524437036) (lf 16711688377) (lf 16711688377)) (node (lf 135804116164759) (lf 10403037307) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905708437688) (lf 7305703361494888349704) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12148056197) (lf 1135007172595253302) (lf 8707800048277673082928) (lf 12148056197)) (node (lf 1144019871287656622) (lf 1116992774823395374) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1843297) (lf 1130538755796418572) (lf 1843297) (lf 1843297)) (node (lf 3522835) (lf 6789194529629104635916) (lf 3522835) (lf 3522835)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 1071964472984059972) (lf 9463472261)) (node (lf 11142112670088899674150) (lf 1135024762163740739) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 876619) (lf 7822284278442500816950) (lf 876619) (lf 876619)) (node (lf 68726792478765) (lf 1130537658029604902) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 774704907278172292) (lf 3506559) (lf 7305703369191469744150) (lf 774704907278172292)) (node (lf 9002857885867424759956) (lf 7379562406379015110684) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7718215763) (lf 8265096218100487585864) (lf 7718215763) (lf 7718215763)) (node (lf 139104664576181) (lf 1130538760359821392) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220745) (lf 878307492130979886) (lf 9076590809066900946982) (lf 1220745)) (node (lf 1564843) (lf 7527136367765052981292) (lf 1564843) (lf 1564843)) (node (lf 1549291054346977352) (lf 828747552714588168) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 8389566525) (lf 9076689871766028861448) (lf 8389566525) (lf 8389566525))) (node (node (lf 15503646887) (lf 963877535526600768) (lf 882806689014251576) (lf 15503646887)) (node (lf 1663171) (lf 9298059828740921819182) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 108861181616198) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 891789697939456012) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764917767) (lf 3473755) (lf 130851414065240) (lf 4764917767)) (node (lf 8781505959783715651726) (lf 139654621061246) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 9298077847537477845046) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 1130534360165761072) (lf 15906480301) (lf 15906480301))) (node (node (lf 149536802701320) (lf 864776894858919964) (lf 891795195497594902) (lf 149536802701320)) (node (lf 135802102669479) (lf 8265060165114212745244) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327403610133) (lf 1117009269511323724) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 1130538762238869612) (lf 2023543) (lf 2023543))) (node (node (lf 12684861581) (lf 819754092724666420) (lf 936839987864404006) (lf 12684861581)) (node (lf 4094074909) (lf 9298077842039919706156) (lf 4094074909) (lf 4094074909)) (node (lf 1728715) (lf 1098963530357309448) (lf 1728715) (lf 1728715)) (node (lf 8523849825) (lf 747675612864626700) (lf 8523849825) (lf 8523849825))) (node (node (lf 101166882275492) (lf 918844280247222339) (lf 891820485338775620) (lf 101166882275492)) (node (lf 8412670172896167502018) (lf 1117015864567922734) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 792718756500865044) (lf 7852630117) (lf 7852630117)) (node (lf 3457325) (lf 882786900355088404) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 90169483788324) (lf 548871)) (node (lf 59926403964941) (lf 1008918477656555596) (lf 9076897071433748742214) (lf 59926403964941)) (node (lf 48933703852103) (lf 9298023803242437673012) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927719) (lf 1130517865746268182) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490004101) (lf 3309933) (lf 9002839851673342902292) (lf 13490004101)) (node (lf 3691421747) (lf 7084333436405832597532) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 9298059838636526469184) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960177) (lf 107760394633284) (lf 16040960177) (lf 16040960177))) (node (node (lf 14295408787) (lf 1144021518205829148) (lf 792723700276658212) (lf 14295408787)) (node (lf 136902151184567) (lf 7084333445201925619756) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106587159) (lf 1144050659022061652) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310323415) (lf 1098956383531728904) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1351843) (lf 864791188510081078) (lf 8781532981377116962864) (lf 1351843)) (node (lf 4228309039) (lf 7527082325669036064814) (lf 4228309039) (lf 4228309039)) (node (lf 15101304989) (lf 891797947766325260) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 6493992581253686394892) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 1062946278613024816) (lf 7158066364012550996100)) (node (lf 130304812884133) (lf 136353670520916) (lf 130304812884133) (lf 130304812884133)) (node (lf 99135164195684672269221896) (lf 9371900851529957670964) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 197919140249672) (lf 1130500274633703462) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 3020136461) (lf 3187075) (lf 9076536757075279380502) (lf 3020136461)) (node (lf 64325255864357) (lf 1116991674103791644) (lf 64325255864357) (lf 64325255864357)) (node (lf 794705) (lf 9371909865326282195008) (lf 794705) (lf 794705)) (node (lf 16577880243) (lf 1130533262130511942) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642899) (lf 1008900880973979692) (lf 8781587017975575740452) (lf 14429642899)) (node (lf 499755) (lf 1116991675177533484) (lf 499755) (lf 499755)) (node (lf 135804116066455) (lf 1130480481410842632) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712106168) (lf 9002803816279254106120) (lf 16712106168) (lf 16712106168))) (node (node (lf 8412526040113556504708) (lf 900825483422752832) (lf 96764003287088) (lf 8412526040113556504708)) (node (lf 4362543153) (lf 7527136368864564609070) (lf 4362543153) (lf 4362543153)) (node (lf 15101321425) (lf 137998776778774) (lf 15101321425) (lf 15101321425)) (node (lf 3277079) (lf 792710506137124876) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 108861181460550) (lf 10000375941)) (node (lf 97318524510351) (lf 136354475016259) (lf 97318524510351) (lf 97318524510351)) (node (lf 1053954476615417994) (lf 9298023804341949300790) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13429788191944845590604) (lf 882802294390292528) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7527046286980775231620) (lf 3277185) (lf 8707655918795945803798) (lf 7527046286980775231620)) (node (lf 1499191) (lf 8265006121918684200988) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 8265105225299742343240) (lf 14430150867) (lf 14430150867)) (node (lf 136905641205973) (lf 138004547862616) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 101165137297544) (lf 918841538044854318) (lf 7674728331454972461094) (lf 101165137297544)) (node (lf 1466523) (lf 1116998272247398444) (lf 1466523) (lf 1466523)) (node (lf 1007709) (lf 891797947497889800) (lf 1007709) (lf 1007709)) (node (lf 1139548161054703804) (lf 74773770731528) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8486322024707295297670) (lf 1008913531800387648) (lf 891813888269008952) (lf 8486322024707295297670)) (node (lf 97926681115943860034904130) (lf 8265060175009817395246) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 10403037272) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 936825694213242892) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 6124994653782087483412) (lf 11208302727)) (node (lf 35737416622125) (lf 1144052852273938499) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323595) (lf 9298113876334496874550) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127393965) (lf 1130538758212337712) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1225023082331209736) (lf 918823944650850332) (lf 9002902903167637831702) (lf 1225023082331209736)) (node (lf 135801968320663) (lf 8265096193911231774748) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400632852) (lf 1117010369022967884) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13798732086116386390102) (lf 6124949611188743929864) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 121506572181645) (lf 918833290969448500) (lf 9002947947960004640806) (lf 121506572181645)) (node (lf 8389107741) (lf 1117009267363840044) (lf 8389107741) (lf 8389107741)) (node (lf 1663131) (lf 85221681758220) (lf 1663131) (lf 1663131)) (node (lf 211114689265760) (lf 891790800940744716) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 101166882259080) (lf 963880284506996808) (lf 8707800059272789360708) (lf 101166882259080)) (node (lf 8412670172895966150788) (lf 1144050656471924782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 1130511268542185492) (lf 7852564517) (lf 7852564517)) (node (lf 3408175) (lf 738672811790598166) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 936839991488282662) (lf 1204357)) (node (lf 59926403915789) (lf 1135019267223158860) (lf 1062963868517335120) (lf 59926403915789)) (node (lf 48933166964745) (lf 1117002670830846004) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577847527) (lf 1130533258909286422) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 3482023) (lf 7674737328758622568468) (lf 9597722763)) (node (lf 12148170899) (lf 7895990175650529263644) (lf 12148170899) (lf 12148170899)) (node (lf 7449747527) (lf 8265060184905422045248) (lf 7449747527) (lf 7449747527)) (node (lf 15973843120) (lf 1062957274601717828) (lf 15973843120) (lf 15973843120))) (node (node (lf 14295474325) (lf 810742495423397932) (lf 9076590807967389319204) (lf 14295474325)) (node (lf 12953526453) (lf 7895990184446622285868) (lf 12953526453) (lf 12953526453)) (node (lf 65426781003799) (lf 9371954913417183887446) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372063017957968363734) (lf 7305586267904576503816) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1351717) (lf 918834384642531382) (lf 891809489148756016) (lf 1351717)) (node (lf 8523341871) (lf 1116991675311751214) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 76974069055500) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 738667311682322444) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 891813890819145784) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 1144030862041055299) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455598217) (lf 1117015864970575924) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 1130512369261789222) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017453136196747268) (lf 3416479) (lf 7674593214670058078230) (lf 81000834017453136196747268)) (node (lf 93091568025196665124454420) (lf 7379517370382741323804) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510223433) (lf 1135043458425126976) (lf 6510223433) (lf 6510223433)) (node (lf 68727329415221) (lf 1130538759688732742) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118209782145171) (lf 1135001675037114412) (lf 1107975676206186532) (lf 118209782145171)) (node (lf 417835) (lf 7379517379178834346028) (lf 417835) (lf 417835)) (node (lf 1108003719927611542) (lf 1130484879457419272) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007731) (lf 882780299661443080) (lf 1007731) (lf 1007731))) (node (node (lf 10846928735012479320070) (lf 918841539252813888) (lf 1107982273275953200) (lf 10846928735012479320070)) (node (lf 12953559225) (lf 1116998272381616174) (lf 12953559225) (lf 12953559225)) (node (lf 942181) (lf 96767426281520) (lf 942181) (lf 942181)) (node (lf 3440925) (lf 7305739392490930634764) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3178841) (lf 1107994369514717254) (lf 13221666949)) (node (lf 131403519221903) (lf 1135030264486920288) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551710733) (lf 8265042165009354391606) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726061) (lf 936845489918836784) (lf 15906726061) (lf 15906726061))) (node (node (lf 95667109314694) (lf 878296495806578716) (lf 828744800714293270) (lf 95667109314694)) (node (lf 65424767508503) (lf 7527172387765978988572) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134419) (lf 1117015866312753224) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461493) (lf 138004547862632) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1286173) (lf 1008901980485607470) (lf 8781532975879558823974) (lf 1286173)) (node (lf 2056347) (lf 8265042159511796252716) (lf 2056347) (lf 2056347)) (node (lf 1810643) (lf 85221278679048) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 1062924286098735112) (lf 2089087) (lf 2089087))) (node (node (lf 12416589991) (lf 1135012670153392192) (lf 936849884542795832) (lf 12416589991)) (node (lf 97926681115943859833552900) (lf 8265096203806836424750) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 16845488232) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 1098955282677694476) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 7674584206371291693076) (lf 13355835527)) (node (lf 1369129474381430828) (lf 6715389547731715719196) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130305886871693) (lf 9371909859828724056118) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449927727) (lf 138001058037816) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013707411) (lf 954848888547205148) (lf 82470352125974) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 8265105201110486532124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134705007206597) (lf 9298167931624653324364) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204444672243) (lf 630578720528236552) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 19193643030) (lf 963869282075697204) (lf 1062940778773151782) (lf 19193643030)) (node (lf 16980123837) (lf 1117010366875484204) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 698140415009931276) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 1062927586781134860) (lf 3187075) (lf 3187075))) (node (node (lf 7181033515) (lf 136352864952392) (lf 9076861041537218084932) (lf 7181033515)) (node (lf 127008023060679) (lf 7527091336166825705524) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 85222083985428) (lf 15906676901) (lf 15906676901)) (node (lf 3178801) (lf 891795199121473558) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1071947980309643302) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 1144026463994478659) (lf 1108015258624950360) (lf 90673421238059478307651596)) (node (lf 44535120437257) (lf 7896125296833490157620) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 792723704772952100) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3309941) (lf 1062930883168370708) (lf 13624270987)) (node (lf 16308920467) (lf 9371729701549977747484) (lf 16308920467) (lf 16308920467)) (node (lf 183625824469066) (lf 7896161332227578953792) (lf 183625824469066) (lf 183625824469066)) (node (lf 15839396016) (lf 1130538759554515012) (lf 15839396016) (lf 15839396016))) (node (node (lf 99516339626117) (lf 900814488306286627) (lf 882795693897973796) (lf 99516339626117)) (node (lf 16711622837) (lf 9371729710346070769708) (lf 16711622837) (lf 16711622837)) (node (lf 12618104419557713788950) (lf 1135043460572610656) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9372063017957162926262) (lf 8707601867903835865096) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10773348927598900822020) (lf 1008906383028650038) (lf 9002902917461288992816) (lf 10773348927598900822020)) (node (lf 17114341567) (lf 7379517380278345973806) (lf 17114341567) (lf 17114341567)) (node (lf 15101321431) (lf 1062934733606715404) (lf 15101321431) (lf 15101321431)) (node (lf 3375377) (lf 7305658327697637818380) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630618117) (lf 3408207) (lf 891820487888912452) (lf 4630618117)) (node (lf 1433647) (lf 136353803845699) (lf 1433647) (lf 1433647)) (node (lf 114362699792520) (lf 1144050656874577972) (lf 114362699792520) (lf 114362699792520)) (node (lf 16040943787) (lf 137999850209318) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049477) (lf 3359103) (lf 8781397859094644441110) (lf 95118293049477)) (node (lf 134702859460773) (lf 8264961085922410414108) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101206729) (lf 8265060189303468556360) (lf 15101206729) (lf 15101206729)) (node (lf 139104933028083) (lf 138002668781648) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12416376981) (lf 1144021519279570988) (lf 7674638259462424887334) (lf 12416376981)) (node (lf 1548459) (lf 1116992774689177644) (lf 1548459) (lf 1548459)) (node (lf 48934106603593) (lf 747682759421771784) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056435) (lf 7674737322161552801800) (lf 2056435) (lf 2056435))) (node (node (lf 12282355879) (lf 954870336271843392) (lf 9076897059339120836656) (lf 12282355879)) (node (lf 614467) (lf 7822320302841473335342) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 138001058480184) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 882782498684698636) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543577607) (lf 3342681) (lf 1071971070053826640) (lf 1543577607)) (node (lf 131404458745999) (lf 1144037463741677664) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928551661581) (lf 7822338321638029361206) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676941) (lf 96767425970224) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288440841) (lf 810737553593761820) (lf 7674728322658879438870) (lf 3288440841)) (node (lf 93696104730989123407855654) (lf 9298059818845317169180) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369429) (lf 1144050658216755272) (lf 48933972369429) (lf 48933972369429)) (node (lf 9298276040563618382004) (lf 1071986464089030764) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1279072875734867980) (lf 1135002774548742190) (lf 891803992664358950) (lf 1279072875734867980)) (node (lf 4362575917) (lf 7822338316140471222316) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 1062934733338279944) (lf 1827027) (lf 1827027)) (node (lf 1148555360443678910) (lf 9076861008551869251592) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 11879620745) (lf 1144019869408149568) (lf 1098979471933636664) (lf 11879620745)) (node (lf 125908377215173) (lf 8265105211006091182126) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 138005085012084) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 9076897039547911536652) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 7305703368091958116372) (lf 7305658333200028598407)) (node (lf 12953460911) (lf 7822194192156302082076) (lf 12953460911) (lf 12953460911)) (node (lf 121510062301325) (lf 1135043457754038326) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943791) (lf 1098979472403497016) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004465171) (lf 1008895937198424092) (lf 9076861016248450646038) (lf 29139004465171)) (node (lf 171527639580724) (lf 1117015863359963164) (lf 171527639580724) (lf 171527639580724)) (node (lf 1098999269653364932) (lf 9372081008709192351820) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204444672215) (lf 9076428662987640897544) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1843357) (lf 1008913530995081268) (lf 7674674293757002055728) (lf 1843357)) (node (lf 12684992669) (lf 9298167914032467279916) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 1130494775330652172) (lf 8389369941) (lf 8389369941)) (node (lf 3285391) (lf 7674512144379207122956) (lf 3285391) (lf 3285391))) (node (node (lf 15772000427) (lf 1135017065582231619) (lf 9076734941847163109446) (lf 15772000427)) (node (lf 1035937878814244998) (lf 9297978767246163886132) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1099008066820014244) (lf 1130534358286712852) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3424567) (lf 1062931984961863702) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 891802895702868004) (lf 90119)) (node (lf 1417261) (lf 963882481382768716) (lf 1062958370959196230) (lf 1417261)) (node (lf 48933166964805) (lf 7896071253637961613364) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274535) (lf 1130504671606538262) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490004103) (lf 3342697) (lf 8781442893991406600212) (lf 13490004103)) (node (lf 12953460909) (lf 9371720694350722990108) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898132676) (lf 7896107289032050409536) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773452463) (lf 1130512371275055172) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10182981059645083369476) (lf 1134992876326379548) (lf 7231916400593078714404) (lf 10182981059645083369476)) (node (lf 136901614297269) (lf 9372080982320913285148) (lf 136901614297269) (lf 136901614297269)) (node (lf 1098999269653250196) (lf 9298167936022699835476) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310421719) (lf 78074453098504) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 319523) (lf 1144013269854871604) (lf 882802289893998640) (lf 319523)) (node (lf 4362592303) (lf 6715425586424339398702) (lf 4362592303) (lf 4362592303)) (node (lf 15101305045) (lf 1130504670935449612) (lf 15101305045) (lf 15101305045)) (node (lf 3449251) (lf 6493929530858903093260) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3211591) (lf 936845489046421552) (lf 1597579)) (node (lf 130304007577765) (lf 1008922877850550356) (lf 9076897092324469669996) (lf 130304007577765)) (node (lf 48933703852041) (lf 8265096207105371308084) (lf 48933703852041) (lf 48933703852041)) (node (lf 1621353597059760200) (lf 90170356203556) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5167489035) (lf 3277175) (lf 7305649325995941199894) (lf 5167489035)) (node (lf 64325255864371) (lf 7822230220953321111580) (lf 64325255864371) (lf 64325255864371)) (node (lf 663629) (lf 8265105220901695832128) (lf 663629) (lf 663629)) (node (lf 16443662547) (lf 108862053875782) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838921751) (lf 954857684640227372) (lf 936838888352776228) (lf 5838921751)) (node (lf 2039993) (lf 7822230229749414133804) (lf 2039993) (lf 2039993)) (node (lf 135804653068487) (lf 96767426125872) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905708437688) (lf 7674638242969750470664) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 15369412773) (lf 1135007169977540662) (lf 8781587024572645507120) (lf 15369412773)) (node (lf 1581121) (lf 9297978763947629002798) (lf 1581121) (lf 1581121)) (node (lf 6510321753) (lf 85222084427796) (lf 6510321753) (lf 6510321753)) (node (lf 3195157) (lf 7231916387398939181068) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 1107993270003089476) (lf 10000343173)) (node (lf 91277957943850287122169894) (lf 1144031964036055126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772262603) (lf 7896071254737473241142) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429645) (lf 1130538757541249062) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 918820095354028164) (lf 3178881) (lf 7674638250666331865110) (lf 918820095354028164)) (node (lf 9002839869819446395028) (lf 7527136358968959959068) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933395) (lf 1117009269242888264) (lf 5704933395) (lf 5704933395)) (node (lf 139104933028069) (lf 10402725976) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1515669) (lf 900815593925050414) (lf 7674674288259443916838) (lf 1515669)) (node (lf 1564827) (lf 7822284272944942678060) (lf 1564827) (lf 1564827)) (node (lf 1549291054346960968) (lf 1130504670667014152) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 114852565098911132447113276) (lf 936823495189987336) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15503515783) (lf 1008911876090232867) (lf 9002893914660080746552) (lf 15503515783)) (node (lf 1728707) (lf 9371846805035894243374) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 138001998004294) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 891789699013197836) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3539291) (lf 134149948997720) (lf 4765048839)) (node (lf 8781505959783715618958) (lf 139654620758083) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939107644646129676) (lf 9371864823832450269238) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590605) (lf 1098975076504469552) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 149538950184968) (lf 878307490923020316) (lf 891795196571336726) (lf 149538950184968)) (node (lf 135802102669463) (lf 1117004868243521564) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135043605) (lf 9298113888429124780108) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975260727) (lf 1130538762775740532) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14832345229) (lf 864790095440904244) (lf 936839988938145830) (lf 14832345229)) (node (lf 8389107765) (lf 9371864818334892130348) (lf 8389107765) (lf 8389107765)) (node (lf 2056403) (lf 1130537656016338952) (lf 2056403) (lf 2056403)) (node (lf 8523849793) (lf 792711609138413580) (lf 8523849793) (lf 8523849793))) (node (node (lf 96768164659336) (lf 918844288233209928) (lf 8707755023276515573828) (lf 96768164659336)) (node (lf 7822338331541218279556) (lf 9298167915131978907694) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 1130500273425743892) (lf 7315693637) (lf 7315693637)) (node (lf 3506477) (lf 891794099609845780) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 792724803412164646) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 1008918473160097859) (lf 114356189331536) (lf 26941055082509)) (node (lf 57729796874311) (lf 9371810779537410097204) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798663) (lf 137998776336406) (lf 7986798663) (lf 7986798663))) (node (node (lf 1646729) (lf 3162479) (lf 7305793440084505690132) (lf 1646729)) (node (lf 3691405331) (lf 7379481341585722294300) (lf 3691405331) (lf 3691405331)) (node (lf 8707854107422429315212) (lf 9371846814931498893376) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040730801) (lf 138001863344196) (lf 16040730801) (lf 16040730801))) (node (node (lf 99516339626131) (lf 783720904101576748) (lf 792723701350400036) (lf 99516339626131)) (node (lf 1515703) (lf 7379481350381815316524) (lf 1515703) (lf 1515703)) (node (lf 65426915254343) (lf 9372081013107238862932) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310323383) (lf 8707529810309797806088) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1368227) (lf 900819985864613942) (lf 9002893910262034235440) (lf 1368227)) (node (lf 516151) (lf 7822230230848925761582) (lf 516151) (lf 516151)) (node (lf 14832804045) (lf 1130512367516958732) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 7305649320498383061004) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3457353) (lf 1098975075632054320) (lf 1089541)) (node (lf 130303739076749) (lf 1135023665269669972) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614661) (lf 8265105214304626065460) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 1130504672680280102) (lf 7449976939) (lf 7449976939))) (node (node (lf 5167620109) (lf 3219847) (lf 6494001593950499291158) (lf 5167620109)) (node (lf 64325255864341) (lf 9297969746852769595420) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395977) (lf 1117015865775882304) (lf 53331750395977) (lf 53331750395977)) (node (lf 16309182643) (lf 1071965573368102982) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159239) (lf 1008913530458210348) (lf 9002947946860493013028) (lf 12282159239)) (node (lf 516147) (lf 9297969755648862617644) (lf 516147) (lf 516147)) (node (lf 1108007568553951430) (lf 85221681725448) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056315) (lf 9002839845076273135624) (lf 2056315) (lf 2056315))) (node (node (lf 1368103) (lf 900827140743299136) (lf 1062946276331159600) (lf 1368103)) (node (lf 11806208975238779568176) (lf 7822284274044454305838) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101305041) (lf 90170356514852) (lf 15101305041) (lf 15101305041)) (node (lf 3326231) (lf 792710507210866700) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 1062958373240930374) (lf 11074117765)) (node (lf 97318524477583) (lf 136354475827296) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 9371810780636921724982) (lf 1679437) (lf 1679437)) (node (lf 13429720636300764741676) (lf 1130511270421233712) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 918828892453707908) (lf 3342721) (lf 8781442895090918227990) (lf 918828892453707908)) (node (lf 31339772796967) (lf 1116998271173656604) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309199059) (lf 1117010368754532424) (lf 16309199059) (lf 16309199059)) (node (lf 136905641205941) (lf 138004682096728) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1286299) (lf 954858784151855150) (lf 882796792335859750) (lf 1286299)) (node (lf 2056371) (lf 9298023798844391161900) (lf 2056371) (lf 2056371)) (node (lf 680011) (lf 1130512367248523272) (lf 680011) (lf 680011)) (node (lf 1139548161054572732) (lf 1062924286098604040) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 11879637157) (lf 136352328081472) (lf 9002902921859335503928) (lf 11879637157)) (node (lf 97926090784102505085681668) (lf 1117004869451481134) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 9530466392) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 936825695286984716) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 6493929535256949604372) (lf 13355786375)) (node (lf 3288719405) (lf 1144052856904466556) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082829) (lf 8265105215404137693238) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298226494919463764140) (lf 1130511270958104632) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1543675923) (lf 918820090991370268) (lf 936831191771381782) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1117009266290098204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726246480931749908) (lf 9298122895628379537484) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13798732086116386390070) (lf 6493884492663606050824) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 8117414155484147122316) (lf 918833285130903604) (lf 9076734924254977064998) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 9298113870836938735660) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956932425629850) (lf 137998239891468) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 211114689265728) (lf 936826797214531596) (lf 211114689265728) (lf 211114689265728))) (node (node (lf 1400875) (lf 1008916278633300040) (lf 107759119564868) (lf 1400875)) (node (lf 1630279) (lf 9372080992216517935150) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 891797948303196180) (lf 6778560549) (lf 6778560549)) (node (lf 3457327) (lf 747680011045355542) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 91268995285030) (lf 1335429)) (node (lf 90671650296583557193433100) (lf 1135019264605519939) (lf 9076861048134287851600) (lf 90671650296583557193433100)) (node (lf 57729259986953) (lf 9298059832039456702516) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1130534358420930582) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3424627) (lf 891794095985967124) (lf 11476770955)) (node (lf 16308936883) (lf 8264925057125391384604) (lf 16308936883) (lf 16308936883)) (node (lf 7449698375) (lf 1117004870659440704) (lf 7449698375) (lf 7449698375)) (node (lf 130857723101360) (lf 1130533261996294212) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 12147925125) (lf 864785697394393132) (lf 7674674287159932289060) (lf 12147925125)) (node (lf 12953526453) (lf 8264925065921484406828) (lf 12953526453) (lf 12953526453)) (node (lf 65426780905495) (lf 1135043459901522006) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372063017957968363702) (lf 8707538817509052563464) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10773132750418740527108) (lf 954863187500105782) (lf 891809490222497840) (lf 10773132750418740527108)) (node (lf 1040447) (lf 9297969756748374245422) (lf 1040447) (lf 1040447)) (node (lf 14832738461) (lf 137998105247756) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 8707601870102859120652) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 936849887092932664) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 1144030866671910996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114362699792580) (lf 9298167918430513791028) (lf 114362699792580) (lf 114362699792580)) (node (lf 15906726091) (lf 936839992360697894) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049483) (lf 3473789) (lf 747680007421476886) (lf 95118293049483)) (node (lf 134702322573477) (lf 7527091322972686172188) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 1144050657679884352) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329300533) (lf 114359611883600) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 963870385950048390) (lf 1135001672419401772) (lf 9076861023945032040484) (lf 963870385950048390)) (node (lf 11585104751533025017898) (lf 7527091331768779194412) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1108007568553853078) (lf 698140414741495816) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007723) (lf 882780300735184904) (lf 1007723) (lf 1007723))) (node (node (lf 10847144912193109418018) (lf 954868679756480547) (lf 1098975073887125552) (lf 10847144912193109418018)) (node (lf 869299194305118384) (lf 9298023799943902789678) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 876647) (lf 96766553710640) (lf 876647) (lf 876647)) (node (lf 3473693) (lf 828739304229896204) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3211609) (lf 114358739468368) (lf 13221798021)) (node (lf 96218744414351) (lf 1144037459110920227) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 1117002670965063734) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 1130517867491098672) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11678113930) (lf 783715955829489692) (lf 9002839852772854530070) (lf 11678113930)) (node (lf 30239992635415) (lf 7822320292945868685340) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929188018558074372242) (lf 9298167929425630068808) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664330421) (lf 138004682096744) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1279055281468375052) (lf 1008913530592428078) (lf 9076680881059448520742) (lf 1279055281468375052)) (node (lf 9224227824150015983770) (lf 1117002670293975084) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 137997836812296) (lf 1810635) (lf 1810635)) (node (lf 8523800687) (lf 1098953083654569992) (lf 8523800687) (lf 8523800687))) (node (node (lf 11879637129) (lf 1135012667535679552) (lf 101162049798200) (lf 11879637129)) (node (lf 117111747322053) (lf 1117009267498057774) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 129752775114860) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 1062926485121990668) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 6494001592850987663380) (lf 11208417415)) (node (lf 11879702701) (lf 7084324429206577840156) (lf 11879702701) (lf 11879702701)) (node (lf 121510062301381) (lf 1117015865104793654) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 138001058168888) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161191059) (lf 963859940924637212) (lf 1062931982679998486) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 1117010365801742364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330671253) (lf 9371954907919625748556) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775538391) (lf 630578721601978376) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 2342974) (lf 1008905279020367907) (lf 9076861025044543668262) (lf 2342974)) (node (lf 12685058221) (lf 9298122878036193493036) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 1130485979237498892) (lf 8389402717) (lf 8389402717)) (node (lf 3195139) (lf 1098956383800164364) (lf 3195139) (lf 3195139))) (node (node (lf 90068884478223274941366282) (lf 136352864206915) (lf 936857580050448454) (lf 90068884478223274941366282)) (node (lf 118210990497927) (lf 7822239241346715402292) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 137998642118676) (lf 16443547845) (lf 16443547845)) (node (lf 3260721) (lf 936831195395260438) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 1107976777328672806) (lf 1335431)) (node (lf 90673421238059478307602444) (lf 1144026468625399884) (lf 1108019656671527000) (lf 90673421238059478307602444)) (node (lf 57730333745221) (lf 8265060178308352278580) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 828752501791981604) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 3162487) (lf 1062930883168501780) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 6715425576528734748700) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 183625824469062) (lf 8265096213702441074752) (lf 183625824469062) (lf 183625824469062)) (node (lf 1990771) (lf 936857584546742342) (lf 1990771) (lf 1990771))) (node (node (lf 117108525670533) (lf 900827139401121836) (lf 7674737337554715590692) (lf 117108525670533)) (node (lf 16711622837) (lf 6715425585324827770924) (lf 16711622837) (lf 16711622837)) (node (lf 12618104419007622332438) (lf 1144050659827368032) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9372058511608756486326) (lf 7305658325498614562824) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12148121765) (lf 1008906378532118582) (lf 9076689893756261417008) (lf 12148121765)) (node (lf 12819292335) (lf 7527091332868290822190) (lf 12819292335) (lf 12819292335)) (node (lf 17114603743) (lf 1071941932861472780) (lf 17114603743) (lf 17114603743)) (node (lf 3408145) (lf 747674509863337996) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 936856484162699332) (lf 2483200005)) (node (lf 26941189349415) (lf 136353804738646) (lf 26941189349415) (lf 26941189349415)) (node (lf 114362699776136) (lf 9372080995515052818484) (lf 114362699776136) (lf 114362699776136)) (node (lf 9224444023324234301610) (lf 1062940781927301158) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479093893) (lf 3383707) (lf 9002758787979561713686) (lf 112710479093893)) (node (lf 134702322458773) (lf 1116992773615435804) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159329734856) (lf 1117004871196311624) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905641320661) (lf 1062963871671484496) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1237129) (lf 810743594935025710) (lf 792724799788285990) (lf 1237129)) (node (lf 1548443) (lf 9297978762848117375020) (lf 1548443) (lf 1548443)) (node (lf 53332287348809) (lf 1130494775062216712) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056427) (lf 891787498916200456) (lf 2056427) (lf 2056427))) (node (node (lf 11745419399) (lf 963875879145439267) (lf 7305793459875714990136) (lf 11745419399)) (node (lf 680003) (lf 7896107279136445759534) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 107762542559300) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 882782499758440460) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 1098992667818098768) (lf 2617319431)) (node (lf 7010555477762724118670) (lf 138555109433468) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947140) (lf 7896125297933001785398) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 138000521297968) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435924489) (lf 819744752848519196) (lf 882787996242837526) (lf 5435924489)) (node (lf 93696104730989123407855638) (lf 9371846795140289593372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 46734814781461) (lf 9372081006510169096264) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150688575524852891828) (lf 1130537662727225452) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10478164998020038557708) (lf 1135002771931029550) (lf 8707755006783841157158) (lf 10478164998020038557708)) (node (lf 4362575901) (lf 7896125292435443646508) (lf 4362575901) (lf 4362575901)) (node (lf 1827019) (lf 1130533257969762312) (lf 1827019) (lf 1827019)) (node (lf 1148555360443547838) (lf 666610819571810316) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12416491657) (lf 1144019866924638272) (lf 9076861034940148318264) (lf 12416491657)) (node (lf 125907571875973) (lf 1117010367009701934) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852597349) (lf 138005219229814) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 738671712278970388) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3211625) (lf 7674638249566820237332) (lf 1122313)) (node (lf 1450159) (lf 7895981168451274506268) (lf 1450159) (lf 1450159)) (node (lf 130306155323533) (lf 1144050657008795702) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 1130537659237564472) (lf 17114718439) (lf 17114718439))) (node (node (lf 29139004465157) (lf 1008892084880957468) (lf 9076897045045469675542) (lf 29139004465157)) (node (lf 171528109367350) (lf 9298167905236374257692) (lf 171528109367350) (lf 171528109367350)) (node (lf 990909030104334484) (lf 8265105231896812109908) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204444672183) (lf 747675612596191240) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 15101075613) (lf 136351522775092) (lf 828759094365454384) (lf 15101075613)) (node (lf 16980091053) (lf 9371954890327439704108) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 792718755963994124) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 666609716570521612) (lf 3293443) (lf 3293443))) (node (node (lf 11745452171) (lf 1135017070347386952) (lf 108858631192646) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 9371765743541136310324) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 1130538756333289492) (lf 1892455) (lf 1892455)) (node (lf 3178809) (lf 1071939184216621078) (lf 3178809) (lf 3178809)))))))
set_option maxRecDepth 524288 in
private def p41429 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x148c818856f11224202818cde71cb640c472f4891813a034a3c4c139059a0374040805f00b61e248079077227e034c2718023228204dc28491ae8f131e1c09c83c9059a037404080a100fe016c0e0843b07861004284852d112211740588789210340a47f1902b2063138c8d74789879201fc02d843b03820f0c20085230a5a14a40968509028207b40c7818302724b0412c80d304b6095c009809d210a15640b4859320620d5c92c829f0d521cac84091b70f12420c93a9180a10346ec8bf90812366139c93ac2af185146ee8d784e309c242228d7c5e1001a000493b83d2a10b15bc1a0816ea06315640b485930ec60d5c8dd9085210246bc27385f5206246ca8ddcb4716d61da45b8508589c6138484290890be240c615b81ac912322448dd825b206122468418891235946ee00680010bc20f4440d877910fe189c3008603237545161e183fa816b3fdc12790b4800f113c3c383c901ba037c04080a100ba016c00380ad228a16942c484bb091211240698ff702723fa405a9056a28b020413f81830b2e053c227805d00be018402d9275114a04e40b78339067a451440ec81d251945160068009000241f48a29194a51b0f0c1fe52758306113c02e805f2556165c0a78139028205bc1a083c900fe07ac0e0843b0b2e053c227805b07861004294852d0a4615bc22480d32585001e06f80a1000e16241e4805f00c201fc02d84bb09120f1422480d320924b3c80a48a5a18a0f0c959481d8c2e1e6e30f82608ef741f48ca80b589c649d2003c44f0f0e0374040800d000e00040c18155016a22943cd877b103a0f442f0928ca5330f0c958528d84fe1e2602e87890272432a3c4d08309c646b23c3c7870102037c06e838f251a02bc3c4828107364a64964818106422d843b283b706ea2d9294cc2810f124b5c1cd929925a94b5e02e805f00c2016c8c990c7227a0f0c30f84010272142483f889123414b560c0832125960dd425c8b5525a71d945ac52cb85021ef2960d2691b6920fe0d0802c8f13018402e828100fe016c96592c905020e6c1908b6702e207ac0e087c30f1220fc960849f0ce20edc19e8264a5970a041cd929900c20a041e4805f00fe016c96592d1a32644f41e192cf8c3e10fc1fe52cd8b0a15e45be52cb80be017414092a7067a0d0496592aba15e4aac7f852cb80b60b341cd84b916b61a0c132876101a61684962c023026d4a9e14083210f7b0e6c1db478fa54e1ef23c3c38f01ba037c0408787258a1e3a964c32125254b1e93f87c2a5270e6c9494787871e037c3c392c588a6018402e92bca57f0f2403f843aa57b05c495bc7c325531e2441f849a8f0f037c1c780dd01021e1a946c38f01ba037c04080ad01621e1c3c7c281073606040bd878f15b20c843b283b706ea2b728a2c4e3020a4a341e7478f80b6018402f805d05021e3c7f89025201e0f0c95f478f80b6018402f805d059a0a0406980230f1e42bc89d81370a5a450495b91448f1f0f24140807f04b610fc02e92a902f60b34030805b027204dc284878f20fa4654448c4e324f11e3e29684b924e22b9a3c3c07f00c2016c02e8281064207ac0e0817b03020e6c11e81710f7a1f043e1878f0f0e1e2443587fd107e22449608ff1204a0f0c95e52c3a06240aa960c39b059a034c011802704b64ae42d08401026e4312448c05d00be0184580849b093e152c22285ab076e0dbc558828d11220b8295fc61f257b1004815852d20634adc81852bb8b424ae639d8760a56f180c93752b5829e0df4118816f0346015c2cb859307d93fce1278ff2a567431485792b18c3e0ff2957c18f03994a861b8828325414ab61b783b6a557096c954d0cb2522433a41dc83b254f22fc4354119821a046401652a583f20992452c00d000e000405a88a5079d4a8e2c784fea5430c841db529f8786100294ec3c32537187c200529986424a4a94bc18f0c3e073294ac283076d4a4e1b883b6914b2074452879aa5231804937528f917e20ea946c81f2517224c3d4488b914a222a944c6a50db149ce93987a69197229446552878e721d4293ac00d0002151c93a83cea50b22bc40d528390d6213645f884ca5031e8c436527f8f1220fa3f1c8b50fc5228e25c843e9123003400086090cf2223c44887750ef6206445183d1079e16d429d86ec90a31e1c428527d904221a43e8527b84fa0dc492e5279801a00041e792778a8649d640d9273915e215a3fdc7fb11561ed2938c3230e551d7639d875ca4df003400085e107a249b6314926b903622bc43f526982a6034a933c1f904c149962de8716a4c7185438b5261869609a292fc19103260d5a92ec1f9046d496e19e82608fbf1e243d080e88f6720443d1c8b50f651e2e3c587a283ef1dd43ef81f6a4b3067c1bb82308ff322d43fc5257878a0f1c2b7525586d61614917525389861472928c2932499493e1b0835f15b949360fc837706ad492e2c2815aa4930e1c1c28b9ca48f17dc1f552458f92205645687d481af035c00d80d88f1b1e3440a47f38f1a1fca921c77510ea16ea920c24911861fbe44a87ee8fd722fc3f5523f81e600b291ec4cd0a0148ee0d281e8916722d44595239901e48de45f87bc8f8b21cc3e248bd917e22f291ac377046548ce43e88ad10e948c63c587b8a45f02b40ae922d81d248ae3d988b50f3d48a605680af16c5) (q (ReplayFast.packedGroup 6 0xb3406e80df0102017c030805b0f0211dc824919322b2093c0c781cd0c32073c0ea813923f647e488f91c92066425223bc78100be018480f901301ae037402f80610f02407c89d800708ee452a80ec3c1031a015c016447780be0184809825522c208f4166808100b6034c011813708ee14ac8b1869122be1b9c8ae4477859a016c02f80612026034c01181370282004c448825522c2094c11e83c11c6a38cc040915d08ee149426691630dce40748af4477878214bc2b785af08ee0a040c187610b260fb42de85c10bee1cb438b504f899a15ba80fc781059a0374040806100b6002c000818f203e07342ff80d7204a413481ac1cf200e178c314887f0ef21f2c0cd8215209d407e3c080dd00c2407c812806104a241447f3c061027205047f3907f2069413e348904ea0ff020403081cf209a401c819c2ab2065407e127825b047a407a823c4790c7d40ce00580010c02178c85b501f80c21e0406e80072306466c166808100b6034c4488013004604dc2848061232a05041e08e531ca201fc8cb8601203e406c295919f0dce46642f9847907da1364315917f0a85406e80d856ea03f0f0429284cd233e1b9c8cc901d8be611e41f6501b8a120f0423b862b03da220c2fd877d07da216426c85428f03001c16680df00be016c3c092972036035c80a501b859a4a5c06b90111b6636c4802c42f07864a341fd85bd0b8e14a429190050ade11ac226801307d140162d78477097d1e063c0823d000e037406f808100be04e40a09005229a44f480a9079228e459412a916b1c7238dc1e182cd00b6034c4488013004604dc28485290a5a148c8b7856f1fca403c8b486e722cd403e2f9848107d93f9626c84f51fca0abc8b65005847a020402f805b10ea4014808842f0102017c02d928d2032185c30d901d203e1b9c348901aa00b08f41e182cd00b60954069889124d2004c01181370a5214b42919005085e4a342de83e908f211dc2b78e431c7a391c3738e40a00b45548a891570dce1a448a94875878644e4715900f1c5a10bc0698891251a0fec00985bd0a52148c1f483eb0b1e15ba3c0c00701ba037c040807f0016000409c814110ea1e048138fe9206e09440e7905d20b2402430090be8f03093c8c2907f23421e048d14fe58012000493947a7915e1e9a3c0c24f04b6469c8be861f047a07b42fd80570f012276456888e8f03395472b83c300b6100444885090a5214b429191ab0ade1b9c8d2848107da136427a85432352216c15785df0d421aec3c0889c90eb016c30f800701ba020443a824f1fca41ec8214fe58c3e020406e800710ea073c1278251028204e47f24dd99bb637642b74fe58786016c0058001251a1004217852d1fca41148199005208e182485fc5e3055642de314819d214749d443f487580b6187c43a902320f710bc94650738bf6015c1f44875828204e402d818f0c3e08f41e1807f0012000412c825b01a64b04448928d0802004c0f6842f0a5214b42918e4f20f645e48c691890ec646442b786090b5e1b9c8c585f50c5621d4395887f0eae060c65b877902aa0bec3d3810290eb4a4c95681ac8dcf1824006800b0bba18bc314887d0eea21d444785bb0dce19e2410c86910411ea630b8400800f001c16680df00ba017c030805b0f5241cc8719297216941ce06e80df0102017c030805b0272428c8c9915923ee063c0e68619039e47ec83991f8a147037c040805f00b64a5c80a916520f2034401181370a121e1a3d4c007059a0374040805d00be018402d91af0f524314859818f039a18640e790eb21ce1f4c85347a9859a001c8d7805d00be016c94b90b901ba42bc85b87a9217e41b634790bc8f53016c166929700ba017c85b90b90bc20374857808100fe003400580090002053483684e307a6207c410877d0f021ea43e88105015a066c0ed90a2a35f04e48d780d723751e1e271800900021e1a939c10724e6150a93ac8af0f9541ce3bd87d309c641ca8ddc08100be018402d901320963f9c0c781cd09c61864828877b209946be02d92970786020402f805b001a000406b90171fc2406427185e10ef60f4c80e881b0c2e1de420088570a12150a0b4c16906ad42fe040805d00be1dec94887d309c2117485190bf2176063402985f5044e0afc0d647d38c0217840058001252218a4058888703361e163c287d2813f054c04f4ad7a03a1e26271877b801a00042f0860115ad001e00380dd01be020402e805f00c21dec05a81390f1246bc824824f22b146be02d800d00024a342ff861f20f245948b384e32303178456bc62924d60f4a3c4c3c900fe10fa3c3c54324f2215c45780af0f4e04123bdc3c900be018403f805b25a1058e21f928c800f09fc00382cd01ba020402e805f00c2016c9608163097e22942d2817d0b5e16b409c8787204a394c83e91950ef6034c448856f09c602bc0118ad7099a04da3c3c05b078640c41fd416380b603749608787059a020402e805f00c21e2486290af1fe20f0c0c7861f04b2034c12d82572192432c2008023219e1784284860102c61694316854522ff220c842c89310b1058e2f08e05001a00040c1862710fe1de440d83d309c6138483790d102c6044c1ab90818d520a7a3c4c2cd02721e242d785ad257e0374040805f00b60f0c81881370802008c30f80d3201d40c602d92c10a12) (ReplayFast.packedGroup 6 0x41de00f85d8a0df0eec03383f291371f3c449889aa0db0a4c1ab5051831e18642ec5047902a1e4281ac33f0add40ce4578792a063189c0dc901b902a21f280cc825115a1e42423c8ab108d404e02583ea8d57176439e86ab0add40461dc83d0a00b22b44124fff830a066a7fec3b90bc2106c1e84ffb8556178c01f819c9fe7178420f86289fe3061c03182d103723fbe17e87d5115a1ffa7f3c1f9013603427f2c6d70e9d033e221857508c1032e0658013019d3f8e25980e895af163c1eb8488914b1cec2d087110ebd223e1c98176900712e434e47d38da61b0c2ec47518e760e742cf875f0c2a0dd42c587510c6a1de2234c59f0f95118e231854b08d11f2e39d839d0ec1147628e878790a21f023c0c5950ea11de639c874f0ea21a942f885d88eef0a0434a477580aa0f9a33cc023003a034a200c79304b3003c3bc877684af18ec22640d980f203620b4c73b0dea1d7c2ae86b081b30f0c296861b080100361d184768017178c0cd4007800e0174006806101ba431400590eb01be1a3c871400b800e0174006806121ce180400540b586261caa040c3a10eb9002e003805d001a018402f90b301ba431487380df21c602040058001039e3fca006c00701ba037c02e805f00b600348638ff7016a0362006c00701ba017402f800d215e41b402f800d000e017402d8fef01b2017c006800700ba016c85c860101ba42bc040823d02d242c42178691251a42ec30d862f0bba4304316887d0eea223c126c7570cf105a602e805f01ba42bc040929108ba1a4485d400d801a001c02e8169049a1a3c7ff424d82d2001c006805b00ba036412782511ffd05a6006800701ba0174867800700ba03747f8805b04b60362006c00d039e001c040805d001600040b48ffb1fda18042f1862910fe1de43e5819b042a1a447fe416980b60364006824f037a003400380dd010201743c081cf1ff61f4c7f6400d8c3e0f0c00380dd00ba017c030805b1fe22294200842f2196142486490c301b2001c02e80dd1fe2020412b82590c023814701818f24de00343e9878708ba1384852906f219a434402982bf0be206b40de822d06ae03d4840400781ba037c02f806100b605a40039049232609348ac44f58702060a278c4f109ea15ba3bec5a50305001e3be805b00c2017c0b4800701b2404a3bec16900be018400380dd04fe44ea003c16901ba018402d818f000e40943be905104a218640e6904d05da4154301806101ba409482680810016000481a477d82d2037403080071fce4092295c61d0e55001e003852a8ef71804315452b80b6035c0698023037a04da003c05b000e093612780d8800f14240b4800701ba020405080610272050483e91950f0e460c06b825704b6016c0698891002601848cd917b20fa01fc8cb9033221217ec8cd91970c020f048ca917b1ca63944284818f0382093480d85ad0a56467c3bd82ff05fa0e9c1508183256a06b23bdc7ff10061dd43be889f1106094e37885b50c5109361e084d3099a176482383ec801b0034000918082d305a406f808100be1dec56b9015028204e483c824d04a53f8614d83568d3f163c2464253a28e0f0c02d80d70802034c12982550b7a173430d8013004645ac8b3813720660bc4881829304ee06b2126d1650282451c09c90790a121e1c8a685230a52142471c8e370786016c06b80d31122093412a8013004a15bc8b58fe5201e45a431f9167078640cc81891030d3e17ec2ec83f507d52b5e0b4805f1fc6405c09c8fe120ee017c6d88db30786020402d900508024064808861715ad41de0b4805f1fc6405c09c8fe11b6236cc040805b0a121e1c80290109fc71dec13f80d690eb0a4c178477b827205a41e180dd01be020402f805b227a41dc89f887509c645043bd8787228614243d4416982d2187c7f14801a4ea2002818c601001a002c31785dd0b7648cc3154169a06205a406f808100b64a5c1278251039e075481b905d20b2402409c90331fd140c630f8fe302d2037406f90270c3e001c02d929704b609640a083c3080214a42969030a0f71df442c8542a063469c23b86e723553f8e1e1805b026610020b4c61f0786016c0b484008ec748a457380b1150505a60b4805b04fe04cc94b44778e761d8a0b4c0dd00b605a46dc8db508ee4014811447781ba05a430f80810786016c20090290a1204e43c38fe282d3187c0c783c3000e0374040805b01ae2244960928d0802096c12b8259085e1424294852d0a4611dc8c8918d1c9e15bc09985af2312182472780d3004605048bc862b10fa220c3ba877d113e200c37882ff05fa1a7c1d382a103060a7c0b4501f85fe1e2644186f39126200a23bc05b0c3e0f0c20080d704b2096c099852d0a52142400380dd010204e40a090310ab21d8c379847723621e1c84346f3a1061e1c8d644778bc2180423b91b50c5221f43ba889f0eae1bca23bc4770dcf1cac3ab8c7e88ef1e248454007859a037406f808100ba017c030805b0016000400384770dce438c7fa90c52166093c0c781cd0bfe073c8738ff3a14e178c314887f0ef21f2c0cd82150d2243a2373c2cd00ba017c02d86e7218e42d405a92968dcf0b3402e805f00b61e0485890af1fde10bc94686170c3642f486086912176036402f805d2172020411e86e68f03017402d861f252e41ec7f990c288ef))) (q (ReplayFast.packedGroup 6 0x181c02f91b4977f01845df92f88f5f42a427b915322063c6c893805d0f5e4afa8acc7b3075d1ebe89486070f2e1e544068869110e1f6c31491690bbe44c43d7912ea2a713dc8a3d16b03aa442a3d7d1290f5e440c30387970f2a2034434882d0fb6454c16691410c36447c896c3bb26311ebe30e82e5228113de3d7813909ed42c601b91591fe513de78d84f72206017c894860726291ebe78d9117225242a402e84f72206181c8a390bc84a7144c12944f7a53a1eba07bc0f70add13ce27b84f2a02744a4314919f0bbe44ac897917d0c6a1dec89647af9e36445c88f80610f5e42a48098bbfa252181498647af9e36447c030843d224e45ac88592ed0a22440c8588bbf049e4022129c2d50f5e180c12943d387720f4a8d0c187037542f60c3860725cd42c611e91290c0a0eec78d806107e620944568791104e22bc40d8083005e08a68b1822925d122a603b818f05da42c2114d16b22163c6c894801b234208a485e4253910e22a412947af901a1e5c3d78002a2d73c6c893929b0a1209ac0f3916b223e01ec97153078b6618b28b5d12908560eec302806122d60fca94dd307078609ac94d81e6a027404c041529b80f64a6a3d4c07900660f0c89480830f2e2034443877b0f5244b2983cf1b224e09ac88f931703ce0184894860508564c6c83a8033010645ac3cb860f101a44c44439306a63701848948605077610ac09e916b21524c6628883f2a62f09ac0f65315a61e41d28c5c18723154c4e03a929ea62317843008626a61f00cc041930d8f2e2034443862aa61713ac8e4d1c910894c262ef90d0a60f187417291410c4e177c897529d80f64a72982c0950cf200b285fd0bf0f2d45ae89484170c0a20ac4128869115a22143c8808322d6467c89552c38a4e4b0a981c7dd0b76203443d43fd87860ff2980c3c300f214b41ff513f80c644fa97fc58f0a014bf6450818287fb100c1fe52f380be18449794889915e222297dc2d31fde41e2970c2130bce1174970517ba27e45ea402c8bf100a0cda97cc03301054bb628883bb25d94bde1bd82c0a5db184c97692f585a248ca979d0790d424ac637892b10fb9141e38282f48a07140c2aa8506a5cb019c97252f18e0a14d2977c3c107d54bb68d283f2a5d715942af852ea5d342ec80452c5a58a0342973c2d103754b261e0805125914b9630791a520f3061c83c52e381ba3e4483f900890af206c27188af10ae151a970c62f0c9d4b7e0b080c6a5bb142438c412981de04a296dc5cb0b9a00b296cc3bb05b2458491991a5a34a20aa96bc06101054b5602f8082a5a3206c45792cf8f26020a964c48507d145ae06e8f91006e00cc88d9075090a45aa241c48308e615ba961c5210add4afe0a38083006641d28b5c04d22d6402295ac8af10364612959c6f50bb10bae030860e85d30ba41758356a56320344544877915e21dc2dd489f915a227a956c13d20e94aae0c3805f20f3184483c5293877200dc1e952918f461efa93cc20106ad40ce819881aa4e705ac091526f806e4612923c1870c220b640dd5233830e184c0dd51fb8aa221848e4c8b510da16aa8ddc23d01b5183e1dd860f0a1e0fca8d5c055029942f602d91ab1e3601bc035806d223e42a485e91bb0826449a8ddd127077614448c883f2a35746ac8d8c42b224d459e8b387dca35744ac02d91ab00f601e488190a90c0e46c483a91b58066469e8d38082a36346c40a39116a363181c16891532036467a8d5c05b223e46ac0418605234d46be41288ad0f22020a8d5d11f006641d489386050776016c868887d115a20941f98511027242a28d3c797101a221c31351a590d21f6a8c8c82b2322188a8d1c55f090d08a611480c9089e121488d803707a14686008801b0bba44ac2f0822922361214064519f8bba18a28cdc6150e3e46662e78688a32321a4442518da00a21f2809c0332025462e12081b8a30b0ee42f584e107a5404e09c90748a6f0f0c21890128a6b14d42ae8536a30301ec94c517f899a14ca8bec6a50bee17628bdc14520e945e627183d2a2df0f04923400380ba04a40018082a2db01348b5c161210d45a616c9152a2cf20344438624a2c700d40188f90a2c3183c28b83f2a2bf43440309159910a020c8abc8690f290bde30d806f07fd0bd617a834305ed455602290b89ff706147fd5153830e450a8a6c18705a606ec8a3d01b0c55411e0c381b9208e020a8a1c60700c606ea8a0c6a50e421c6a1fcc3c307f144fe0c380ef05a206ec094913d8fb21eb644987ac859701d41fe42c785960cec16348a1822a164c28046ed8b761bb443b88af114144ee1b0835b06ba2cba89cc5590aa60e843af46e38dfe020236ec6e30b821b723b0c34106721d82875c21d21d322dc3f2c8950fc91fa640b87e8a1a3181431450cf83e20922866c5fb035913ce279856ea197025406250c98d4a1b6a863c6a50bee1b6a862c3c10bf606b40878121005a02e41f650c3873e0bba860c5d7005942fe4068886a17b181430391588337061401d8215033542ee04a80d0a173025406450b781e60254016471d8d4a1b7a38cc7190b921c7285ac18f216318740e650af8782161c2c483ec8ffb22ac3fe5095846608ec0fd80c6a1171c5c38a82ed0a61421e04a80c6a107054c0a780c6a103133c358507f812a034a83ec19103f600b283cc2d30375) (q (ReplayFast.packedGroup 6 0x19c40a91bb03714ab612d90ad8c324aba855d0ab0a2242b288fd11f218944b643f9285094e3ff27f6c08f1fd94496032912c8c7318e4892529b87320eda94cc7e50f314a5e3d2886ca4a30a4c160523385364202917c2010bb146d693585b2a363144c37851a590fe188a8bec4fb07d945ee31e9125812e0812853d125214d0f3e27183cea2f3421441451638c1e143c8b1516b8b161d2a8b1c82922c342142a2515f8c2e4a7a8a9c0632179453640387b090af215c40b51478b0e13fa89ac4030b65449e2f081baa22b177c31450c5807a4312806c3b706760bba805c5eb07a5401e886851322293fb68979127027e3fb4806900b200e1814288806507e646342d950ad8a2e44d2855d0ab0a1e42b28a1c511227d44f62ae85b0a26713fc2b28488a24b144428991248c5b184c89f462b8f8e15422d9c62d0b6618aa898c4fb22dd44be0379144a257167c2d851278476449c0378fe4a253112404f4e259c4638942b75127847645147f2511fa4d6442a88dd10b0bc2010443f928507a5445e30381b8a21717843135103a34a42c2862c4591ff9422e39686a50e55411e2f983e89fcb3f94890840f2265404e2ae85009fcb1094206912287ff187c1ff48cd8c3a422a45fc607229922d602f9046915b105c8af48ab831a4312453c369245d206e303881a87a30ee41e848998c0e18aa3d4c6070f51225e02f92fa912b019c976482587822092449c413261121ee16992f290f30f048be487380ce4b62434c3bb22c1219e03392f48017061400548378e723f923a8c75108d1033e25280ce8e8f1cc43a34199830a06620cbc185032d06760c2819c879b0ee41e643cf87720f3a1eac3b907a906d60c381b487e70eec1f941b9830e06e20dbc187036d1d663998758902f107c80940f1902e03c23e3c8170f8d1eee40b87ba901b21cc41b4783901a1e0a3cbc80d0f2d1dfe434877e90b721a442d482b90d220aa41ac895106920be44a882e8f4322543d04861915621823d2c8b50f491dce45a8772906722d44194807917e201a049c8bf0125219644988cc90c7224c453400f915a003a351c8990d45218644b86a28b7721ec2dd485f90f216ea2a8c8670aa1202e4318550901321942a8480790be15423d2c8610aa10cde40583368f33202419b4773900e0cda078c7a501e1024e3cc8092801f1dcc007477f8efe003a3c1c783001d433630b83f8a163019c91942f787860bda175c41505d50b2e1e182caa153063486650818e7a42020cdc5e903351d862cf876084af0f1412b47818e721e023bac3c10ee9403e1e0900e81f3054407c46b18e7a1ac2102c19104091d6e39d875a8ebf1cec3af444d878a11320b7c14f02dd06b60c681ac87cf0f041f343ed87820fb231fc73f0c7d1d3e39c874e8e9b1ce43a6474b8e721d2a1ffc3c307fd0a7e0c9829e89af0f1c26b47538e721d4a1f4c3c107d10f961e083e4a0eb186c98048a587422292839c07b252d406e1e09072904b11ec1f447dd837a035a27bc4cd0a5d08ee27b813f04751eae30e83ea8a6f107c3d543eb8d4a1c7a0ddc607030e1e540dd423b89ee1f7403690a90476019488f861f20364a3211dc82509ee1f7403683eb0a6e187c1fe4235846a0cf411d4bbf88624a323eec8250fb9221e0318187025244f48a1424f883e093a42ec06f07f70f0c28483fa8fbb13dc854910300c60fac8948607222e14dc201912722f60f0c83a84f68a6f449c85483eb078613dc8949117177e440c0c3860705a2450c3ee880d10ba221c7f986292236176c218853709b2150c83ac5090a260bdc8984bbfa03613dc5df83eaa06301bc946501b811e13da3c4c3ad05fe1e2431650138082093a804c02301893e460378f1b8c2e4a325dfc06f253122be2f992c890b30e7c92847b98f720cdc439880a908b20343ee43eb89ee05141f543d1807a02c41e84825829613da40dc187048240c2006c5a100190fae88f9129224e104c83a8605077613dc40d90a90a220fcc41288ad10aa150c26c84e509c644bc88d85f70782012c04783ea903704fc27b47d58c6a17623d5c0411fe649ac12747a9a0f21e5680d862889ef3c6c89491b10009094e03d928c845321b40e6c8b51089001678d81cd2206017c0e691032252181c315825320ea44a478d9127039a440c30390b1223601540c3887f10fa221445788ad10d2206c3ea87950372020c11e80050451094e78d81cd220644a4303930e839b451c0e6424f877217848bc41d5806e020a0e6d16b22163c6c0e6805b00be440c804824f000e42ec7c841cd8f5204e427b81cd00f607a20e6d129224e445c27b8f1b2152094c89887af0c361ea41e181cd260e44a485890132235073627b91291e36449c85482532262186c0ea850922d6442c43e8883110a22b444988690f561f5442c8795217a15140418003220616948b182cd039a058413e81828f5f063c0f447a989ee3c6c89481d520ea4be43cb880d110e053429691310c0618aa27bd1271e3644a40ea8509223e10f41dd860500c20fcc858882b104a446c43488ad110a1e44314919f0106176c89592c922c5075627b87af027a13dc8b5910b1e360754881805f0f5e3c6c8938bbf226241d48a987a9223d454e030860f20324be25dfc7af09ee4ab427b87af05ce45ac8858f1b22522efc88f861b2282075489791030bbe) (ReplayFast.packedGroup 6 0x18c78a47dd80ba017c03090b28f33017c20a8613010640641f9403b8bde00ea2a3c4e30a8e4214020881f0f9d0ff6271804124ee0f4a0b6c04d0246053c0b6856e84bb01c491f42538c2606e2110c23d059a14249624107a0d6485c0838f5d0442017c03091772416096c3ee9072844309749059223242e185c835807507fa041c7ae8221214200cc9998ee281eb03d414f422184ba482c90b861720d601d41fe81071eba08848fa80370106455c4429223242e185c835807507fa16ca110d21720d601d430b8799226e014c91183fd020e3d747728ee104423f6c018935322ae221487e860704a645da87ec1071eba3b84772921720d61e6489b805300ea08847ed80312446185c1fe930d26a509763cc91372446041c7ae83ef237200bc01b8033006247d48508fdb0bf6097491392ef266e11ec21e425da44618140838f5d082e46e40188fdb04ba08f48358095110a0354038934721f9097683581071eba46e40188fdb012a00dc8fa83c1006642840179223082e18143cc9137031a485c12e83f3105220b43d688450f2e445c8bb8073255a00b416680f3000643f212ec1071eba46e40188fdb0066428401b91f5005e1e6489b906b242e3b94770822100e24b6487e4221812a17ec1e0818d005a03d408581ad045608841ab825d01a946e60838f5d2446105c3028ee30f22401490e91b8a55b01cc95651b9a44618140838f5d082e3b8c3c8900507e6142440a906b21fa46e48bb90b1222e0b34995c23d258b01c496251b9a0d6485c12d80d720d53b8e08380831eb91e66911906b242e19c40838f5d1dc6065401a91b92416018420b932b00e645dc0f3826b0106178c01a87930f2249d440a800b033a445c1b181f10f314cae91191b924164d5c7ed81071eba105c01a93530bc64caa9abc107032a41ac9ab9216a37306548359217020e01d48dc8fdb26af025496481e726ab096c06a51b9820e3d7406e91b8a6a31f448ab9352a3734d448dc5353800e020a9a8d06b242e095612a80d68f33181c02f911723420a341c682490fde1e629a7c59f0ebd4d3603a8f1aa06700cc97c9033049d4d2e99992f8a017139c8055349806e22b29a3c82b24394d163038ff2a68700cc21087cea66317ec998534186ae1aa414f5273809a49ca129c5b3242e186408382531eb94cfe4278518a67b01441f3533b8a524a7a99cc5e300754cde2fd805707d94cd604c8256a43b449490e42538806105c129920aa667455c44285b2a657455c44281071eba105c86852258b9e16fc36f5217a44a485c7ed81071eba001c99581071eba485c7ed8031010548968ab8885265648943bd9222a663015c977532fa4d64042995d223020e4cac7ae5217a446041c7ae9217265710ac90e5217a0d6485c905807520fd4c8645580c4a5bf10bc4125217820e3d7403092252446180490b802f00a247d48d3c5e1234d485e90b906aa4db1784995522789f648744499226a42f02540838f5d24da00d401b8033226e47d4850816125be432c23d8225242e038c8dc526d812a041c7ae8061244a488c300926d23ea4cbc90b847b25be428497c8791264245dc03980d2a65f1254912526da44a488c30085e124da488c2f081071eba018405092250c023b8c0418791200a0fcc24b849526554cb603880d2a2630154898482580a22092995c3d3202215ec261932988ca4c9e41a8808a31718348c5532582c2432a991c509253d4c8640a931f83724c7611e80d6a637046c1625319888e18fa98bc29305e5200640082fca62b01c495f530f89c64bca983c07121754c0603880d0807700ec1078ffea5f70104155819ca5eb018c16891a0a5db211c40552e985260e7c17952e38aa614ca8efc5bd25193fc609680f890bb010c2f787cf0556208c3c2819c8f9f138c1e94107827e041a272c2ab1ff620041804107a0d6041c0cb8fda87a3144420683f2832f01a483f4107a1fa487404792e323ea012c0a5814523be4284077803907a2217489b82ab032e1f3c945810709b2139497785f7244d21760a290a10296477c0e991772446181c976913f10ba482a1e8c04b07a246e4103820f04de44dc0e990a922ee488c15086071fe14b8e1e891b9007a4ba497a820f226e077c0e992e323bd4bd60a5814523be428427192f3226e074c971d17725c6488a979c5ef1ffe49f41e952e9883e488a973c345046d4b66288921ca17b4494288907ba0f620a21e8d06b244642f48fa92e7217a47d40ee913724464b647ed81d707a142f6047804b03ba44dc91192d91fb600ec2f181e123be075c8bb92e9214244c409d922721fa0ab4031819d248a42f2974c1e123be488c0ee91370bc64ba47fd927510fe1892976c613029604fc0a291df21fa450c85052e98c0e075c8bb51a5a4ea4692971c063224f0b4489343d18076178c8bb8607221621fc942927507a23ffa96cc045012a4b6490b81d703c207748bb91370c0e4ba48fa841b25c54ba6974842524394ba62f1860723be01a4313887f10fa220c93a92bf0de63fec90590a1086244c4913813b055a0bf416890fca5b3025403492d9244a18040ee913725d247d423d915504ee42ea974d2e325cf107c90e52e38086178c313887f250a49d48088fff089e081c8aa52d984aa0352964c2552175124602f92f88917122c2ab8490879f01041e752bf8c26)))) (q (q (ReplayFast.packedGroup 6 0x116e06e888b08a6116c2db89251a5635e42f4802f1ffe49d443f8d990c02189c2158d9282530174094488b8116114a2dbcd9f01ba022c6b0445b88a6012422d8d9f01ba358222dc55b0ada054c0a8901d091e114c19f8351046e014c024815302a2407401781a527b6116c06e8d4888b7084c0a7845d0bce4b8453d8b25111a208480883d5020234cc2118df888a70cfc1a882370ada05442ad815308a6116c0c68195203a16dc016848f11163644109934927be36626c8c55b0ada123c1a8814f068e367476e93e904c238fc120894d0166236a445c33f06a208dc22d815302a20634016855b0ada4074247814f1a5223548dd833f06a208dc2ad856d02a6054422d901d091e063401685b7032a114c1a3934904c2222a22dc453067e0d4411b8151068e054c22d8d91124a34a47148261031e00b49ed814f27c146ee0578d9c9c5324940a9888b01a2375a445c91102a6036c0a8815311e2063c01683c11115249649293dd1b39364622d8453067e0d4411b856d02a20d1c2ad8153091e0f04016818f04c21f3447889111ada249610782131c5123c62b685630ab615a46d882411bb11f360a980da88b7114c19f8351046e15b40a883470ab6054c7308d7f08b6123c1e0802d031e09843e64453867e0d4411b856d02a2156c0a984531cc235fc2db8e1d08b6123c1e0802d031e173471593eb033639443e4861300ce20540dc823d0f9b036c6da445b9c3a08540a881531a52116c22e8e551c9a0f04016818f0b8a4fb41f445b79afe398419f8351046e15b40a8814f0ab6054c0c6901d005a123c726845d124a02b4478445388a616dc10993da8b6f0cfc1a8823708a616dc2ad856d091e49a43e64d2982a2054c490892500591f360a88153111600b43e68920911724943e6cdbf08ba35b22dbc33f06a208dc9f1856d02a2053c2ad81530782407401688d10b6e4fb42468921094e02bc6c845b788a61f342db93da8f9b49a40a98151203a36ba2dbc15302a20f0401685c507d2113c2f4819b0f9a49d4445887f24d2193c6e985b70c49114e19f8351046e4f8c0a881531b3a38fc229802d031a173471491bb1d2a4fac7558d290fae49d499c8ed2a7db10d40f353eba51a4f9621881e6a3770cfc1a88237031a38a46ce820f029e23442b6855b0792123c862c0af124134a60a9861300ce46ea229c33f06a208dc9f18d9d0ce23b4c71f83c31d56019c30983c11d2a00f469484090bc24f94410882b07a6404486283f30af6114c26187a5107a12729f2c0670c26054c3ed91bb837246ec6eb53e38ada05442ad8153031e00b41e0848f27ca36749f18e2927d3074c06e8d5ca7c7053c10793e2a7cb156c2b683c1091e0f0c9a482110bd224949f28d891b1a010c6cc860508124f9e8d2800aa7cb053c10893e0a6930f0c1e0814f2692084c9f1c92527c302bc46a53499b1236346bc85e703a634ac9a48d98a7bf367c6ce85dd067e0d4411b8d7f02a20d1c0a98d7b04c2090448882111af2063480e802d1b120f0c6c680670812206a488c15102a62444487802ca7bb08446bc53dba4d235b241bc59106f620da83dc50f20f6183a9ecc1bf03824a7a9ebc0b302b94f560de830f03d54f4e08d831b02994f46193814d00a607b29e7c6530cba17629e6c3c7078614c27edc4a50aea02cc0ae8fdb27794f2e2f985f109f94f261c0859927564a1c35e93baa78f1cfc9e2c63b0add0f6e25c83db087d4f0e39985790f494f0626684fea77f0afc9d353bd8aea11929ddc65b0ca217629dcc6c50daa17629dbc5c90b7a1b7a9dac661091d4ece2bc93aea76317dc89892ef065b02fc0b7421f8aca157c299421b843e0cb410d53af86d202b40ae53ad8b261b249d5c3810e9d3c562c08f1526ed4dce2cc9372a7430d7413693a0a753173c37053a78bf206b29d2c3a304cf1bf42d0875e84c7099c1a28262a747044c08a8c850d7230029d0c1f104394e7e3308486a73b130c403539b837a0bd29c3c683272d1c463889386a733045427f539787464ae29cac67704914e4e41a87c2a723162c94352418cee49043ac538f8d720aca9c6c4d501f14e2e1ba9286a7131554299538782660bca9c2c5a10f954e0e05082168fe709243f9849ca6fb4df412453818dfe1d7a9bfc7330e62337a9bec7c50fe14dee0de8260a6f317e42fa8752a6ef192c2c08746a6eb01fc0f4537387024a1a9b8c6830dc511962218464a6df1b2c3a7536d8392430a42fc77f10bd4dae32f86550bb14d6e1bf935aa6d3067c16053678abe12329b2c5f325dd4d8e2b2848ca6c3110c22f535f823614029aec7fd0f814d6e2c5921ca6b317dc1f453578d060e8c130807304c94d1e26880f8a61b1eec42552d982260b1295ec19f058548fe2668530a44f01cc0165223810a07b290ec663250d485e963849c9187186c1fc45158e6619dc24e883d108249fc3d287c7118605e428a8758a417049c1f892bca3eb4a440ad51b9899a13f28bbc345046544de80d8fc0a1fb211c27450b387360992850c4c30a3141ae7ed8460a08f0d8c2bd80b3203304040af4fe39fb6057a3f9c7f310813f6e41a87b69ebb186c8184f1f889a15ba78ac8b7106a1192789c055208d1a9e36e85f9035a1b6c02986a709fd3b9603c91449dc702c413781771fc63b863d087c28fbb1f74770806700ca3c4a770c7dd1e3e) (q (ReplayFast.packedGroup 6 0xec11881a10426068c0c68def041e19642ec83c303be074c0cf814f0ac60d1c1a68569027e051495187cd05de14c44f488eb12d6264438e8101024e378201dc05901b64ce4492815102a600ec0c6804903a6077c01683c3029e158c1a3834d0ad204fc3e682ef0a62247c47589910e3a02b40938d7480772174107844f00b2036c99c892505ca23c48dd8e6b008617bc9aa803a91e3016406d9339124a49a46df8dcd083e374a42ec05901b64ce44928d891af2364c4788d931b12052c0a28d8510ba35c2478c41f1b312356299912e841f036c045820e8f9b23543e68409083e3a8a46ace831d22104c74547cda77e3a9a305c5c50059083e305815302a2251c01683c300b2036c99c892505ca0cfc1a389490d161f340ec81d3076e23549a88e25041e389c70f840911b70eb44d748d5829e23540578d288f9b0d440a7834704c21f3447888db122202cc4a6494982a605444a3802d00b2036c99c892505ca0d4419f83470462074c4a589490d1609843e68dbe92971a2c1a8834704c21f346e9494987860d441a3868b04c21f3447889490812370a305c15302a2251c01683c300b2036c99c8d8d124a36243458d9f0c16366420485e10c4e21f48028d93224a04fc6ba494780b2036c99c892505ca0d4419f814f068e06340c782310d1609843e688f11222251c46b894b26a202cc6cc841f1b2524962f9804b086a24929dfc4071d8d4d5693e9010a6a34d446c45353862604cc38282f29c4b15b42b1855b0ad236341078e24a67349a46b6933926914d461078e20a69349a46e4533981c20b92970d2691bb14b6e35e86b09d6f1af43a740db81b60b946cc80dd1ab11f5602993be81b7016406d868b0faa3adc6a884251aa93ade21584291d6d036e3ea840325b610ac20b8ea301b6373296dc7d5080634bc06d8d4d082635523cdc42b08463a2a06dc351068e054c06d879b059546ee9348dae9cd749a46df4e498b9e19ba3eac2e51c921f5406e8d929c931f546aa4d3b80ce206a3eac2e502a2054c3ea8e6b1a56352480e8d3b267249d47244e6ba7b64ccc733c03126a51f563ea82e49beb01841f947d58bc205440a78df50c5214dc43f8885250a49d48ab87d51a5634cc01e803b07a6461469d84d91aca014c15f81229beb37d4724c87f0b6537d6303860502a2054c9429275102e16cc44291570faa34ac6a68d3d1a6600ec0c78d3b00a60f0c01647d5806e4d4c9ed43fd8c6a4142172c0591afe397472c82e51c920ff46a0803108564d4c3c99157250a49d444287d507820f0c7268e510c0a3fca3eacdf51c9a17848c293451fe643047338e2b0bfe180473585f10d4a063c3ea8e629beb05440a9901d1bea387401685e3031e18a43038e2a87fb0b941fe91a5831a063c0f243fd9cba39641728e4900b246948dd815102a600b41e083c31c9a39442f08145027e3794701851107f946ee0258049008e393470e885d1bc9469620f91bb25b527ae1e083c308750b964f58e5d00b2396417292db0282380c0a88153029638cc01683c10786394421d851113d938ce0c6818f03cd27ae172814102a2158c0a993cd005a06340c7814b03cd1c760a8815313d627b401642e59cb239746bf80590ac615a40178e29234a38ac1728e6b0e3a14cc719840308260ffc7284e339c5238cc860471d9cd6050c6a0842b26a642fc86042e59c5200bc0ec861d1a8210ac38e8e4d05ca050470152db8806107c2128e4d1caa17cc49251a5a34a10ac20f8d412377012c72651a58c0e38a46bf86231c6700bc43f8885250a455c71993531a811c760e893531c3a1e4c9429275230a0f4c0ce8e6709b20a842f887210e390b9602e842b1c5200bc00b8563068e015c02a8e1d1bca4be43c9915724ea22140ce82b11cce430473587210d4a0b9443c87170c6a4ae2860c6030c5138ce02580471c9a205c6f24e298bc2178c72680571c3937d602b80551c3a3fec6f24def82a2054c2ea90c0924b11e41f444538d921d3a109c15102a64b6a0cdc5c70cdd016622982131cc235fc02c8e4d0096350472c819b085639720cdc04b1a82015c70e802f26a2066a02cc2131afe3984229802f0bce016410a8e1d0092014c6a08de51cb210849a188230f2e4d4a02cc55b0ada0f2424782131afe398422e8453067e0d4411b805900a637941e4855b0ad238cc72c40598ab615b41e4848f042635fc730845d08a60cfc1a88237124a01640a381ec924b38740238de5124a0aac0a58e48924b0cfc1a693548b6f29e40578b5288b7101c76542138426093e9348dd68427114c19f8351046e15b42ad856908b638a412791bb00960124023848f09fe37bc10985b71d16249421991a48427084c22e8b5d27ba49a46d34def8ad2156c025804709fe15b42478049049e084c9a4845d16ba4f746fa92e11e3637ba9eec14f14f60cfc1a6810126ab2c940a582c0a693012c2db8e8b1e3646967418e910bd2181420991a4a5c315b42ad83c9080e123c5a951a5a34a066a8ddce2924d234ba492c0e11d11093e0178d2b009601240238d89124a35e46b8824f1b3138ce27f84e316b9093e00587d11042093c6c94e2981ba4f6a6fcc45d084640426c8cdc326aa38ca446c15326a9222e06982648b6f16dc02b804b1a7516de6a480491c41116e1a8834708b649a4132445b9116054c22d80d11a5d) (ReplayFast.packedGroup 6 0x572697c0a119122eac25680e904d609bc5a180c3190612fc22193bd093a190433886989357223c3e187a10f7e22cc3d18c89095a19044d58b4304de3b8c9d980e919062b14050866102de32349d1836b0aee1d1a694c3a30d061d724d5c9ab135e197c32a8d250cca320c22184a71a56167c64486631a523232695c75f0eb60e0c338921702ed34a63b28c8f135626bc6928d27864e1caa692c6fb2565043e160810f20f9264619a838512960eba4a6c38504da07c41d7833712970b3c1224949809e08bc0d6448188e212042b748f1806e1784456488d8746035a3cad2b702e51cde39a873724850f4602f911684ab01548be424f80224a32066c7950371016e16881ba800b00141278d2f007201dc066801104aa001412780cd00ea35346aa80711a6e01cc69e86130ac615a4298805b1aa2103424a83d110e63584416882b1ad2211444286152162219c1668d45228235944498d58849f093c01c47d182960792127c0770fa2093a40dc13f0a651f46008804500751f3602185ef1ffd1e6e039907e88ff008483b40cda0fe00ea005c5ef25f5001603b8039000a100c457879b00150016002800b80723974005801120fe374a005c07701c6095475d4005807201fc03b814f02a6002c1e187d108fe00bc01b803500661c744a587cd019a251c117800488ff1f4401c847f11e2223401c800b0fa211fc47883c310361c740288e6a903700e400587d108fe23c403b815102a639ac80e894704763b0472a8e370bc6206a4a3c5f325bd23c603b894b0022420a23fc7d1001600e403b847f002201d412a8dc888ff1f4423f888d91e24d2223fc47f0bc21f4401c888d1c56395402f8949009a251c6f2494984aa01da446d2691b62252440dc05f103511fe3e8800b078600e438e804f08fe01ec4a6447f87861c74027804d00f622346d38dc900ee053c23f80cb040e36bc9878dcc929b01fc1a8834724d20994839830f03d925262b685630ab615a49704947a06639623e8c7d10022038c96048218c0e189a3e8c7d10072208403b814f02a6038c062894924fa2642410d08300711f4601c807701c6251a3e6ce211bd617d411781ad057207aa005c0390f9a1f44005802f006e038c4a68076801701fc03b814f02a6002c07180c704aa03146928207045e208c41080049a4b113c488894a801701dc008800b1a4a113c69392851222038c4a5400b809e00441038d2724ea002c8dd4d27a59e054c030805f1b2134960a780ca8fa31f447284991889e11fc2428e551ffa39324a4c077040e08bc0058e1c928f053c0a989488fa3018403b814f02a6252403b814f02a61f440638255018a113c2428e55040e08bc7268ffd1c3a208c410c78500151f463028d270142053c028804f1c52393470e89470196081c00587c90fa2401441083f32022110c253926c928f0144726860500ee11fc72a912d22151f3601c80770f9a39447318061049e00bc4a3424f829e054c12780c6928f181469380a100ee053c028804f1c9a387424a8e5508fe032c103800b0f921f44802882107e6125c93647cd80ee15b42b1855b0ad2038c3e689911bb23b044a382549323181403b814f1322252c84180cb005e014402782071c42178c9f349918c0a018405080372622178443f887d250a401480883f3089e125c841926d002241fc69247cd80ee053c7578e9f08fe09543e680cb005e013c74182071c464c44851800a929b420c4a5c47f090a3a224a4c02f006e00d47268e1d090a08bc0664947802249a2488c5e1202123c6345807690bb10bc22dc4792035095623f9082849f1994062421387de10ea03bc24f00ee01cc6eb40778426357403b8e95049e095475f8e3f1bae01d403887cd1d56384c6ce803100b23b2a03bc24f00ee35740348dd680ef093c42e8e3f006e116c02d80830f224014765824f00ee384c03d8eab224a1814769485d806e116c127805b1d96020c8ab8885268a3b4a22dc45b1aba1084765445b849e01bc22d8eaa8f9b014423d908284ab09546eb471d82a2054c0c7807b00590b9602280c684ab0b9438e8e6104aa3aac24a8edc85cb0b946ce84a30e3a39843d3815300ea09ec068471d8e3a0b946ce84a306a20cfc13582330f4f15b40a7855b02a6032c0628051090d1c761728d9d094615b40a8855b02a6013c38e8dd705ca3674027814f02a61e9c730822501891e9e03480e31ab91c7680e848721050b9610980df1ab9084e6eb806924d1083e2b18347257104166978d6d01be372206dc317076d01ae37e852e807301ac01d80391a5635b403a807300e236346bd8d7501b636146c984151129036e06d80591b25036e01981471ae100e603580db01ba34bc03580db01ba355406d80dd00d600ec03a8d4d00e634f43098187077601c469b805b00220d4419f814f0ac615a42888531041e051c69980ef00724c7c3eb87db0f4e096441580a3014a0fcc0828a7f0806101c26c823726ca3522107c0db01ba01ac69b85111a7a184c0708d510076016c1a8833f029e0d1c1a68d4505de0b444338abb0fb602b4057882b1672317c1f98237080e11e46a4406b807601ac036806f00d236ac6e68dc30a22052c0a28dbb1b6218b46d340db807635fc6da806900ea01cc0388d411ca238ac70180311cb2016628887988077036c047805901b64ce4492833f06a2))) (q (ReplayFast.packedGroup 6 0x160432580b121461f9c406846485af091416b8170a5b326ac3d852d786360cc2967c59702dd4b063d1900aa57b02840b752b39496293c9e752a58d061a6a854c70f215149f6242843ea4df445c008804b253e10f2936c1ff04d11e9e2ad856d0f4e1232934c3a30e761c3c384922fa4be48bc1ab525b97ca2dec67981f12145494e1388273162d48e61c39238a4870e240bb4fe79fce42ec92c5239870a2e8a913c3a32549482e1e083c3086d338e5768d3319c546ee2e085bd0e3545f6407923722b3223c5f2512da4720eba88fc05107d9445e21f843700de4a7a875c3d7090d3afe090816e8663091c75f8331186942a638485d8a0ef129c0755051837a25f604781ea866330dc604836112f225f41989051172609c41c390a9165607c44d587e12146307c329865d20ed42a64bc897d0caa197c83bcd250e554146320897912fa30dc1c481771a521efc37a86fb10664dac9e78b2b183e16042cdc0b108cb129c232433198120d844bc897d07120cc483b8b9320a22cac0f889ab0fc2428c60f84b90d2619c433d82490fe21f142cd8d2507b2023c21f50a38c963b4a828c97d0e561bd4142808f0d2a07b40f5867b0346414283bc68302ee22e434987c31656128c25c87a1183e3fe605880e89d7f0c9c61a46978d0609fc34b4e9f8b2e3a7a751c37d018608da342c68526313a7e1be80c3028e05ba45cc68304f61a522cdcd29111e2e4a198c26b04e21a543418b92848f30e41988cb31a3e0c7c123872d1a423afc5bf864106c21acc3678eaf1d3e22dc45c87e52462402c580859719ee19bc058863527421a6c13f8be8848f34841988cb31a3e0c7c83b859b0e5a2c045bf900b0f6e1f943d887eb015a32cc7fc83610d661b3c3608e9f1d461a4c5f48671070e07c410b8247032a06bc841c08f03d1166e68f831f0e5a348465983311a3e0c7c83b86d10b360a1440150779a3e165c67b8eab16fe192c058872d06c21acc36786c11d5e3a8c45b8be90fca4e8282dc285033e35a4160503583fa18fa198c3311a3d40ce0938174a01716149d74ffd84fe19f434a4ff984d609c41398be916fe067c0fc92349fb70f5c28141cb8bb23b740e582f086630cc46904ee3832a086a76ec6f90e061762769c0b104393b06089816e9d7709fc34d4ea394ba296433e8ea29d5f1acc36887470afa3422198ccb306c2297452c8eaf06620e1c1d4838517d231ec183872d0e561acc36886cf0d821c0c684867d0bb215f475186550ca619045bf8cf70e8e02c48754eaf99660d8418f872d0d661b44684857d1d5e3aec5f48ec10c821d1c45b88b90fca48c475f8b7f03e208746d780a116023b2e089837902dd3b0675d8be9063e3abc39686b306c23b0475f8b7e9d833b043498e9f894612e474f4ec183e219c412487f10f8a223a75fc31f1d570a147554ebb863e1cb43688d090afa1b0436786b306c2297452c867d1d4619043a389ab11613abe135827316fe3aae0478ea7833e07b2751c6950d2609ec25184b916fe3a7e67b80b10c96110c78a4e9586ee09ec0d581f9046519f633e86810bb13a261c7920a9d070e4c77146a79c3a1a9a735c057264111e62ca84789b3f09fc6cf4d7f873635fa731c607233d39861b48fda9cbb105496b4e598836447a42bc41f10ad22ae02a88aa9b6317dc6d84d9184f6364272ac5df21811c461d087109ca313349cc4e4d894a4ef271fc595276938de1bc92d89c570ddc95e4491885612423e7c04325e51cd602087ce8d471cd435148618e6a21820fbc18903ed384e13b8e129c070da47014d6d86f635b269bc36d1a6d094e03382529c5310849374e278082402a712c6172675388e1b5937690d3019443449498bea252212ac5f704a91c761e1871c9c430dd49c84e1f8b324eaa1ffc07b07fd387602b90a888f31ce423c846b206a4a1a709c3a30d0e07049334e038b064f5a6f5c58322b24f5a6f2d01b115e08c208fc11f02dd37860de90c29bb31be438193ce9baf167c1d0875e9b93162425d85b09b770d7413983ae9b630f942cb93b09b5f15fc9d74d338b0634ca6cfc1bf03c936766c885d90e7a0a5c9264d9183821a049334d899b2e364c2b7451d8a3a05d26c2c1771dc203aa6bfc28124b60eda6bdc53b24a535e6221857b0aa135d62a9855d1ae31b449af4d6d8d961d326b4c34b0676067c1194d6184c2099404a92269a6f16140ae42b5873a0e8c5d582b51912223c3df87a31ac215c42c685890b1634da6b0c39d07462eac44787c30f421efc3d182b51912167c6b0817d158a16c425184bb01d2320c1378583168605749ad836d191935861ce82b51ac232226b2c34506720a1433282369ac3167c2d8839d0976320c057817d158935768008d518a1e3fe26a2cac5015e320a6a0c6fd0e4d34be074879d135748dc0bb42b59a8a0e741c183a3175605dc91b886b0f8649fc3d087bf106616941d08c41068a0ce406b8d2f095a35042d582b50c8235442cb89ab191535464198c83097e110c6e587a508be13041e484db190a35362c99398856b05dc25687bf0b4a0ad464184bf1dc63dbc82d8b4308ba08e480d903e856b1fe42cb878102de323407d811327461cc4600828d06ce1dcc15a81f1032a08e45a14d45873a1df2336c66d0f0135062b8857302de04546424d3d822a05ba69bcc8d158a320c1b68d33815e) (q (ReplayFast.packedGroup 6 0x34cc3f1837b27b22d8436b80ad1dc5501607d811b02b6055c2bf80ad16d54fee2ca859127b13b8e3a982c70c823b8a9fcc34504714fd639d87391a414fce0b88d1ca69309ec9a4509586ee1e0408bc37b050a067c33190951ad2045c16053e7875e36ec1af8a80a7b30d7c6718d331b5e2d823c0c6610f014ed61af8d32a4b72bf46998cf282e30c6c3b3817094bb04fc9ea492f82620fdc29a417182e229740c187410542496c089838904fe4ed41398b7f125e24ac5bd83a30d064f6469453b586f24ed466c8b7f095605dc3df87c310661e842cd80e927ea33da9dac27f06f21a0c9cb8553276a05ba9ecd2fb0df61a6c34a93cf097d4ed605081770f861e8407493a389461a6a6cfc5550aca123a52ec76702e207e41bb827b0306044c52e819f24b2367c16080b7017a064c9794a5d84f64d2452e49578aa64d9a123c665210d05c60b88361048e0a4c4ab92530ece2fa45bf81f127461ec43f0935121460de408993fb19ed4e8e9f88be88fcf1f9c1604957848e0a4c1bb93ab02e2255c967c76717d1255e0b883610ece2c0468f888f0f7e1e8c459924b01f6255a52bc7050e550b5e39f81fd06ad06ae1bb81ab0d9e0b0a123c17106c21d0439882a124724b3c9298767048e2fa463d8cd916fe07c452b837902260b5c3ce87e1214633dc2cb816f01424e0e25580e885af48dc3f582d71009295e5bf8a5b14ae024c580535196fe402c58052cf82e21d9c68f8eafa6a21caa4abc377050a067c16382c11d5e19046b4420581864b3a0b8c17112ae4e0c14983a10cf61cec0c1814f06f2044c71b835724be0b048bd82050bf205bc01390a922714e0e4ab92530e820a843aa925b24724e0c58b8bc1095605dc3df87c30f4620cc3d0900b0b3603a454b8bcd0c930284324538382e2255c9ec92530ce21d04150875524b64e0c39586e50dfa4fcc9fc538396764da60f892e092af4ed41bb81710cfe19ec3a082a10eaa496c0c1811326d2254c4ab8be522b2176414b86c105894da61bb867f0cf64e0c8ac93a306864da29d1d2fb08fe4abc96b538384e2035c1bb867119aa4b8425581ef050a067c813868b046545660d586cf058d05c60b886e327ce0e8414993a302260de41608195029e1cec1ab81ef2746494c1b092b916f645642a987bf02de1f8c9c154018956229a9f3d3b502e31d04150875524b64f9c929923906c2060c089817117462cec0f8940128071efc0bb540186f21cc43f1877321460a2c63093fb8582165c3f3c195270605ba0b8c11306f2494c91c817127f61d6c2a9816f01421f9c5e093ff82ee4ff625587df8fbe1f0a3f3c3610e6205dc3e187c50f421fbc074894d09562d523c5c0e90f161f9a9fdd23922fb26ac4074171a4721b948be93d90dfa4fec5e08bdd024e05c43e187c124fe21449fb53fb8dfa1b949fcc3610e62223c3e187c10f8a1fbc93f8851129a2d545b9812727ef4fb41f8854f0a3d4fd605092cea2fb48e4407923722fa1bf49f9903317b94fce40793f1a46e223a9f7cb1720162a5a9dfd3bf16754fb625583f109354fae34a869b0cca12fa9f3d3510e820a843aa925b0eba1d6c1a1855327ce060a9f4c4ab1b094f9e1bb811302de0b04061822f044a4f7625f8698a6a30a140cf92d7244642d296bc28524fb067c0f2524d899a228234bc2851ad10b7619a824305b919261bc8113259d0cc60a8829524990cb608e832c812f496c96b8331048e4d44324905105260e845a589c9139a1cec5d9826f101a07c464a839302ee1efc3e187a30fde402c1228acd035e053c1bc81130b2e0bbc1ab82c102de04bc0958097034a00b2324d25b26a24b5c198824718922d2c3248bb3071e05dc3df87a31066402c2cd8acd192a0de4089859702de12e4047927d0d2d19261b589cb138e1cc4137880d03e20e3464a8093159a0de4089859702de223c05084938f7e1f8c3b98217051606541604093871a07c4137836b0e62161405688a720161ec43db87eb100a1e843f2824504920a3c14880e5043a085c30681b10ce6124c32480350126217a9a8d2d71d560cc292dd2d70662091c9a8925b27b94f8e056900b27c34e849efc7e50f6d4f7675593d90e5a1cac368808f0306044c0a680d9115210ec21e81e909724cda9edc8a903d14f661b0873116f62f9463b91590f8648dc9ebc7c50fde203c4a653cd8972199434953bfa0162af29dec08f08794ace25380e8a4b74ed40c1939107420a4c39d814f06f2044c1ab82c103de065492983a106c22f948ac8b7b25c21efc33887e32572020492d82170aa6157c387870909724acc050848ca76b060c9d8c37705264eae0899368a74745645bd8afd25834b043df53998db20b129c8c6ff0e554d469a8824725ae0cc41c48eab16f64e4457e92d920154e465bd827306f2044c1c48683272e154c0b7817701423aee3e187a101d2128c75d537d8b1e43aa828c27f20a14dde1eb848aa6bf48dc9215351848e4b5c198827f26a1166e2c0864b0b354d5601380d2a6a31a0c9cb800d07461a6c34a84b9269235d439686cf0cde0804130808f27b210ec99b81eca6931a0c0fc922726ae41fc92c5339814234da1ecc3d9222d4c861a5833d06a248ba98fc08f03d94c4614b86b0a61f1b3c39652fb852e1b040b4400d8dfa0032979c29500594b86447839326f9203613781f106d6) (ReplayFast.packedGroup 6 0x1fbc4a552cd821e2df45bf8a81259a05dc1b687bf0f8a22cc462874716f6190434a867128831d64a1fc6e50e554fbe1b7810f076e0e649f7489b8f76226aa1ec39d076d50ee0569410a87317c434954378d9e176469294358cfe1d727bfc67b1efd4fbe5f38ba327de50ce1c792d8a863154c27f411797d20e5c08b53bf98f24efc63d86978f620e544d5411797ce4b649f7410f821e045c0cf83770636044c34b542f8986147284ac1f904ee08ca08bc10f212a043c18d8116a85b48ac076542b871e3612a14c06900da097aa13c12f26d950963319177a2ee0edaa11c39b04f20eda94ac39d252950861bb86d50cd21d329f9c6630d29056605781589b3b0db4699410f86363a546ce810f27e632bc1bb8343033e0b0471586d1193e15f4359819f068a0ddc0899421159a1eec1b688bb0e8e19041428232a84303ec0898acd24970db49254d9d821e0ec40878d9d06860ddc0cf82c1028a07b2a0ec4d30dee1b049884fe7827e14d26cec3b3021f043ca0e8e951fce27244e68d9ca83f0ddc0898204a83b09ec0874d9d83f20ddc0cf82330c8200146ce4fe7862e3f9a979c29305dd3f9e08782791fcd043e18d810e9abb10ec25f489b91761d1a087c2851d2a0ddc97989cd1392226c0cf8d5d0526070c1608183023a043a6aec28525e6226c0cf818302aa35740f6489b9d2a4bcc4e489cd050a067c0f1889b03060214087c19f06ee043a979c2851fcf0ddc1db4d5da0e6067c0c783771dc601b444d92af1fce172c6ae810fa5e649641a5810e9abb2af409f853515ea049c6ae8ff49e033c047b380df204d506e36c82c29137067c1bb8047008a226aa0cc0fb0581505e26b856ea82334dc91580e4a81f0a4c37f82f0a5e702f497953f39d2a32c418b8e9519620ddc14183b707064fca979c37702c202dc97982c0a81b4d7417053f3833e3a54658828306ee0edc1a183450582496407d80a102c205dc57f87bf02361e8c683857f02b14f9e20186289b3b295432a8d9ca15b07b40f28ee380da42d275fc06d21593a561d3800c94ab197c74a424b8cee092a44dd25906960b023f0c5931d7d06ae14981ab10b21cf49f946bb81f61f820b8c89b0d7500360b88a55001a09cc70f93730d96198c5bd400d94aa044c0b8837b0b3205bc050800d0716387c9b987810d961b1436a86410cc619445bd8a4f149617641ae8ee30cfa488c17c925ba2fa0eba911c27f038250441314ee38716503c5f24a5582e229547718273063648bc5bd4ee394aa488c006838b1dc60be418f93e710221e8c92d93b102e13b4e0f88ed2a7630dec3c04ee394aa05c41bd800d0f024ec477187bf071605da9d8cafd245f1b2c3964ee38f46488ca028ee2a4470d7c1ae8a8094ab0c6c52a509586f619b252ad09502e11f8605081568d2f0b04331869682e300341c5817114a229540c1814f06f2044c9118b7d06ba09cca068d1d063e4ec41498e3705821b3c36081950fc22f9c1cf81cb0e7e171c91747e183e226ac3f08216a76305c4006818324462df413983790226503468e831f14aa29441c592bd276209fc4d5879d0fc2505a9d8cc7916fa0d741c5873317ce4ec40bb53f3852621641cf873f0395488e9f9817103062954528831f02260de40cf8285058207b4911834b052a022c01680b724b13dfe329931889bf137c7bf5417a82e1b0433e8ffd0d361904251821b01da065403f81eca82f0b1c1628195052e086ca0ac6411ff9504e368811b058d4fee30a871ea4d31b9433887589aeb0c7c757476d833e18e61428234801b18e43b6800d0d9649a470f86cb1aea2dfc58080ad06f635b43a786410ae216549fd8cf726931edc41a8464a4d318e49eb800c9aeb1b2c1bd874f0aa64e1a006c76d02e200349348182801b05c4690876d0c7231e41c2818306f2044c9a48b7d04e650343418d29001a4e5c3728d131aea05dc0938d070f861f0426187a124fe214428f80e901ca4fdc1f784a300fe10f466b534982e234849a4876d8c720c7c0b8876d0526504c3658e370305504e6908be707421bfc138838705e206bc44787c30fde092c9f5c6710dc51db631c81830eda48e63658e1e8edb060c91c863902e234849f5837902262df4a068be703e20d7413882a113561e743f0876d119249d4072821d042e00d42f4819ca81b0284058816f0b2e33d29f5c31f033e0a1475592d724464fac33f92aea7eb1b2c18f872ca7af198c6b653b193564f5c3e152bd8d9e069c1634ebb8cca08d231cc17127ea060c0a7837902263aec14983050582063431c839f06ae07fc934859902de013c6f0812f0256293c01652698526053c1bc839f02260c141608e370bf2348452a9269037a0bc231ccebb0526060c182811306f20b040a7817127ea4af42cc816f26e608bc31c83570742347a95ec3050526044c1bc814f27ea34845f383a1276209c41ab8b7d03de0d7444792e10f7e19c43f192b92826154c95e4ebb830605c475d940ca8270b041ab819503de085a75dc11306f234742cc8e1f0f024dcc0b786c50cc6347c05086831a524e5c2d0871b0c3a3aec1358263063650468aa81ea9d770e2475d8176a81b060c089837902e234742cc816f281a4dcc32080a124722f945bd940fa74226ac3f0540d9a3a502e3319372a8134a446995407a4ae1de29ecc1a505813b8e3d193fb06be))))) (q (q (q (ReplayFast.packedGroup 6 0x49ca3f2c3630fc951ae1cb827d073606f418492cd0f8a23141db833b067a0bc49348260a8d3203c6dd54678ce21a52a32c261061e0d2c6f0546385f631eaa30c1e503d6516c396545f85323782a2ec3871b7520161c28dba8fcb1ec43db88050fca1e0aa2dc049274d1e0e19a82a3042d03fe07e80ff0f0507260e4825ea8b348dc966537789724dda9c7c101271d515e366872ca6bb0d942bf810102b540ce1c79032a44716f436d42df824e0b7c9ae817491371fec15942b78d9a1762087c58506da226c69b40db804a005c0634097809e01341604093a522380a006c31b28ae036c00689c9139a0adc04b837b0126043c9b98e1f0d8a1b543c0867d24464eeaa2bc0db0305515600d80110191514e0138019018951361cb81748daf0dec36b85910ea5036e049839b056e0dec14080da8f671ecc6dd526d8b961854936802ca82b0fd421e540183fe02e48945397870a0eba15bc2b704fe024a15bc31b056d4bee2e785c70e3538de2668a5d87ae4a8a15bc2b701260a4c3deca5d1bc10ade3de92fb1c6e0a5c1a594530f7a5054049800d28021a0c13082b70e5a4e5a15bc09306961a0c1308c49071e043c5a58297056e4e5e9cb875d0b4250de30e871aa8031ef40068c49282a0e3c0878b4b1c6e514c04994370e5a0ade14a829706960a2c0c982b7280150de3de9252a8031acc1b589cd0e621b443678c9f0cfa15f40bb87bf11661dcc7118747192a082c1068209065a35847c64e378f7a38dc97dc00d196138dea0a87bd28a6500497d80931c6e044c1bc8683272e1d742a985a10d4a05bca26871aa5f70de40a7873b24be024c93c92fb001a38dc4e69436a8031ef492987bd2802505252cc9c90ece2962a00c093021e0034624838f2801514e3de941501260d0c1c183a3001a32c4087809324a650060bb87bf116638dc3688c9f0afa2d2c1b589c9139a5002a28c191031e0982a27c2650f360982a26c1c104c6065c0f5544b8382098aa23c6eb0eb1072e14986cf0d82072a93cc73f24f150563de8182a8031acc36786c1282a1d1a3dec09306de1ef29fec38f02ed4fbe026804f058d4f661bd936ea09f163c8275253a4a63472196c59706f20cb2929d2531a3d024e18d8092a7031a9493286d8823b0de408e93d8843b06bc17741218da2164c09040978b323b2a049c21d001a025c049937306f21e043208837043a043c5d98b4b193e32542bd80b1111e4d269c98464812f087400680969d830e849c04493858217e41624097843a32c40878b4b1766124c3aa80930542025c4068c89192a165c08787eb06f23b045d980a127fa223a249c21d27de124c10e800d043a043c04987eb17662d2c0f883790f024d2464a53ef801a32ca9a4c3950cee129c22187f2a4a71d9c6574493821e0874049925307264d2424981f1001a38dc658828b0e620daca215253843a50023f5d2530fd62eca249c21d0d66124a9a4cb4b21d32df43b38b7e8927024c1bc810f001a044c6588bb3169632cc398836b0fd607c41ca90e9192a165c0b780a1092605da7fcc4a71ff10486090923ca05b1f1419b4e95918a1d62671c1e503da01b49574215a05a085480149c789721a4a4a5c1f121d108760bd8093843a512c049894b06f61d3c2ca8837043a2a5c087944715011fae138826f169508763f589c701260dec4a588370e9a1d3c3208595043a51324e3c09306f6252c41b874d0e9e1e0432085530fd608744e3943d0d1a1f2a10ec369015a09bc0f88ce327be08724e3c7eb1296024c1bd874f0ae21d343208781021e2dfc1ca9403021e2d84057883308c91fae4a5809306f61d3c2b8874d0c821e0441b810f162e2f34056934919c5024e04987eb2895217e0d782f08fd70dbc04987eb26a22c023f5c093152e0e540878a8103e209bc0bb81b38f861fbc9ca40939d2a024a08bc1b30362217a049c94b021e045c6588bb316961cc41b5900b015a09bc0f887b10f6e1f9410b8195058e4fbc1618339195e402c3d887eb03e209bc4e589c70272024c9ca8c491966501637f82f2a7df0a2c1498805071a312208bc36f022e4d46144943c822f0dbc08b93ef1296043c1c9944f04de07c4a02828b26a207c41b4873328871dcca015405815a0da408782c3058a0654a219404a89f043c5bd53ef92961cb29a8cd2125b24d4208bc10f022d252e4a593ef2897003456653efa7de1b5c1bd894b0f025004a268369015a09bc0f88ce30f6e1f9410e8641001a0dec943857104de1e04a258c94a89b043c0068b4aa80300345d953ef9296043c150800d19622ecc5a58585201609bc3d887eb27de025ca008c88a7df2d2c5d9826f03e24e561ca9394a1d30dac71190e921454efe30d8716a5370e341ca8c7a9297252c36b836f25364efc3c093eea897129c45353ef84de4fbc572888f094e02c43ef5449a7e21ec2a23c39303e209bc9f78ae502ee02c43e187a10fde0394a22c24500fe06bc14481eaa7df0e4c96c8ce386d236bc67153bfa5361b5c1b78a9717aa02b46d787b70f424efc1ce83b704d61e049598bcca77f2a5c6d787b1246e2fa4966c39702ed4a6e08786cb16f51006200808292970dbc144943d25360a249f786b301ae0a2408793bf07264b3413781f1204236dca228aff06d2252aa22c1f104de0e4c1b5894b929605daa21d3df042d252e3df87c30ee6) (q (ReplayFast.packedGroup 6 0x96c1848baaab4b3dccad1c25b01ad568620a8fd0ab3f0c6496550d18bc2102486840cd8c0e0332acec395111e19dc74ac7c51d294dbe1bd858b26dd566e1ce875ea34f00dc30291a6869b0d341a382ee8a4f149c4614fef9fde42c2837c61320dd566619c833b20ea0ffc17755978aca155c27e55958b3a48faac9c587227a13f2ac8c58f09f945de1b89176a3eb16141b691f4ab1f4a042d5558d8b12468c2d850a187e24282304c3750e990936304824cab17161c91e5589864a1cb2ac3d24b252205d2ac2c66124e5560e1ba8780a9db0e8c3ae4f6586ca056a77fcf6501ba3bfaa07c307281d4fce14393f282b3160c0ac52d7860e4e42828c31d25ad39761879050806b00d472e545186fe53b23f2c30f0fc91a1610086849c4b01e4712494d86a20014320833f046d1fc63f8894c9ac351446b04515872e14526f5c3691bd54f4604593d0ab035524a928f359e6a106c7a65017a02e41941209028aaff0da40ae52f182664bc2abec33905e5182e4f5860b087d3326abe8cd10a763322abec53f0a82340aabdca2313da14ec4f454138c361c7a7f8c31f2825288e29f854114452cce7018b328217042c7f855798bee0fb2abbcb851b3a2a1a070c0e301c23ba2abac01b00220312ab9c61f0bb155c65ec853b17c155be651853b195555b602883e8aad740a4ab4cf0701ba3dc288fc485223d080e101863eaacf415c0718f06aacb5524aa5cf352a963d32ab1c5650aae1402ab0c26f16a1557e138827316395576647854119490b0e1a183390585556e0118015019155360c6954caab316643a955578aee15e456e47e186f21f82aaac42323d11b5e33186d6aaa715e4453555180a24bbaaa7c35f02b95526aa491ef081647faaa6c1910465552e2048f3eaa93105c21191e2aa8f15d42b98c90979315d42b98bc8a7df4fbc85c4ff189aa3fc2588c2711621551609992f2aa87406c1f287750bee0b1aaa0cd9701ba355aa9fc5770ae6328aa9ecad3015e326aa9dc399073641caa9cc5790aea15cc57055379a3214ec68655358b2a121a724c5c11c9154ce32d866107d91ebe0c687ae83c706340f1490f84e609c448749c1a06627027f8c2951fe1066e2de819aaa6315dc2bc857515d142061a19080aa5f0734274552d89a61c1c299552b8aee15e42b98af0aa53325c5a68e03159d549e62690331955182e30583ec83c7063c0f15525a3ee483c20b8f46aa4717cc1f2511f8be6447a164c34306720b22a90c78f02e938ae1a5833d059135a66b4831b1c55543ea878ca880e701c403992f2aa3f02bc53b551d86ba0d8449a551b84de2ec2a8cc5770aea326293ec31b24f9545e2e485bd0db1506e0c681930bae1714a0d5515994215046455513896a12cc5dd55118aee15d42b98ce6aa1f14ec6505399858a1a94249c49327313c56325836b1e2954362ea85cb0e35542e9ae9509a52240caa83c01d0022048a15bc6bf056d54162ea85c30dbd49ce2c89272aa0716443e9874eaa030a34a5f546985f651a49fe42e386ae0b8c12f54fd829e53f2a37c37328dd53fe33c829ea9fb1664a0354fb8bf21b6a728c5931ca1034619a80d10bb153e62fc86e0a9ef17d40d654f586e64e3aa79ce1d035a17d42435499a93230da95ec31d257953c62c984fe88ff004c00880d281a311fc01380d0a9df17dc37054ed8cd253ae363874c853f1ab414f54e98dfe217c17994e7824a05e2a72c6e529c70a3416fc38f05bd5386193872ca0330d942bf9018a8bf164427e531b8be21b823f2c12b28bd085e368931a82bf1f9410b815e840b0df410254df824a430aa6ec39b04f251eaa6dc14b0875047e2c9837d017a047aa23c14b0e550e461c89446a9b30e540bb54d7a58e5232a6ac375291f0e64a47489b851a226aa69c37508a50ace1ad82b2a9a30cf40b754cf86b60d745955303830e4c0c0db54cd97260bec5d154c58dee5312a65c6f709a614baa64c6b30e45531e37b870126d5531638093ce847f08fc16d46ab8c361aaaa61c31104fe51860de9460a9830e3c1cb8c7aa97f07c41b187729d47199475154bd8cee5232a5dc3670e8d52e6146902ca96f16f42fa8ce2a96b17248cc54b3828a05baa58c3111bc10aa62d1856e84331f8c3b982a90431217e3df87c30ee61fbc145885f048903060d080c0a81350240bb4eb786fe3ada896c2fb225948ae91592b2a95f0c4417854ad834608d2a55c1a303c952a619381ea91370d9444d935c866b009400f80d0843b0cd4145821d0489529e37e917ea94b431c28040c1818208c29c7c39d28f51fee1b2935d0ff64e3aa51c6af09aa0a7aa44ccaf291231daa50c29b05e109de13b81bd073e499a1f5c72b07d61cb2a4fc023002a031aa4ec0a11ac9526e32086b30e8d526617d8c788cdb0dfc33654978342022c0f6549583461b82a49ca5914a152460ee814ca91f0c341db44538b22114aa46c443094e127244dc1011135522e330874aa9130bec61a5469a46e51a2a43c2fb100922d620a8613116938fe1e083c528a638faa42c025002e0312a3ac59528e9520e19e944ea8b70794a2d81eaa9031a9438b547f8b061192a3ec39b04fa51ee19183b6a8f30c84a1e547786ea1d3aa3ac66728e71b1c3a55471873251be18483b6a8db0cec17952998d921cb2939c6c90e95085e15582a52532085a804c04d2012) (ReplayFast.packedGroup 6 0x462c30a8e1687531cfc2b583550ac215640c683c30c361aac1d585f50bf2382470a8e190752383421982ca8dd3383c2b085670dca0b4c9728533036e382c120915f1c2d1a9e03192f522d206e48c58e7b1d0208f4222464d83a604fc14890051c0219341298e350d47449471d464d827e074c70081df1c5e0d3c1a482ef052216cc4419085113e15842b3864d0c36391c71d85330a260b540478c528c9b1a8c1e1873f0e7a06341d585d91c6217e4722864d1c8e0b5435086f10a2638ea326c73d0e76193438f46a387861cfc39e873b031a17fc30183ab0bb2391c71885f90e3e3914326c5091c7613842a1462f8c3614b438f46238c2e1a2222bce2d102a392c8a9813f1c090a460ee887d052216cc72f429190fa20640ef81d30b6639dc71e82911d52115c9728ec888af074c0ee81df10fa16cc71e881905223aa430980671db6115c0dc87db105641bc284862f0c2a188a317c3530692098406b8dd48c471cf41a4873b069e1c7c2f2c13f05dd115e76d81d31c7a1cfc39d823d04823b5c222c6150d110eae39f873d031a0f042fd85d887531794270845707990a460e981df03ba1cfc2b583550ac215640c683c305223a4c1d48edb0d56176c2fc81a31d923b642709185079a00f42278d9b22aa37521d4c1d303ba077c1488e9307720f0c71e8e770e7e1cf41a4873b069e0634372861105a60bc41d485d90bb617d42fc8ed51db21a841d58ed7088a178e11e8688888b38f4169861100de06dc3ec886326461bc21d5c2410c5e4c0a1d4ce3d05a60d4c1a4861704c23b5c120808f17390a461e18e3d1cee1cfc1a9856b0e7a0d542b083490ab20d3c0c685fb08621aac2ec8edb05e2185c16982611dae09045ce42538c0a181c71a42119d9a249475c41999b8e36cc69d8dda82933aa4749840b1ab503362f085df1d3500d625d80cb019a3dcc06684bb019612f401a8ef71f223f1c3478faf0d163f5c2d295a307563e847df85e71fa2101c0a482111f2a077c7db88950a8e3e2409d8f808293101c06581991f2a1f3c0f284e302923e020cccfaf03be3edc1d681811685033601a84bb019612f40cc80cd1dd24d3477884131de9033601a84bb0196066425e80cd1de24d3477440cd806a12ec06581991dd200d425d80cb0d16066477c85dd263a0334ad18eec819b019c06641998976032c345868f097a3e440cc83a9075611141488fc91f463f0430285e10c4e094c43e42918bba032c22283ab0522181c313887f10fa4a141298fb91f8a1cd40a28f7a84a7205498e825285233e743028290888b11141d5d01b0fa10ea625e8f910976032c34583ab07511116222840908263ef2222cfb9083e3f121d5cf6d08263dc21d4c4bb01963dd47b685dd0c0a189c43e9005027e3dc48928f608523464409f8f9f224a3e120ccc4bd1f2212ec065803505221a2cad181d307523db430281991f2e17747c9862310fa4014892813f1f05066630280cb0946178c313887f24ea06641088f7483332d4c53c81991ffe1f34221858306ca00fc7f184608753074c1d48413083e3f247c78fb90422012c1f483e70bee07642c38fcb0e961cb43a18b808753074c7e284091fa63ef402583e907ce17dc0ec85870e961cb47ea8743170208447c942918d1e3bbc34784bd0d163ec42ee82911f32568c7b3429185223eb47c88fa90c0e188c43e9005224a04fc7c342919f223ea42098fac806b12ec065868b0d1e12f401a83a91f5e3e647d8829108563eb2148c6710b4a398c441908505223ea430b83f90a1215147d642918c0e017c731887d102a4684802887f0bba03340c384a3077641bc1c688890bba1cdc0f882490fe61fbc2a78443088a193443b874305221ba435143a9806a12ec065868b0d1e12f425187891b260ea4065807f11e21a9c13883ab03ce406c7cd46a791e21a9c5a98a791686110c2c184611c4220e45ac87bb1b391a9e13783ab1f463e6c108901b1f150eae129881510fa22621d4c4bd09761a2c06587891b26018401a807f0d1e3f5c7d085af1fa20ea41d5826f0422094c7ca87db2036455c0ea8fbe87573f5c5a181eb03ce388418a832316b21a9c3a18fd8875319c413883ab04e60ea41298b5314f22c3c3ed8d330d0620ac3d88b5b05d63bfe45e87589b27105cad047898976032c25e87891dfe185c78d83f9003600442ce82571b26366c6cc8fd10842446c7df4d93884610ac2ce8fbd1b2e364c88dc3e707d213cc7dac5f72b153bfe7e3842b1f891e2601a84bb01961a2c25e8788923b20e43dd8e028f131e247e4934d1ee91e2603f85a50f124d3430b83f91dfe3dcc2848e6311064584ab447899f3a3f1c7b6805f0bba4c7406640358976032c345868f097a4604ad280351f523f242ee8fc5085624747da8789059a4ab47b6491d9eda4ab418881d12b4e2d5a01ac4bd09761a3c34580cb2b4a181420b891d1f621774313888522ae3eb447880351f4e406c7c6491d897a12ec347868b0196569420b86050776128c338891d22361774313887d200a37d439b82112b463d8c478901b1ed5446e03f88f1226e07b248ec417123a3dd4956830906222d5c1398c8a923b105c30283bb0ce21774313887d200a37d439b81d12b4d1cde313887d123a2d4c53c87370886160ca46883d0f4620cc3d2815908c2130c88d55a784e608441378f63255a))) (q (ReplayFast.packedGroup 6 0xfec3128e3b110a10ac8ab8e671afa41fc6d94627875617fc7238ed10856467c44291571bbe12447338dff0c4e369229cc06903d6000c71a8539110a455c6e380711d4a10ac2488e671be2363c313c225012a39aa29cc6e91cc50fee8b392aa85ab10ac96a4059800601a46a38e2f00b239bc29c8e711cee01e402b83c1031a0b5444291571b7a39d421584911bd203cc016809507f50b5673b82d50b6514e673b80591cde0eac2ff80691a8e38bc02f8003082e07ac29c8e730b6621f440a81b9047a36f403890bb01be361a29cc4170a72398c3488e788a73105c02f887d110a20548ab81b9047a36f403890bb07f7399c6c340599c5e01a46a380591ce2184c20583a91ced016673b8e2f031a000c0348d4700be0164740861108460ea6313910a80b30f0c39f856b0e7a0d542b085590e7641d4296861b0d56100c38f85db059a06ec73b400380d214e40018d471c5e39dc703805f0c0e0ea474083fb00b239bc353c5b52215189e02f85b5910a455c108405980d2351c73b83fb0c0e1cfc2b583550ac215640c683c10bf61aac738805910fa40148928e7480b315840c683c10ab21cfc2b583550bf61aac73880691a8e39dc1fd86070b6a39fc02c8227233e39e22dac8931ce901662b0818d0782156439f856b06aa17ec3558e710faa37a401980591ce90fee21184171cde39c430d83aa875301a40018d471c5e017c7038e7722d21f6c40a915710fa0ea416a8e551cfe1f5497c8de887530a1429c42d5885639d202dc0310bba37e2001c53900d2000c02d82d51c7a384402f861125561f6c8ab83a91d2600dc04184030292225c15083fb050a4e9c0d68ed90b7a21ec28483f887f700440298dfb07f644fa1d4ce3d050a3874150889685ab14e400183a90c06016c14282d50b6618942148423082e16d42ee82fd05a64aac3ec88630eae1bba17ece391c6238d442e8e4085ab21f44418885102a1bcc8ab92ab1c02017416a82fd04220a8470e8e308753000c301853900b61b941a7834905de0a1414486a71c02390c02e82d50d1e1a3471c8e4108520ea42ee86270e4a22143ea915725f2378a353c05f117e10ac21184170d473a947478ecf0c2e0eaa02dc0691ab634fc69c9169102a21f43ec886305a6181c03486250b6a1bc42898d56800714e4034800300b6356c69f8d391ad6181c8a9861b102a0eac43e8d4b1fe6355a02dc3c30e7e15ac1aa85610ab2063402d8e3d1c02391c02e861b0d560eac2fc8e311c8a084471d86a30f25016e02f805b0bfe186c76d8e1b22a61f6c40a915710fa1a9c2158ed08423108c0ea405b80be0f0c39f873d031a0eac2ec85db0bf2084439b860700be016c3148e091c32383c351887e8e6f08447498ed9006e1cd604187931d921a8e9428e2884230844326ce9308423b22108c42b08463a3a001c34f06920bbc034864d075608443ee87350006356c69f91271a95000e39a80030d451cd639e873b1c22386c7058e0904a61c7c28483f3231a4342001c2d10006219c8a98ea880071cf439d87d90fb61eb48ab80030106142401b871f1d391a8e71e8e3511e238c2326c0690fba14e42ff864d1c7a34fc7008e35082e1cd435187908e6b105c73380831afa00cc1128de30faa391488a887d0d474014351464d8bfe01a43ee85390c9a185476d8d6b1c363ad420b91530fb620548ab887d0d4f399c04191151b4a00cc77382250faa37fa326c0690fba14e435382d11a7238447058e17082e36b4326888522ae125470687351c12015c7338d77012a089423d80c88e6b105c8d346a78bfe468440a887d0d4e01a47548eb10ef6353c374c42b1d491a9e2ff91a1102a21f43ed91570fb21bcc2de8069050a1a9c37485e39ab6104c2f146e980d2105c17e814905423872353c0690b66356c17e8083054200bc0d6464d9a72384470b84170ef5188e3b38c5a8bc73b2420b8d568a7301a40f5445785a60ea639c873b189631f43b38c7e842308446ab8ea508163a3a108c2111a9610547434211880e10846a7406983a607740ef806908060ea409f85391eba0d3c1a482ef080601241a9873d0ac21cec2b382530a62115c38f85fb07d21854130864d0422394c71a8e0b1d623a941688241084a2e8475084bb0a7e2e8a108c413081e38ec10885e30c45193673a84131ce1188e03388671c0a462c70b4539827e0ea403481df03a619342b085670a72094c1a7834905de100c22b86231d4a4cc47388e351c163ad41688513227e31c46f884fb0e51193609f8069080615842b388d48c47104c2078e3b1cea3b44108806720f2178e2ee916688af115c20484131d1d115e752841f1d0d0ea609f81d31c7a077c73b8e1107523aa430981451d92450c6fd43a983ba397c0e98e3d00d2100c0ef813f0752090476b934d1ba90ea671e8e771c22100c1d4934d1dae18340a28ec91bf644fc284851305ee3b6a1d4ce3d1cee3844168834f06920bbc201835304be0a4476b81451bf60ea4306913f0a120bda1d4c73b17521d5c76d42918e7e1cec311406983a607740ef80691cbe0a4440a8e771c7a0ea409f8e1087531cfc39d806325ea0b448c585ff036a178c76b4069852220540ef81dd03a61cfc1a4873b069e115c2d9887f250a04fc177864d0c0e1a9c39e85610e76159c7038dad1c1e01a43748e1b0752382c29880670e3e) (q (ReplayFast.packedGroup 6 0xbc43e888522ae037402c8615200a0004034805b1da255046e89169012a4c54707405b8c0e449424882eb1c3604f46ff4059a00a17ec6ed8da125be02547678eb1257e44940388e16805f16cc001c069031a356c71e805b000600bc0da83c100ae0eac30b86151d523b6c4398e1103721f6c6ea80f300b106e641581ba80b3017c39f873b00b23b6c30881b9047a1a2430b8ea9235e06ee1758ec880b31cfc39e873b0c2a498c34482cd00b106d60008e930006016c0348d5b063600dc71e805f0e7a1ce4a7d87351db1016611e81b4805f00bc001800100d2356c71e805f03b6397c76b918b0fb6455c02c81d51d25016671e805f1cbe3b5c8c587db01ba366c415860d0bf64b7c7648ea9224a0164708402f800201a46ad81db005e397a0d2c2b91c3903ce03880310066366c85b8dfa800701a46ad864d000201a46ad81db01e6000c754414986363872079c06904a6356a02dc3270001016672f8353069209846ea807101ba42ec6cd40038bf6397c0018d9b25be00be0718ebc8007037472f400180d2000c02c800100b607ac71e802f0e56052474983ab0ac206940c685590e7e15ac1aa83c10d563aa43808edd0376375403880f3026d06ee7648dd51bf600cc99588b48293069403483c9006e05241108ec925aa1e4c94282251daa179c0dd93430faa37ea112c73f0e72089c33787d5089e0f3c6fd422180d20f240a481a50e7e15ac2ac873904423b54113866f04fe1a4424493071ba9052620190750291088676c85eb034a0d041a781bb044204e416242218c823b641e4856b0ab2159c0d68053009e37ec2828d9b091e0abc273845d183506ee01b805f044a366c22e92d1202106962fc94e0805f016c000805900061cfc39e873b031a00bc1d58e93077206941e185d90bb617d42fc81a31daa3b640dd852d0e2906ee71e818706921ce41a782f11db6184416992ab0d42211463e8b3d0c8a16ea0d2c001005e0eac71e80691d5205240dd873d0e761c5438b8509059a0692017c05b000238f402f806903d6000c39d85ff0b9606ec30d8ea9005e1c6416691a10fb6455c1108d9b1cce094e20a8ec884433754027818d00e24c12017c5091d921e640178037006200cc6ea8e931b3637ec03882251156432a0ddc0011c7a01a40f5805906920d3c1788edb0512115a0d2d10320dd016e00080691ab500f61db88da80030164001806906920d3c110805b1a7e352c30385e1007a353c0d280011a6203641788d6b05a618940348d6b0bc2181c39e873910fe21f49428815113e06dc11e92c50a121bc46ab86a1083e14dc6b383d31a6a17e437741a580d200f46a786070e7a1cec078887d102a41e48d08d6b059a18ba078c069268a355a01ec06921a2178420480670f5235ac1dc8607030e0494397873b10fe21f44429285102a40140dc91a107e608f416682cf0a12466c6b184970ce634c443b807121764afc2648d2d012200f43bf83d3202215ec6bc880b01e2389c430405b8442000c02d88f1082e38c42d9841700c2181443e8815200a06e48d083f3047a0b3428492c51b81016e11080590006063402d8e3100be069445f842b1d1d0696743873d0e763a7417e852d0c3641d42ed871f08060b340dd405b80b2000c2f0842300b6189c0d2928510fe18a4410825301b2391a0d2c05900b6108c2f083fb22ae221441081a487f7016402d83fb0349189e21185e10c0618a443f887d250a205495581a59c8a38a471d405b8846178401b873f0e7a1ce42fc86270c0618a443f887d250a205494990112556136422786e1034a067c3378e4100b635f485c8db28c4f17e421185e10e7e15ac39e83550ac215640c686e70786176435585ff0c5222148ab86268ddf136415f86e08dcf108c2f080371c6a2084442915705aa3a92313ce4707f7017c10842fd8e7e15ac1aa85610ab23a7474383c30d55088602c806903d60bf4110862707f6105c37386ef00624ccc96a462787f613ec31346ef80d207ac37783ab0e7217742ef8da31dbe0894242819a8ddf016403481eb05fa08841fd86e7082e01841f783ab0bfe000c39d87a903762084166887d200a0fcc28486ef0e5a1c62377c6211b4a377c03892c88dcf0eac71d86e7006235f41128e1d0faa3914449887d200a0bac72386151c8612546d98e3908f64fba373c539115a089c2ef87d51c890fee20b806107f64d2c6f143fb882e01841d583fb0dce105c0198df71be64b946ff8615092a37f21fdc0570dde00cc1fd822508f642e46d446ef882e0184373d3330105189e1f785fb00ae01a41f69331097210f229cce410bba22b21fdc031006635ca110c2fd00d2000c69f806700d20eac2ff8d57082616cc698887d102a401485881b904420fca17ec5fb078201a402c873f0ad60d542b083490ab20d3c0c682fd1a7e353c35582f11ad60b4c1d586171ac615842fd818d0782156439f856b06aa1aac6b5873b0dcd0bf61d5806903d61ce41fd82fd1d5a089c0cd8691090a3a8406f8d8e85fb0fec02c806903d60eac2fd83c907821cfc2b583550ac2156439c873b031a1aac29c822710ba38740cd82890542121439585b105fa225c7688ec50b52494a17ec2fd01be35f229cce41020e3b3402f842b117d0fee02c806903d6000c29c83ab0ac217ec0c683c10ab21cfc2b583550d5601e42ee85ff0c4e) (ReplayFast.packedGroup 6 0x13c6e380711d52178401b81ad219642e4150815502c2113c6f89011103e208c94587970206002410840cd80b600bc01e8001039e394c06e8d8f009e371c0388ea90bc200dc0d190b9089e4cbc2d9405b80e200f400081cf031a01ec02d85f9034606a406640d580ba0842066c0cd1cbe03746cd907f1ba9033601b80cd01ba03546d1907f1bb9035601b85b310fe4a144888e29089e365c85c8dd0819b39a42d98e5b256a21fa038c071007a00bc00081cf031a3a1c727807b00b6068c0d483c3069e159c06e8d8b1b82432c04a8161005a4cb407c407180e200f401780010ac20d3c2b3818d0bf60eac02d81c1038a071c30e8ea91d4214bc2d9888522ae399c6c78dc708f645b404a92c501f24072038c00100d201c430f83ab0946187c03d816280e300f40178001039e038c729405b8e7e1cf41e19572807b00bc00081d1039e01a439f873d031a353c1e1861f075617642fc8d671a9615642b38d5709fa13846a18d4706820d241db872d075a3282017c00100d215842b383ef005e356c302803d1aae16cc43e9005224a34e40388d4b075607040e2861d0a5e016a038c00100d200bc6ab803d03a20fbc2ac8567079210ec03885f91ace13f4270872d198d01c6034802f000207441f783c9087600f40e7818d1a8e350c39f873d06820d241db83ad135e322c29585d880b74b146984059995a19dc5d8403d80d2178c017c02f04a600040e7802f1cbe018401e83ab0c3a3b6c02c882d0f2e020c0188d9b1d9241ec26c80e3266e11ec75e4059805e000401e83ab0c3a3b6c0e281c10bfe37d443485091baa4b14708403d87de018401780011d2600dc0418791200a1e4c94281cf03a2397c73b80690e7e1cf41a08349031a3b2421d8e2905d63b6476d85f90c3a00f42ec402f882e16cc000802f075618740e281c1082e18140e7887d200a37d428480591cda21a470292c51b71016620b806110fa4014442915701c6016417592f91cce37fc7628da508f645b46ef405980c2020c0198059027237da02cce0f10d23b42017c8f1005e3a6c20b860500c2016c02c8df480b720b44158797110a020c733919f0066362c74b8ded057e252202cc50900020164704805b1d3a0bac747405b8e7a1cec30e82ed0e3d01662888e8e805f105c3028001005e445444291571cce362c3cd8dc0805f105c03085b52611000e39e873b0c3a1c52000c0690002000c0178d3f00b238c402d88f11c69016e71d83c308461cfc2b583550ac215640c6805b1c8e1aac2fc8e45236a38a202dc4230bc200dc39e87390c06430429b887f1bc64a1415c81a5230a1364a7c8e4480b301a40178d3f0002076c71683ab00b238d430b80e31c72217434a405980d200bc69f800103b638b402c80e31c71016601780010006076c71680691a7e38ec20b83ef075617fc1a9834900b200c40198d7d1bc611ec12a8e450bbe224c43e90051bea0bac89285091c8e380430a82e704c24b140cc4059805e000400181db1c5a01a469f805701ba35f46d9847b217208bc29c402f80020c9c03480030c0e00bc00081db1a8601c443e8815019a0b34802887f00b2359c2ef8d5701e2353c06a8403083e10946a58d5308b6016a06acd67059a03cc6b586a10786355c94281870e7e1cf42ac87390ace063406a83ab0bb2352c27e85f5077213846af88771a16190c1e640d5859a03cc6b58d4306a60d2430b82611ac6035412083f5178503ce39e873b277d03c639d80670826183c83792dd1ad503566a1835306921cec1308d6304822fb43758bde819b06dc858823d0482353c1488d6280b31cf439c805880e3000c2d9802f00d201c46a580030c0e100c31285dd1abe116c6a984251aad01c601780f1000500be001802f102a21f40388417113101c6017881510fa1f5c94280030002033403883c901e63ae435184290ef5033606a8071827a0334038413d8e7a1ce415d85f90dc2136409e81a58bc2108c949413d9d1e03ce215889881ab01c42ee85b3080610ac22d8ecc80e3181c312405b8bf60d4c1a085590ace4cc44128501046e0692017c05f000600040ed802f0856108c20b8e5b23161a8a017c003000200bc02d80711131016e01b805a805f017c001802f01e622148ab821100e3017c00081db000600bc06a80dd10fa462c1e8823d1d3237046c58095027a45a4704807105224afc743413d9d321cfc39d84451d3903ce066882081ab181c02f86a71c9d016e2f0873d0e720aec2fc86e109b20f4c9358820805f000c00081db075600bc02d80d50c2e1dec73240d580b6394c9848e69266617ec39e873905761b8427d8de70922396a02dc3ab10fa401402d8e650c2e18547298e6d05d6396a02dc3d1047a36e406a805b1cad0356442915710fa181c06a8e671b05035680285fb25be025472d8e53224a4afc0388e0480b7037c6c18095092a394c03a80d4805f017c8c5802f00b6038c761405b800616cc00180010c0e017c8d0802f0756185402d83d1047a03cc8b480dd059a1cec43e900520de1424375813d063a067c18a8b8304da32da09ec00103b606d4962813d1add06d66bb813d92921a72079c0e31d89016e1d5861701c63a8202cc2bb29f500be02f918b00060eac1e8823d0c0e00bc43e80dd00b2185c30a805b1b8e3ad46c79169012a4c04705405b8756000c303805f2316)))) (q (q (ReplayFast.packedGroup 6 0x9fc1428945123609ac1e283c1111e3a0c3df87c3136a1e8c3d093b301d2239c05085970911077e0ef85c3836e03c44d741df8b860064a3c837106de06b40ef8309263e4e4407889f883bf51e41b780190b860dc40d6833d073a172c301832319c61a0c0ef82648c0751e41b8836f0032170c0d685cb0042180c34192af06420792301c39d0f961d742d0950c8bd31e3c2d545e387420c3437f946d291d0c6618c83b68bbf223c22184a5242d176e1c98d848993045426445d58cc24dca2ddc37f0cc61d322dac37f24390f4670f9505022a0f422a3c66d1c7d09062ca82408a7303c40db89f28a6f0064013859907024dcc33180c9296514ae9ae930d09d912262478691091114561369368878f1904247402b805600641e083c702461b24a2f4505a5224d72273c59109cb198c9c544e18d06099226fc39d04cd13261e083c729e112461c0816e88f70dec162445d85260e84a0244458a2e43e21e8c3c1078e0f3e2c884fe86070a4c181839905dd06a607883cf088a26bc0d483c307820f1c21d83d1028a13fa1e8c3c301e20f3c22289af078210ec1e882a10e82170c2ea86e108b7052c3964445836e111222bd48d251e1ec2222c17b036a03c44f98577064a0f0c010802711d61d94500806b13da11141b8891f01a6514c9d980ad1eda1ec47b88511246e05ca1e8c3cf036a03c40db89f3135e25ac2bb832506de0f44475876514021116a1e826b050e247c1fdc4ad114d0f4607883cf036e05ec4d743cf836e06d4078876b13e50f361d0940e85231dac53141a9836a27340d488e70b2e26d425981b5139a06a4473859913b2164c4de89d3079a14ec4e2806b05210f360d488e70b2616642cb89b5036a27344ec89d308861cc44de85710b5621ac3b289e1100e01ac26189c485231d944f041a981e226bc1e180190782009c0aa843b086e06a403f84a3136a031c22180af052216444ec8d9d05cb1edc3d080e68523154c0da89cd0ae20f0c1e389bd052214ec22d4291878216ac6ca8fbd10d6051426f880684830f141e0939e83b7110c2538514836b090407881b5030226ba0dac0f10522077c1e183c1036a36fc6e18dd31b9a18142f0814f036a0e240ef85a511d60d7c47583c31b860f046df81770a8e1efc6d387a30272056c6d5857f217906d62d781db036a1ce4500876713fd0a4607882e514020e2c3b389ff13f24dbc148896b13d20eac0be88ea87574b649ae42e581e2167c6e485b113ce15c42c5858d0b0e110c4ff924f11d627a439889f900d627b426188070f6234ca129c58b225509061e183c1097a10da0ecc6e10e5904f62ce853081e303c40c083fa81e30fec0ec83d10826101c12083c1078e009c078825302f604f429f88fb028a4a8c50582e5015e3efa09ec1d901e20f44209840704820f0451d8511027e4382078c0f10a12090409f8145079d03c61fd81d907a2104c20383ab01e2090420185cb0b860f0c01085d5078204f419292f1079a1cb409f90e1097e560c37082a106de0c04acf87ff255e20544339150827b09041e183c1027e051409e43fb87a203c412083c3078e0fec222845708b7271409f853088af0fc41e844458b3a0fc44e243fb81e207644e6853f0a8227144de89d300d60a444f083d38eca27621e8c3c107860f440ef903c87a30f0c0ec841f03be4132078c24102960eac0ec824101e20f321e7c1d907860f045278a3f0a8204f451643cd87820f34203841323890f361e183c1239a107c8df40f187860f041d683cd01e20bb68cb841f230503c61e181dd03ae0bb420f912322ba04fc0a290e721320b4407882ab10010bb61e183c1223247948a5813f028a436c176908e879b0f0420384132312075c09f915121c205143098511227e424a1d5c1d907860eac203841f083247e21d5c1d907860f041d591e5084a47821d5c413081a47aa17ec58b05d716742d841d983b241840efc02126a907660ec840900420f0401380d32081076612083c303be456c0ec91cb03ae46540e9912123fe0eb427282ea83bf0f0c12081df0296472a0efc3c303be448412091ff027e0514872909705db454c9228ffa85d7051484b41df87860f048f1824123fe181c2f081df239604fc87282e7a2ce454a169c409230d09061e083c304820b3eaa48415085610848f242b98b4215ba148c6c9052109061e082b904820aee20384131e6d09061e183c104810ae61e183c12a950a461e083c728bd094e5118a3b0a7a289a035c5a100d509067988227883e3d020edc3c5078e076a112c28928f5088613f869483b716bc2d6856e83ab0754798840d1e65075620c84071e79071e182954483170a0c9c741898312062c3b941bb86de567a035c3c3078e01aa0dcc0af20d506de1e183c1011e10ea0dac73b0b3e495a0d4c4b9241506962cf8dc88333139c1ea41638c0614da09ec4cd286248fa081d11f04aa05ba078c2ab007e067400585e923ca249490340d5809645ba066c4ff26b21402038c58b28ed01a630d887880b733743b28cda807b1b4439640378a621c62017c4a30d39002694185aa8003000400484032302002401780691a9e1ba4754400980b600bc00081cf007a3aa40e8807100d21cf439c80cd00123a9c2d9887f110a4a148ab81a501aa136470586e102723acc2738df08013016c017803d0002073c72980dd1b1e) (q (ReplayFast.packedGroup 6 0x94069935b018a22d447588bf11b636ec49048eb91da23440588f6891b70e241ad940891ab502447948bf871245f245ac58b1b9212ec3309366915b06044718365116a0c4c4c5838f27fa50243df89b10f46561445648b591c6005c00f802501a622d433680c7136202bc7b448b591c6005c01280c5122e02b47b4489ba156429c890446d913211b40c0889b0f26099c45a9243117d22d63c9818105f21efc3d188b4913711b444c81811136235446d88e7a8b21ec246dc2f9116b4a6445a48d593ba0bec4d4489b85f2063c0c982ef027e1eba236c8990672114c44d8383030211b412988d525b222b246ac33908a60e0c44c835b05f61e0446a839f11b6242447988d711da23dc2bd81da91b750241d58a0291ab237ca04899288db0ce422985d70052226c26b858b250e0d1c39c85d3004a16b42b7846d089922fe4e0898a91370ce422982f9031e060428388b50f6248dc44d48b5915a0bec46f935d132d22b6471935d1371226e1c181768a0f04cc2834899913225c40be88dd0302259c1c492d91b5e4ed444d489991320be494c48ab88864ca244fc6c9247922660c0896711324d6c489489b922619b44b64899871222568be8dba91271684a53488b8b9a063c2eb819305de0bd41d0871490ff0aac7f7487d8b3e4e1a43dc33905dd21d648080ad126121ce4e788698ed6297a433c6fb0dea1a9c939486185f6538a42ec65110ba4ae42a9855f250e0cf431f485d86720d1494385570c7d216639a8080908b1c343e7483f85f6226a416c68308ed038678080e11e0a03747b7482b816202bc543425f84ca0ff412f41d5859e0754ac0482185763cc240fc01b0022031a40cc29326d9200608d958a8fff0a4c18282c48fe71cc42be87a488af115c69947dd89560fc424f47db8b3204240b747d782ee12b43ef47d384e203a2343c6fb0d0e53b2109c443094e1e8441a927f01ce118424d807f0792084a3e8c3c909dd13b638687070bb1086610c94ba845314ec26185ab045213b23e7c5a10eb51f361bd874e8f53167c2c5875f0f2a4ae23cdd217111d14ae2bf81010a551e66111822d06ad02360468087005901363a785530ab61d7c92f86f08033025402680188caf0dfc75b9451250e195c2ec47958c2a4a1c31a86288f271bfc6eb479180ea45123c4c6350c2e17620b4c45324e60cec19c81690eba19fc353477f8dfe02d23bdc443094e1e5215ed5210b5508ae027822b057a4e9a3a9c051223e0fb42fb875284bb18dc04c844c8033006412e47798032540a15bc019056d1d4600c94c48e870064a6341cb8032072a39bc019264106ae00c81aa8e6b0064854472f80323582378c0191a491bbe00c8dd887fb00641fe46e980324daa33ec0190cf91b9e00c8ffc8da3006476e411980320462355c01927911a9e00c93ba8d4700649e7467380324ee2326c01920f9191600c87d28c5f00643a8462980321de22ecc0190bb100b600c802c8c4f4a342e3844c8ba3168437e875a8b9701bc5df45c3860e21d22b0c04d264903ce02583e6806f158439d856701e600da2acc73d0ab21ce42b386db0dba17dc27f454780c210548b14539a97e204229bc25b0d1111ce2de8714866305bc27f850100a217dc23983e88393006411b8233012a20fa039c019073e07e414988590662054c4a68097005a01cc0e441b586960cf4160406b99f61da464b4019836a14e40358018836f0c6c0f540f1860a4ba200cc1b50a7200643b480f1036e280200cc0190b851176320937287a7167c3ad43c387424ae213ec39d08b90906144947080430a2419181ec803305ec144818104fa0e7400c81b70c4e14e200cc0210b96006413e8399255e060419082410a8e25f425f427d84fa0f0c1ba947a878706dc1e1427d8642060429c83b706ea01ac29b40278e660e5ca21401986420e6c13e80190042009c965833d11150f161ce875c8287050c29a409381264b321e1c1810a7201ac313424185121a6c00cc019036a14e200cc241003218a43b483c4848309042e883c186ea4a9a120c019048219c43b28a19072e535c0bb402b8886485a00cc06b0482287c3148019004e00ac34683d30786055405780c707810f0e035817b12190f06120862900d6287c25983c307823f0c7dd8fcf081210dc50043d380d6287c2598019004e0f4c4f08663127a032413980b11f5500ae0358241143e12cc3148019004e19141e9862f26e635b4939890d018e26240158a37015e04047be46458c520a2434e45d180d617442e586888c5f274c3b48a688c5306dc12085a5097d0906035824109721a2c317862907a518be9b985468c5301acac186268483482c03582410c4f03c44ff876514010f4e1e98a6f0ed627821e9c76907a514de534876514c513268a0875e88bb0dd41db431986de0c62148d58f26b9077e093942e83530c4c22e406b852201ac0d480f1036e27b20d4c1df07120a44013802101a601ac1d385a50306132407881a90c4e14dc51985e9895a05dc2b9853b0bd114de1c087810a6d189e2d289eb2af627fc1c08781095a12fc82b46258b560f4641a88708523189414893730cc60e043c085990032009c064816f02260f42148c29103bd13861d184e08c4b077c1d3877c8c2719c424c460fa4fe180e43885aa891317a444743c587860f040788437135d077e25681df0512) (ReplayFast.packedGroup 6 0xa431c88d1030623f41ba92cb1d06235a31cc3651a65182e0c9818d25ed00a601489050302273a0adc15b11e100ee05893a0805324140c7819300520ce41bd803b05f2182c17882ef120a17342eb813f02661c542cf92b904a61a3c719460b93420bec4bf403b80520d64482935b0672182c1c483af101e48dc01d827f0c72167c95c868f04a518e653294d912b100ee482935b0075182e139893080534d6c0148905007500a62c592870d221ce448283a726b61d3c484925f0f0217342e2801f0bae00a436f82eb04a616c42ae929f0c161ebc09f888b04fe0e92305c5c5002e052c0a3843d123500a62c592870d221e0448285cd002e007c0148025106e54cc31c814b0c164a340ea89f48c73064c0c68639058124262b1894d0d2216c2482d36f08d9240605088f78fbe223a3fdc0db14a11c469c485b081b723dc06d871112020c6c2e285d70db626bc4b68905145225fc532883f114a2682388c8f71212036c4808a5f0b8a175c36d859d002e064c4828dc914ca25fc38889a1051a0bec3fd8a290b0e46e417584bd07d1242647b8a5f01b623dc4c983770b3a24043b38dc914ca24c4508887d0c964f8c4ac48f7831e036c236831f0a0e06347f888f71212243e37e872a921324044028909127229aa484c35f0e661d9c51789a5126a36bc13f87a32462257440887f091ef063c82848d584721a44118415b815a431206dc0db02b6167c480835f07123724a048a10879b512480540db82b6069406d890111ee0d1c19c887d0b3e0e2423683cd0b0a1cec1af85d30b9a171400b8191003e064c0c68025253e1134484831f1fe20b0c16083ed0d6603ec0a2924b08721eec45d87470c8208e448788d4921311b401485d7031a16bc7f8941691ef056c2cf887d257211b418f85c5002e06940c68ff107da0e241e6890106be17340c79051100a243c347872d222e1acc46ac90911ee2352484c92912a2252c50348d591aa280a47bc01f0b9a4a7ca0489e311ee14f425591f691bf130c29543cd879a11b452f43cd9486056c480818f0712237c48487b1246e40cc0ba89a5024a0f344cb4909a76a285246fc1a502b51ece344869282b71ecc17c890912020d7c0c7819302b626d446f8389123e286c69987b1246e223c0ba94df12c124e60c790510f5e469449c807f04d650ea4dac90112121ecc3b3815b831a11b47f882f9031e064c5358a2f071615fc46f815b06720ddc1778935024a05d44d4c7bf0f464eba0adc38b08da0d7c0c9818d058203ec96c815a91bf0be42e685d70e3e1caa3d9c909120211b418f8193031a0e2446f87670f6626d409281752b0e1efc07d87a305820ddc80589388f670634236831f11be1d9c5238389032626a409387b32b0e0ddca0c49b5831a11b418f8767031e064c97990c30672258416080fb2892492a46fc38908da0d7c52188df024a26d409389a4936b06347f88a2f0afe0c7c0c7819325e6430c19c895d058203eca24815a91bf11b418f8175246e203c46f83ae8f6729ac4d48939070a1ecc8054993832606344c9490994ca24163b38a5e920324140c789010ed61d9c47e890908da167c43e831f1b92235c47682710e5a1acc828894b11a126c619391a4935f051cac54997831e064c0c6830525e60ce44c9c2c10236506a4c5c18f03260e84a5748f38f62380a43ac595291520168d2832700751c6e3b289d484171dac3b48a6a8077469418d803b139e005c01288f3018a46944c581470282253417c85cd031e175c0c68931134225fc43a890106ba09cc1c28805051a360c7c68f991ef236047c38deb10220b64080877314221e8c7d98a290416163c9d9871b099a3ec4525859d090213fa479d1a502fa051c01d88f31c3e260a434c869149523ce2e280170bae009436d83810b3223cc0b7498b861e46924c4c4ad0b55260e4398a4a892316746e441e38b32124201dc98300760ce40c9818d062a0b040a281e29307260c19191a4930724c401d839d07320e6c1c1897f14ca26844ac8733051a52fc3df94d892e3292c4b88a5e876b12e4875403b83020ed401d873b130625c4525498380760ed439c8a5e92e31d9453243b5864600ec1a083b6807746940c8801f03260ed41ab814f290a00ea4b6ca5f12fe1ae4514494d802e007c012814f018a00ea48dc3e909fd11b6193846d0c7305143d7446d830211b431c89d511be1ebc1c4807f011e4fa44fd46398c72237e13591a48c73246c1b3863902fa238c46f89dd072e25342a9855f0b5a05dca0487bf13621e8c69b900b0142245c4b5c6650919259e37582de929b3724a0489b091bf238c00b818d004a167c9c38dc9066a031c4d880af1ec63d7c1558f688c73246c31c836711be1d9c4a2c17d1211237e1c4879311be0bec92d48df82fa237a31cc38902aa246c00b8025123e031c96c900b1b3a4d744908a030b0e18e43b38a1b0b3e1e4c9c385b113260cd434882fb204118e60c68638923f16246e484bb0abe167c48f848d127b028496c8d36923f19943b38177258224e248dc46d130605f40c088dd12ce243469b900b1b3a0284489896d122316243328dc909764d9a486c38925b123ee14687fa91ef0fc4503446d82fa11b2479c781019123c646880b111d923ae25b85b0915b12f42d84899802e0094062866d01b511b644c846d064e22b41c48017003e))) (q (ReplayFast.packedGroup 6 0x15fc477495d92ba12da4b0c6610d25254e25b895312bb0e5c1dd83bd02ee1f0c93f84a10cc219c43494953896e25142c58a0514261b244a6872c928b4b343e1927f126b0eec1de84a7093524c624d88410f8e4b32495d32708c1245e1df83bd0aa21f1c0ba44b7925624d40be89310b3e0e2439883bf077a245c2b885850b0216c425b88ee926324ac0be893507121d9c39883bf077a24c44854935926a15f439883bf077a0604456894513be167c40387b11b3a23ac4d94945877e0ef41cb87f3280524d649a8181137524d62c38935097a16c42cf89418302277a49ac3970e620efc1de88ad1263161448b492b877e0ef4495859f14da1ccc1cb817d030216b448389d702ee0d7c3df94090f461e9450b857f0d7628c2495c17d0302241c4eb838906be502450b88eb8b1223aa490c35f2811247e1df83bd122f15443e381769213112408c48e3a552202246bc3bf0776214e093851b10a61f1c81948ad82fa0604472480ba1fa202a43cc36f20d921a61428867834607b242cd25310b21dac3b48d2290b3494c65a8765196d11ee149847a902709ec2e98694900b0dc411247fb877a0efc3d247a987ae163c08a8d4d2266134405c808d087d1e5622181770f7e1f0c41987a124fe1184073840b09351e2e66785411a010b0e16192f28f132c743b48b0c8ef330d468286b91a391d46332927a8e8702c40f8826f0f1623f239ac5130a1e434a38dc00d18250ac61a19260833b434c86c850f21a905a6158816882e31a848d8416982e20672002c00502d11bc600288d68ddf00144334019800a0062374c00510b10236002808c8dcf00143c444ed800a13b2368c0050f29195e00286568d5700143d44073800a01ca0e4c005039101a600280688d4f00143bc432f800a0cba15bc005056d1a8e00287508cfb00143a14673800a24220e5c005039506ae00281aa8c8b001439a462f800a204a314c0050de1176600286ee8baf001437445d3800a19f22e6c0050dcd171600286d08233001408c4335800a1aaa18ec0050d4d09a600286a28417001433941b3800a21e20c9c0050c890646002862e831b00143144165800a1762016c00500590556031924681d70cec3a486b081b7110c9f640d1823603161da856514b9005e2ce929e800b034406d8181002e20141b8954d0c8200140c980c512e1036e00b880502ca260c18e89ce81a3005c4d8402586b60cd200fc0b327c2380a00bc18d003e00940688281002e03ac3b380db02aa25120c6c01f004a034413d8281122e27740c689c911c6063e473900a831b0344140801f002e082a00fc01f01a10096068818d003f06440c78683074609a400f802501a50636068801705022754105818d01d5034614280d0831b05f43fd40eb8416524a068c289002e09ac07589d512ba24d4a8e81f103660c744c1891f134a260c528895d13aa0e1c2e985cd0b8a063c2eb818d01a20c9c44781e90f8a01fc3f88d850b52373a0d9c95d14d606cc38d40eb802e09ac075820b14b221a418e891713ba21ce0f881b329b121a64a0876712c103ae00b80eb12821dac18e895281d7005c13580ea88db161c456431d82fa036a075c393031e06340bb87c30f8a1e8418e846d10e612b4193937501d511b6398892b13920dac3f88869123e267218ec39302ee1efc3d187c50b3e0c7449881f120164b8433892b9074211b4471c17d11c511b61b587310fe2268218ec59f072605dc3e187a1031e0634236831d03d201fc83b80eb094625fc33892e103e23724490497f8b3e174c2e286931b9219ba38dd4d912b9082e105871b13b925e60d1909492db34cc9d98b6492b333f46998b068c6b1a6c31a869c809307ac02481e492a30a649c646bb8abe157456b86bb14b925362d881472025252e364872288df160422185508133026423782568907053c2d084cd0906394249cc27b24b924a61c0955890cf1b8c18986ff0cf619fc15b872682d3219c364816882d705ac80441cb860e072a076c4ad01d90ed62c783b48f3300043cc41998082066215dc415057524161438904923f1bfc4c542eb8b0e0baa283c3130a0d227e2c8889e92270dc4a11482d874620b239bc587237111d61a2873684bb11d412e418788663e420afc36902bd045e0c3811690271ce4a0347f190261fc2197c73929f90b8e1cf82e2843b0cbc10e49098c3a49b2195c32b1321072e1cf81ca8f070cac3c1490586fe509247ec36b2145092e1ca824a83570c1c0d542dd871a0b72478c395248123b61cc946e842f0c7c10b48dd8626295a39bc3530e6d235e2d084ed0ebd234614d86b0913307e4751488b84de23da3d7c1150409182e14c812b218505961bf8164832706440c9873b073a0d5a1d9c3a306ad0cd61c4912d20650ace372886084730bec14682b282cb198caa6415b815e23da00bc017018b0dfc0c8818d0cc608e49b98898805309c447b4017802e009401480c5019205943c04105828e13fa076c26f2aa500a6014810503060e043c080ec820b560c076c739100a03b40ad83750766497c2ad938b0d220a0419a810482b703b4014818303c6051c3d740ed828a20140a5807f04d600a430581e302b6222c07688d1141a12d404789e291a312cc258808f13dd222e0ad80290f3e1e8c468888b12f2244c9d988dc91a3283447689210af255fa445c79f0f46) (q (ReplayFast.packedGroup 6 0x2124405851a915b0cd4380872a901706e40bd89cb115a202c1c088d2901706e40bd89cb0e660ee41df83bd144a1d9c5298e1f0d6617544e9880a91a706e42298a4c915b1d9c5294849909222b428d884911ca234c5308a67070216844858a2b0ae61e0450993730ca2196c276875b0ce223ba485c51b26e6387c3288193120f19fc42248d388ba146c42488e5148a146c1c0845d095a238c2ba88d291cb22b43b5817b13a122b60dc8a4c9093146c22e81b9109222b44728903120e28e426f89ca920f1cc42bb83bf077a12b48fd4903948a137c4eb48e591ca291447cc3bb077a17441c4867109424b1c0bb48f587760ef42e886710ff620f425048ef894a183a472c76b06c206e451c800d0b4225ec1c488a5270e267c4aa82fb11c309c492d48d987760ef424c48ad88ba146c4248a6d0372296c0bd876b13bd18ae315888e909321249b988ad0cc22872469c781141122b642488ad0baa2822456c38108a6387c9b988ad0f020952456c6bd0be20ee41dd85d10dce478a424c44f03720ee41df83bd26e64eb470f83350c82274c35988ad09d2212441a845f094a28e44378a5a915b288451a886f8cfe174228dc45d037223fc47c851b11ca1dac3b489071216240c2d0938704ce236419c878111de195e25289ce8a37117447c851b1216137c481451b837223fc1dc83bf077a1ccc3b28903120e534c1ba958311ea54e447784a50a3613a435985bb0e9a234c32080b12651146e0dc91c911fd12de1dd83bd0935117622e865711ca12dc28d890b0e66240c4ea89930ff60c9409281270dca1efc470839905e60ceca478281111e236228dc45d0cae239425b81b911fe0efc1dd851b0dca14644c988510e6221bc48385ab2b0622b228dc45d0cae23941ce84b7037223fc28d875c8caf06e422e88ff0ed6235c48388e10ed2242c48186e30dfe19c433f86832272236432b851511a5146e33884ad0c1d12de22e81b911fe15cc47a857511de15dc4839585120511760dc84b70a36250422e89d3275a293222ec1b9141e1174947893488bb16641dc83bd1062210c4c189ad08ba119a4c1c1b907720efc07d811509d628924a0c4b7128205ec4ee89b2928312dc28d84b30aea189408a825507720efc1de85ab1d1a4a5a312c57507720ef431281e28a37146c0bd894113b21cc43b589b309660efc1de91fa9283250428d89d90372283c0dc89e3001a26b42c9898293c71cc41dc83bf077a202441a89e1894e11824d6c1b9014202c40b7837d1259250628d817b022604544c18115022626b228dc1b907720efc50b8a53096615d428d80fb022a4c2c518451b8372294c2ba84b307720efc1dd83bd13c216ac435886d109a20cc28c851b08c21b94058893706fa05bc2c98a311282049c4d349e18372294c2ba84b307720ef431249d9837215dc2c08a0e93a706e44e98a250af6283a4e9c5730aea28124c1c1b9144a260c4bd49ad8ed6276225bc5d513a612dc4f083bd077e15dc39887a510da05ec3b585ab094612d43d489ac93c305ec4e989d713bb0e242568944896f274c25b8a3111ae269c2b989410dca264c3998a6d0dfe29824a0c57312820ccc4c489ab935621aa4a0c57307720efc1de8807108613a43598a6106261ca225bc7310aee25044c98125024e1b9425b876b02f627664dd898312d112de1de83bf0e6215dc2a887c702f61dac4c6888f096d274e0dc8a53037205ec4e58767149a296c006897b130628943d786ef125a267c4e6c2730049260e39883b9077e0ef42be86b91015250e1dc83bf077a15cc4c149298d6654ba307c3bb077a183c24c491f8ed61da453647538ece272a12ac3810b321d4c0f1805504aa0fb42f9892888f70c1c23d46258142189423048ad894a23ba0dcc181037112de0788942837306e425b88ad0afe274c47144b78372060448f89df096e26b425589cf10fa250a4c9c3bf0776264a48fc91f037222b248fc1810e6606e425b89ad13a226ec48f89cd1365247e0dc891f2b0a275a48fc3970e66247a4e6c4b113992756399894093a706e425b84ab1359273e1c9894491c70efc1dd83bd128a0ccc47149cd8b0624ae1dc83bf077a02bc49549c985b2221a4e2d24b0b0a45324a0c3bf077625024e0d575228926f62ce917e9373046401683e309fd26c635e85d291d301448b741b9896e06e44da89f6837312dc0dc8589097606946e4855f11d21984ac29475136222d2474c4b7071226d44fe937f02fa23a448fc585123d06e625b81b913ca26d6255895c9363554424349af87f245142de801107d106e60be81b893430fa439b41b9896e06e24c8c3f9118626420dcc389134206e447446c98b0e16c42ae86c924e6564c7898500934b0f9c1f2801123bd26862588944933b1e944cbc7bf2599264e3fd933e932319fc1e9498b8b7e11324c1d2ed09d51aae1a3833f0d5525fe2c585b092e31e8c99c41b9894e06e24a9c6410d2525063fd884f0a3524c641a8466896f12f425b893112a6094c4a04953896e254c12984a312bb0e244a241b987720ef49da8583037125161dd83bd1289254e1c48953126212dc0bb87bf0f861e8c93f8935143a37243c08661116a157c1c0837b26fa02844858987203228d24a9c3bb077a128c4a2d2b702ed24c61dd83bd128a128c4984945928a0e5c399895312ba05dc3df87fb02fa) (ReplayFast.packedGroup 6 0x210c3d883b912864d7427480fb12d21acc23d45b988ba06e42bc83bd077e201c3d885b908ba06e42bc8837113e25a407d8f648b7326ec9ae891f12d112de48e845e801311740dc8579077e0eec0048518849b12dc47f824d06661cc4358850909be240c00288f9137509363588755096e23fc398876f118e2274126845d13864ff452287bf29a601343d187fa849b06e42dc88d720661e1c2d487c3139e49fc12688d8922b12a42d548ff88ba06e42bc83bd077e15443e393fc8f0f0efc1dd8786896f1dfc25b47fb94424d744ba44b788ba1ac447f836d0e6206e42bc83bf077a263426f899b100e1fec3d8883d02ba028448a89290b5212da494c45d037215e41de83bf09be266c403886b132616ac37284a3094a12a4acd8995131e157c56b491588ba06e42bc83bd077e1cc4403886b133214ec4c448ff837223fc4c689a709be534c026899b1332259429d851a91ff0eec1de86ff0dc619c44278d2912be26b4447484f8dfe3b042ae829b22721b8c33f867b063a51cc0b2429b85364b6a358c38903721da422e876b0af21ac447f884f122a247c4da8986923f50746b686cb063e0c743808726922b1ac442781b90ed61da447f88f984ce0ce437e845d037215e4026878111f24d743da884729921d4a47cc1b912de12944a2484f837223e448f46b183721dac49686b1123e28c4522853b0a36261496b88d7134d1ac649681b90ed2119c42786b10b522512358c04d125224fc28d89150d6216d249fc9270b6a154c76088d7133124a6510851b12e9213e0268955138a253c4ba804d0d62213c694893f11ae07c4136896527d64b82427c45d037215e41dc83bf07761b9437a86fb0a320c7442789290e951ac62a98ec111ae2592026c73927b235b41bd86cb0aaa154c32d8651009a18a41a186b10eb619fc18e494f938a1174510894f12e61ec49ec8e030b2a28124e2c9c527ea25ca4e2c1b90a764fd44ba495588ba06e42bc8955144226d69ae87b5108e1d4c4bdc6b329c1255622e835f0372255429d877f133254244bd499fa46e40ca4bdc1b9276611724aac1b908ba15e428d894f0f6221ac0ae8e030b56028450284a30f0251d43308339067a255c7bf86290ebd253e1df83bb246e213428c86e51a52223c4a7451b837211749ae81010f6a211c28d4467837211741df8a35149214ec4bd893b08ce28742ca866127b225543a5497b88ba0efc2dd93d712ab1acc295898688cf11740dc857907720ef40598e030f6e1ed441a884708ce146c32081011ada261a496c1b90ed21dac22e857907720ef44aa8a6d0b2249ccac285b50c82287449d80b3125a380a4aac00503721dac52286ef134e24c44c282b3037234a44af88d70b52273a498c31f007924b649887b691ff23e451a8a6d24e6252c32d865111c71c0437b8164837306e452689551396238c52d873308ba0ee41df83bd0ece294c47f8a0f0b06201c3d888311086267c4bd8d6d27ae190449680b308cd267e22e85830372267c49685b50b76164435987531449267e22e858303720ee41de80b3208e119c512864124e523fe0dc88e314b625544e5876714a62934399845d077e0ef4ac285950cc228949ec874b0afe25ec359880711fd267622e83bf077a27124aac1b908ba25542c2858314a6560c507495583720ef41df88e314b61ccc4ce48ff90861d4a471c1b911c6289447f8a3908ba2934006897b2a161dfc4cf48e38372238c52980051499212e3a9884b0f764d7247fc8ff0b4206e43af87cf06720e741d189cb12aa274c33d89b493a706e44718a530e9e1654507874d08ba06e44718a530c82007c2dd892c936b06e44da8a2508ba23fc2d0875f073a272c452899f0f9e238c52986b3107e25ec33f820a936b06e447f85a10ebe0d1c19c87cf11c6294c2668591278e19fc35349178c6e4a1a47fc1b90dfa293247ac67b10b9238e0dc88e313960e2422e85850e620efc1de87a5122e1efc4478955149a0e8c0dc82671472049c9b8899e91c711742c2873103720efc1de8a4d09be28e43d288fe8ea711741dc83bf020213ba22ec45d037229340dc845d11c61d4c52d48e3877a0efc0dc845d11c628944da8a5311ea28e43f988ff8f7e1dfc4ee48f5837211744718a25136a294c2be87310ea623d452d4753837211744da8a530ea606e422e817b11fd26d622e81b911fe17540dc845d11c6289447f83b9077e0eec1de8a0f13a609544ec8a3913aa296c70f9373136a1af43639237100e3a1437386e313bb40cc4cf49d5837211744718a2513a6283c47f89d51369276647189d308ba06e45078a2511fe26d44ea8a5b10de0cd24eac3bf077a1ccc40349b5a6e6190470f86b307720efc1de88311086119c27780a101f6078a4a0c08b0fca021401648e388ba06e44a08a5311c611740dc88ff02f6272c4da87a913e1238e0dc8a0f13b2129c47149ada58e12824c1c1fd03f63c7a4a0c1b908ba4eb447f445d9282169c22e494188ba24d62d488e28f0f049c81987870a3d242e39586a3100523961eb88a28fb70e040f187db022200b205fc0b9017e00b2469c67b0c51212651e853b14551ea625c87a89017270c29d89ba88bb2124405876508b918962c9923c8a370ee41df857309d51176405851b08ba234c0bd89c313ae27442ea88ad1366051c259862491a7202c3b488489017)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x329a053c0a70fce228c688832112de2f7c44e817b15ed25ce3d193b292df0dc4143943d1095228e19288a317ba24dc5b9817b079a2bd24b2c28d004d24de1b88665050e05ec1db943d15ea0d1468a8237126e5362451c3250aee1d94451896512de0fec58a496f895a0c941c9888f1b0a1efc03f87a3249603ec0a68325051252a44b4c8a90e5525964b28325114605ec53f8393111e07c43e184ad0fde51146c2490186d607c4a5c48a386e219941438935287a0edc6698be3068a12d448082368fcf32a45d88ca7111e1f0c3f787bf0fc61e8c1c980a70e62228c5a4836b03e24ecc1248773159619c414585970d621b8c623828d180e044c18f83790fcd228e5d88ca7111e48dc43583930aee029c2568d850b5601fc0c18ca70f5e3a7ca0f8c9d0a82321c39688a3211653ba34bc327050a52aa12cd2912765029e053825902f61a5c5ee8ceb15ea0e4c414c36d28111a5e67684b317be056c57b454397be2dd47418cec84b30c940bd82590a862f746758af516e623bc9ef88fc8a8702ac25688f712522a5212cc371050e50f412c8bdd19d62bd468a84c78d2e367212cc2590eca33c212cc4b30eca256c57d40ab815602c40578a7e81572d7c0568ae2814f1cc465389bf1762324c2bb84b3111e0e4c47b87c3246e1f1c6c280070156029c93f886b0b56110ca46846f093619d420a8df5104e20a412c9085098e150a4b2c17b1529258e17c872a92bf02bc4aec4a70fbd256e057892892ab1cf47f047c9894e1e52007c00f0f9110063b38b788013002420040ff801203fa08bc009022d003e004800e90ef002443b425980120962376c0090dd920364068a7e929f4ed43db87a1015e09c495949458ece2bea4a1c4bd225524fe3b38cf092774b345bc493792e21efa49ac2870c5524ce19d8de0925b4ff463a43bd86e20ef2495c57d0d7252ea47ec26f03e223f2494d22d1a6d249e96689239dc2039a3efc7df259924761378872923310dc30d9116913309ec44c4903870a2e8247fc38717c51fee3fd86b091f3030c75d48efa01636745af48d989720f5c34d8681222d235e36e91b2913b03b45ba484b8eca3462424c67112a5211ea2d861d037a1c7a405c28706311fee1d1868304f6499c6948ca90c3a1bd42eb88b88f6b12cc2d5475384e6546a358c7650ed632b2334ccab0ccf1da468d465795f22f840768b768c571994401460f8eca345a304c59909c916e637d83d2847f1efc3e087730ffa08fa28dc4a50886223c33b921689d31a0c69486fb0dea12de134877688f70c7c8ac42658ba6099222ec1f907461a0c13d8d2924ce513c356861d0bae24e21dfc3a325410ef6143948e87770c1c09293168773168419c833f25724f1c378424d8b4213342c887390e964a1c3698339067e1bc49e292b8837317dc1f2400988ba06e42bc83bd077e093423d8a670e66201c42186b10f7600241dd958314260ee4701893309ca16ec2c886b3145613a42d4892a88f7146c338800907760dd423d824d08ba06e42bc839d0f0219fc33d8a13096e1bc442488ee8a370eec004824d03721174ac1851b0f96154c272938b0c82284c73089328a37093453386b10f7600241dd9583049a284c22e8e0327e624ca1ddc51b03720024126845d0af20eec33d87cb078a168437285b90e6228f449a89928b73093453043bb837212b41dd851b849a298412681b90eca299a1ddc1b908f60024126845d0af20efc1dd83bd073a1bc453087311012154451e927f0f8e126433890330dd2268a25bc3750d4d11ee0dc847b0b5216fc2de8009049a11742bc83b9077a146c1ba86a7145616e430486410cd2199c49984b7142516e622e81b90af21acc105884b1301146e0dc847b0b5216fc2de8009049a11742bc83bf07760ef453087310eca26744048a6701f649fc24c86710f960f142ae85530b42212427f81b30a0111ee126845d037215e41df83bd0b7211ec530873123f511ee2df85bd00120dd423d86a704160934515851b130116e625681b888f7196c3044009849a00244e844678b22064c3a54009837200242d4895c801306e412684670ed2299c22e857908f6183c33892b90eba16843728009147911ee12681b908ce1da4533876b14c211741df84a50952284c4fb878110ea198419e837b0d663dfc4c0852b14560ed40c9855f0cfe4ae2233c24d03720ce4233876b0ed2298453387810746284c32b895a88cf2744126c24d08f6119c2dc8a6d0e6211740dc8579077e0ef4192862b12764534805462b88ba06e42bc83bf077a244c31589628b73119c0dc847b08ba0efc1de876527861ac43df87bb064a4ecc49b8913111e257a233c47b29a609342dc87bb0d621ed442384670ea6247c4c34753946a11740dc85790ea61e1e35995888d6311740dc8579077e0ef439985508b7311eca69845d0b72560c5028e03124e4f5c31c89728b73093422e935d0b72261c6b693d90b2a28747018663127516e622e81b90af21ccc9ae847b29a6560c2dc85a9138a24ac48f896e8b73560c22e81b90af20ef41df8733100e210c9e1886d077216ac27486b30b7616e49d789228b7312cc0dc447b849a1ac422e81b90af20efc1de89df0e661d9440389d70f6216e44e187871376202c23d89930dd626323c3c45d0b2256142da89b31c06246223dc45d037215e41de83bf100e) (q (ReplayFast.packedGroup 6 0x1d4c845872d0e561b3c2e685d30d3612ec337819b04021c7c1cf937a8ea70c9c845872d108e1caa23dc61d0e3d0fee3a983fa8377029c0c081bb014e017c135847b10fa05f44a2824b07120d843b3940919e11ac60df80852951178e193949688f7029c0dd887d195a0e5c966817d0f7e2b2c3d1836d281234dc64980a1122106ee02f81bb195209c45ef41bb80be09ac053847b03760c9c39586e50ece56745d8447b864e1cb4395908b0f261bec0c785d7056e19ec34a41bb995a09c45f1418f864e1cac757872d2116525485640a78d623444358805f04d6029c23d85e316e605ec57a81bb031e3452358c05f014e11ec2f1817b0d62212c3418af716ea4ecc3d8923706424ff46bf81bd18e11ac602f80a708f6178c0bd826b064a51f419d876503762bec5bc93b30f6248dc3de892c83771a0c0dd869a8bc7178c5b9826f17b9178e190826b02f61ac43b287d3162a2f8c5ef93b30f6248dc0b993fd024a178c5d047d384d609bc447889d16f21efc9c787a3067a0dbc477924b16523dfc0808b690e56515c31446b194fe09bc54a447b814e017c1b8847b0d622bd43e9897517b91f4e1b8826b064250f468a94d9001a1efc61787a30c7224dc67546b1814e0dc44b7805f014e0dc423d876504d60c84950943d17c62bec44787bf0f46367469b949d19e111ee0bd80a78306017c053847b0fce329c3e986b08fcf09cc3b58b728fa71a0c1358b491a5232a437d86ff0dea311c34a93fd04d21efc64988330b3511ee053814f03f20df43e987e70ece345439d83a308f51f9e3b587d285d30ba435694368fa71f9c053c05f0ea60fec02f80a700be09ac65386b119520c9c395908b0efe1bec85685d70346234c34a43fb962a09c45a440a784e21dac5ee405f814e0604053805900be2ddc1fd8d1b02fa2be4056895f19de4b343df87c30fbe1e8c3d084ab1b5e03946688d0300fe23921fdc0590ff6029e02c805f1a26029c1fd4657a59a346a1fdcaf90af20fec5bb40a782f601646898cab0cce016402f8b77014e195c57c8685921a4eca32bc3891a52345c37f86fb0dea31cc0bb87d7246e02c44078cef1b7609a417d8685186618a408992bc814f016402f865700b2017c5bb8be103e20e1c741888f19de1efc3e192371a2e165c3f187ef101e09246dd86710dc631cc17d8c3302260de40b780a100524e84251895280bf029c0c080a700b232ac4818d1b00be2f8413d817d15f2257c677824b8976199434e405f9a360e2c52094d90f7e1f0c91b87a30f421fbc407817d15f20d7c9da83af19de12ec3328dc912ae0284ace87d3272a092c0728157095607cc02f889701fa00cc004490380b2029c3fdc17d15f21fec0d28cee8ff70164655835f10fa2f841c39408814f016468980a706e21fec47fd47d077e183c68d48f786ca05723fdc0a7050e0dc402c8d1317c21fec68d860f064a05ec1db8af9068a056c6778665126a08dc66880a1096a23da0adc4b302b51fee0538669850e0dc4a3c40a780b2344c655866700b232ac05384e1871205dc3df87a309c22be49da8cef0cca22e2270c3a30e7607e40a7837d08f711741ab40a780b2344c6558be1070e19a444787bf246e1e8c40780a719de199423d8af90af20d7caa783af0142345c3b68c3326ba0bec68186ef18e511ee02c8d1319562f8433480a719de223c91b880f070e507c619835b075e11ec68b40a7911e48dc40787bf0f460e1c25993b500522be40508d17014e30cc1ad83af08f70bec3bf8c72814f0df4089831f08f605bc39685570d821cac37d86290bae19ec81a4059814e0604053805910fa13843fd87671b9212ec1c4817d12062bea3fdc76719e205f457d84e9921a4ed2270ccad09c216246e484bb072e157c0be817715961efc3d1900b1a6e2d24050896a89c30e5c649817d10522b2a02cc0a700b2138427488ff0ff612ec6e48767120705dc3df87a31a6e402c0508b79101b19944ab47fb8ff624fa274c361071213a40d2880d129e33b2274c38906c21e4c0d2880d09d2161c498912b094624a40578c5f183a44b4447480da8122f2a274c38906c21fec670888f0f7e48dc3d1880f11de4d741d78c1d05f23aba270c059014e13840be894489c3029c270817d15ed13861b0879302fa06942748abb152a2b8c406888f246e203c1d782f905f63abc55440599206029c2708acb06da32b45d8805908ae324c6e484bb29b221cc3df8b490f46199469b89858142255a481c0a7034a13845658c930ff7129c4ad44e182fa029e27083a7014d138627080a70ff6240c0068c2f07120d8468886830dc605dc8968c6e8ff71dac3fd498184fe25049ea44e1814e13845ee8361001a30bc3b38d151a220e1c4479237101e0ebc17d877f18dd240e3b38d1491ff0e2c47f44e9870e240a270c76b014f029c3fd84e113022dcc0bd8af5201602b43d887b7246e1e8468892cd01d2345427484a719d52606270837112eb51f468844e192ea05ec25684e115ee554c5ba44e18eca13842748afb24aa2de2270c281019602ac7d581bb12522bea0ddc28128fa0cf40dd832526ae13844c080d32b12004c9d3931e930313a425f497586e225bea3e83bf10951fee6548ca7014e1fec35888a39a521a0c37d86f504d208823fdcca7014e324c3f38b4901621ac469486ff0fae0e3c62347e78ff6) (ReplayFast.packedGroup 6 0xd6c89649d78142190449c49d595a632e4a9e8d3693a74ff462749d1a50236721e5cc4518860f2c62049cf8b424e1a4e5c6650d292716142869c83fb07f47bf49c386ee416a4dfc81f046d01e6266852f00f245fa4ddc6fd0e45245e22184a5093518be48b862e936b168476049b38aee15e456849a3899a168437e889313461f3a4d6c5790ae62b224d3c533134714bc0988f1a933b3294607935d15a5266e61f8d0f26ba2c1a11ad331046926669469507029926566428ac526ba30024c9c6e10e45263e64b80af159d26360279086930f326c607863915a50f7e1ef843a91f70bec47d497598322b7c0808cca917322e405d802c92df0c6c75543b38e7607e41d9489786fa00b40dd889692bf0df40dd864d112f04440b740f58dfa24bc07a888d82821caa23bc19f19c503d637e85a10e760df40a789110a66087c44b84d309aa06ec0b78111005a193404f888d01ae11dc1ab825b0a0e03d24a9c6dd2a2a24dc25c905e929f0d0c9cc4945911e24fe9fe8b9a9277067c1429234926f302c65a86b9194124b697891810a0d05b6149830702d91c9e3938e50912f0df4089810b112d24462aa92e2920718fc0b24625a782431c3124727a6b24932335c21f0e4e44c4332848e8cb319ac32c8164917322e401648ff9132035a477c6890d29234e2698532917319348944047808e078a078c13301e1229e22193fd0936313c1f792f0913b12cc01441a18262068244bc16f037702dc0dd485d8cc624e23edc09f0fb51e2e2b9878a909725e42e945cf889a173c2e38716908f0a1434a47fb83f209ec118478b8aea33a23b0c4cd0b1e35c20d0c12d0059062e326835682db0df49d540c7850e51c2053c18b00be05ac27285910aae154c2aa82870cc60aa433680a706ea1ce4a3892a1068a08cc11b819f0342207c063802302da04dc57b832119da1d840a6808f0f151d8625987610b55062e02f85bb02d60dd41de86bd03164fcc9fd92708fd30e3c3e9c36528111d8643687a30c7230c2154c17b02d5097612e82a88d0b1b9469443b187620c549a044538c8a34a2115c68b204d0656314867f078905ae02f819526b6114c33084bb0baa1e041bd816b045622d40d2958d01420f5c57b868515ee346496687bf0f4636bc680468592762ca45b487bf0f4640621fdc1bd061e5282115c05f032a162c22986610e9612ec9ad88b52b1a01442fb92ef0d8608ac13583fb0ba61a62115c05f032a114c45a80a1034a05ac11586852706333a342d35f0f3908ae6568c87072e4ffa0b5c78106f6162c330874b09764d6ca3a95850d7a22d4ac6822b02d6014497786930ba60c9c04781e912d20532229c05f032a4d6c22987610d0a1fa4139838916be248453f46858ec2017c0ca935b08a602ac3fd83890d0a1f4c1ae884715c605dc3df92370f46203c6d783af19c20be494c8cec908f4d6c055895c8ff7324c4ae8cac8fd3324c5a48acb012632b23b0c05f032a4d6c22980ab019621f41fd80d71ece094c9ad858b006a1a443b092868fa725745af468599e22de405884a71a5d1196058895c88a705f40ca423986fe114a0cac239194e017c0068c2f032a0e240bb87bf0f4634442ea958515ea4d7467f41958472329c02f8ceb032a13a457a41959a221a145ee940b16e602c413993ad066a4dcc67f86410af6119441c87e903291a162538271070e502c5b98657816234ba10dc6630b76514435e8812832b086c0ca825984fe070419381e48473017c11c866d0f02175419c8359067a0dec32b87d30ed209643f38afb0d0a2de23fcc2730fad09669218b7504b22bda3e9cacb169215e49d984ad0f62229c91b826b259a4ff46568c470d064dea32bc3fb0ff20e240bb87690f7e48dc3e986570f46203c9d983af15f62aa417d884f15751fe65658b4901da2ec211cc23903051f9e341885d270e154c69486fb0dea100418e94728fa72bdc44e8bde8ebb5144314471f815e48ac9da460f8f62150e94794bc8473017c2cc93730b6a196c328860f0ed208e42a182730e3e33c41c486668e3f09cc6948629071233b4333c0b10fad150e5bc8b750c5234a211cc4ad0b3216d41fd83890a8648e432b82391a5e02c46784239a472387c359884f02ee34bc3df80a101621fe40f18c1d18be03ec11c465787122de458a8b29109e223c1ad912d1671118e2ba8541079616ac1e884628c1f017c9b986510cb619042cc85b519262d240588e4d106248dc94792cd27fa52346568c470ce21ba2270d377076a0314aba8908880318a4a76420184d61a520ddc0bd005900260038008814f15e42ba8ae280bf017c05381bb04022ddc200826f17c20c840bd8af927661ec491b86570d0635fc9fe81bd18e508060dd8181014e06ec02f820106e223fc689420184d60804200c1811a2508065f08371064250f468d888f0f7e1e8c307817b28e20edc57c8579040233bc3328d6522ee02840cf815d06ca30ca100c6391d5e30ca0ddc0a700be09ac655827304e22ddc5f081bb10fa346c1c5820104ee0c3c33892cd0f8a345c46294408403345c43e8d1b07160c9c845872b02fa4fec57c869b06be12eca048cee8377029c6558d130cce029c655805f04e62ddc13884e117c1066e7098683074622e43ae86f50bad029e02f80a70376060413583fb03360fec43e8ca904e610020cdc87d064e))) (q (ReplayFast.packedGroup 6 0x10842d5460d8a1204fc0a280850dda3fdc80a860d104d275605788f6937f33ec6918d9d160926765f6876517d523be86393c08e2f084c3db46198e2e14d21fec0f5108a02641b8947106420edc0bd8345073a2634a5a88ef07fa09e44ce8fe687fb18641fe89bf255d274e1ce86f0933b061c30b8674931b498c30a9198930f1d9467c497da50e1d342c893b684f30c840f5418f84f207e41b8818e85731cec15c43cf899a0f3a4a9c553234503e61a580f90c9925462698480928b1704932491b8e260bd238bc4d30e2d23460cf81b524b107ee30d9480813f07ec04f434989a60d2243bc8a90a6113768c08f5d05e911f62aa855312223d7429841358376058409a895086931c2c468409981ea0dc4a6e8098831f49ec4c682328133137407a83710b4a2114a4780990cda21dc1db83450cc608dc40f89c50e5612fc85a897c813303d41b8884510ee0edc1a284dd291e1cac33e8701046e026449a881f255e023ca54409981ea1694422837109ba21dc395872d0cfa45dc2fc80d70d3a1a541db8345046e0264372838306920d1c1a1948f09be12fc412847d2586063c266821709fe03ec0a2891b2aae169cab2491b92360b3c78382bb1e05246e323959d18322b7c0bb92911ec915a62b4872c914f1cac39681d90bf242b243bc32501e9211614380f48ad310dc2b4843c8beb1cac2fa872c8ad3012cabc42d78ad20b5a413d0371fd244fc80a476d8d9a246a376d073216a14d20a1c3f50e56050c21d46758d3618d434441d9a1160762323cbc70eca2f12321cbd90eca2f6a2fac5f911c513760bd80f488bf238c3954231846e17d411842d78ace528c1ab416d805a06ec04f41598aee15d45e8411f91c60a7c16b40f58b4a05640b685a5030603d40ac866d0b4a21642d09387023e12b406b87af0dba24dc4a99066823f16940c185a501ea056433688590b424e1c3b58beb114a31f408f941f1875056607a845f0c86191c33185bb0b6a508441b93730d8a15c4335806b102612cc5678ca1196e2ed4a5e8443107a49fc9e187a310e2056426e85aa8c8f03d432185a510b216849c388a508be12b44a287c324fe168464b948d088619c4695884525721c1c2eb83451275190e22f80f50ed2191c32185bb28421b14335806b09d22c12335c8f509da059433f87ce8c8f502c321c76b0b4a216467c85a1270e12cc5f58271070e110c3eb8d2b01421c1c38685d70ed9117e22f866326e61df2262c36706ca2b4222fc5a501ea216445285a1270e117c4a287c324fe13143e788450e0e141e2eb8846898b19c4a468c9688bf1dac63e8c3b17d6047e17d835b11c103d62d289d90b4a060c28380f50eca047c0618597040a22645db88ff1d3e044408481392b3a22e4372892f0cd503d607a811f0b4a05b6a0f818281eb047c2d280f50f5e060a07ac50701ea12b408f866508be05b440188dd04f6278a22fc0f50a0e12b465c8577023e081444c8bb911fe223c0888109028a48dc45c886b0b56557425c83f708790eee2bc8541052105b665c8ad30b0a2674aae958e823f03d428385a513ca12cc2ba811f06ee50740b687330eca110c966851b0f7e1f0c91b8bb710661e944358a5504f6174c22f85ab0d36136c25f8ca30242084c0578ad082db047c07a850713ca32e40b68ad313aa0db43d89409246e0e0c4e981730e0a0eea0b6c0f50a0e279408f8575096604840b689d3246e21ac2d5896f2ab9047e28380f513ca269c08f84c50eca2b441cb87d2898b12cc4c387b1246e4a3c453411f81ea141c4f2857509660df408f87330eca110c966851b0f7e48dc5db88330f4a21ac2d5845f0792136c7288ca288bf110c2ba80cf13ae117a08fc37d01ea141c4f28575197213142c9811f022a1c9c0b780a111ba084c3e189d2898b141c1b38ca50d7213145dc827b0c8623744e946438aea1efc3e188b324fe1d1ca46864128cd131635c844306ce1cc44ed8575096614241c9888f0f7e1f0c3e0923711661e9493f87fd10d61d1c262849b291a16ac321864707de19d42a092f10dda21dc6278827051a449483782e093cb32643b28c9a93c70a140c749a7981e1d9460648ef8cbe16fc2de828512f223ba07ac5a50dfa278c28385a5095a060c43785d113ca19ec37e85a102ca134c07a89a693cb099c2d0938701ae1bf407a82b5097e1c8c395905720b217dc0a589dd8856107c79945078b4a141c4ecd40b03051e566128b9913ba2ac2283c5a503061da44ec876b0f2a141ca0f8c3e8a0f1dac3b489d90f2a22645f7820506b6044408488ff1172238417d8c810386141a3cac9d90ed61da467e84b30aea0e244f28c3f06ee490c3df87c30f4649fc9da948d160e19c43ca80a1063e044c987816f0e56238c2ab867d206927963b489d90ed60e2467e835b13ca502458349e58ed227643b5838919fa15d4259837d24861f0c4f28d0f0b261e540508d3c8f2b1e541098cde93cb12cc2ba9243246e21ac2d587c324fe245c1f7880f06b60e243b587690a82337c97882131902028417d88e1075e2fbc135925d0cfa349a470c38911c127663b585a50dfa27644f1c9e3030526ee15b89ba93c708140a3872a93b3174433d826707061bf443788a50b424e1c4ec941d02ca1b3c39149d993b212cc4ef49d998ca2f44611924304e227624efc4431a552776138815a93b3) (q (ReplayFast.packedGroup 6 0x1e3c4c44315862a4d425e5c5770ae62f62537ca6f17692efe54c93b316312e8694093b2973b172491145438a8621aa5bbc441209d2dce61e8765187501260f2804929ed2da660c8765182d2d7e5588765155d2d4659787651661217619e9318908b2114567463d8c7a21725a7c86b13112ce6654853f19152cce0768a10962b14ec5774afb8a7614fc6424af987de14d2565c53b18512aa6554853f15452a9e554853b154d2aee3b4876b17dd2ace3b48bec94df1dac5f54a6d8a762f5a535c76b187529a65b6854116ad299e5b8900b15e529965c093b31605298e3b58b0290ef21dc7014a61960e4ecc5c24a5faaa62a6a52dc7690ed630fa41dc98910761f7252cc6831afd295e1c981789373163c4dc421986ce1cc4459821894ab19044ab4a51862605321e3c44107920f1a09bc9dd14a1005600a8011026d277652a89dd1469295620c8425084e3cda529cf492a4a104c79e4a519e6a3d1a527c05507d12936937957894973f9411d4a47828e529408245638be24ea4337455b8c2a0592275c55b0ac613ac1074a45868a0d2c18782ee945f068410f4a139a521a0c24e861d04c5241e2ca86610e961af43c0833928ea23d4314943502c921ee2c8874b0d321b4c36185d28447088c9464299867621ea086c299021a4d1a421ce5d19111d36a1c86e88e1f194432d831d11c628320c9c8f5145a064a378c4cd05711b9e093940d2065122e245848d07c6112401644eb8da21d7a14bcbe50a7231da023c3810b324de4023425f86860d2c14b825e89430e0470f93b7093b23d469493870aa6063222cc4432739040622187330b060404261939d0f4a1ec442188c1107a40643ac849d0942116428784ea8dab23d408b866b0de213b43619080832723d423381930cb6291c18e46b7920e1d3235ac8f5145e44e438786d485b729143df42af8a6a2444373928683eb1b94092942e822f133450940fd86da1cc414680fd0d6a0abc35b877305b607d408b4a49a8c630e2523c6452465291626187f2818308842eb81c10181290e2c38500943328648194477850a11da295c6b90a55290633883c2947f1f1c237422f845e079a519c4bd0d39259e51983f88bd70a344b345b9863a4a1a1d8c67f0b710b8e3758860831f07e414383710e72182427286630bd616ec965855b031e527c17183b0858b0b143df4539870e0bec146853928b928f6a248e02947709b44394a398b06553a51bc3e9002600443134a35a3d6483c2108f4894671e441114821aaca0b3c41042238c2e460413141b5844606d2518c53d285d27b64f68c968bdb12b424441698bda05a2517c8f513d228b62de8a2c8dab1c24322831d0da928b633f86e8945733945b18daf15cd28a60568b36944f4ebc5b249ff95d61d94574475d91ea16d42dd94510eba154c4ff4a258ce2177a511c371252928861f88c408e4b129424443078d9635b4183865b0ca217143924a1fa52254a250ecb030eca2c1250dc663138928663e288c507210b163d188b30589285e47a84530cb64a1a4ffc6bd0eb619fc0b2494b88ba0eca194c3291a651e0e0ff89fe86ab1e0ca5f41aba4e6252c32d86510b8901ce0d5835500e528568aa81e6942716449e5824c942328445a8876b170928463b48765169d283e2cd8d2288730f2421c4a0d89a64b6a505c9f70ed62c1a504c27f0d02512a503cb830ed22d32502cb830eca2e02501c1bd03d128064fe939a93ff0e7c83649fd824a05ca4fdc0b114e927e6340869a93ef2b443b28ad280e70c1c03949f59d062a1a4f9cd371c062e124f8c0a110f34e4c72642c586da561c69b80fb01420b14a4d823690ef1294ac747b9a75e0da43dc4807872a1ccca80452f8c82398224cd28f246e110c24c83ef0a5e14d42608125100e0ccc0ba464d90ee14ba0b6c64d02d911be398846e89071cec24143318aca0cc21fec28907f918ae142862a832b171c0ca43fb873e0fea358c27f0d61178e14285e290bb0e6443c44c586b613122f5c37f10b901663a08058814f0264053429b8df20a6a0ccc5eb03311fc61ae87f0845315cc11443318aae0cc2039c37700e527be2bc85aa865f0e0419746d78dae2a923a6c8f506f627a410585550e9a196c18e84ed262127b63b58cf893d70d841af8ae8937726ec2e849e986f6082c3a749e78e020c724f1cc8f0eca32324edcc4f0eca31324ddc86f0cf626ea08fc705023d27665998ab2931b26345db49d7816209bc959498d8eca2ee245ccca50eca328a422c0ed16991b561bd86d50e99180e2ba87a10c05209e58680b11759112eab08bb884075074367816480a7112c1014047835a014c02781e2808b011402346219c3a10ea306c3fd011e41cc21e43fd811e09e214fc4bf13890a0e25f869c84670fd4060418b853e062a07ac1bb02c24e32036c06d027e1bb2060c7010c4102ee80d8de50465026607a8371254e03d41b8828328e20ff404c832101ae0edc1a18345018218343328d650176068434a839d131a09e4a9d85348c1b04fc0a28085271a22e21fec09901ea0ff49c284ad02f621142d2832125420e0c306808f108e07ac34d93f30c8254ec6ae9531079205dc3df87a3106626fc9b089868c1b02641fe80f5270a21141b8947102f60c842d292a107060d1425680d7097e1a643318de52a6205dc82e903f246e016c306886b1e0a) (ReplayFast.packedGroup 6 0x4ac0864b3398062eb46218393111e0a3459987be97230a348169032971b1a0c9c3855d0aa610049e58694825f0c4c097814c82a7054c5c641518ed233a207bc12302a203da4ecc9d918852e3e6cf92a2971b163c2b784491371228608a8593114213fc366956c96f312cc5b34b7589662baa5b6d0f3242614448fe4b4988863c52599cb45297e2eb2584c30f27352bde94088f688eb11d431f4ae3a472060a50fcb810ed62d32509ca1f2065042e085952a8f0732ac0938c4c823b0c6c1bc82930fca1e0ca13811d005922e60f188b91425072e0898379029e0a4c1cf81cb0ffd042e0bd953e8173042c0898379065a165c0b780b9017e0684042814c95772dc429d8b7895272d1c29d8b4895132c5457b4a6786de0c5c9654a5f992614ec64840f18e0a03c252bca2b16e928fe2bb8579150928ae29d8b6c945348dca26478382a61e0a512c53f0a76331a132c27f04c9282e0578a28917311fc85c42cf91721dac16749f7a762342a4facc81274a31ca4f9c5730579278e4f1876b0ed2337a410cba113dd121e505876913ed0b3e3b48d0e8577163cac89597090e133c1344227aaca208416782bb044d253e20891fe923f09a498c490baace40a21d4c55526c5072e93c81ca83ab11ec39541bfa1de145c8fb408983aa45949078f47075247a203ec1bf011201f230cc6190a6123ce0ff9128908b28fc52b46cb8ae61222090c0a709520484049805f02f6560c44787bf0f4621149d986cb16e9211653f8e8315c512a609084a90126211445d817b0132223c3df87a30a3620ac4f989f49177168451287ca908b247c35b851b01323a0c5c144a98242024c04c81a9095221140bd95310c1a1d94574888f2522289a306c60d15d5211604c817b106e247ca248a2a8c1b03b45b344a981320c5c0bd958309521834405d43f2b39183618b817b0132560c25487610c1a0e4c0bb87bf0f46298491b886b2a564ecc533891516b60a24485460d8132560c2548393111e1f0c91b87ef10d61834326c765123a2a12306d5832a562bcc543891504de433c56f867104db12e4136872a895328740768a04894b0b141fe449998fe1d9463e43159a161d94686426d8d461a4a119c26f219d06a61b78314824305ac0908093035208cc257891f01323a0c5084233895e247c119876b0ed233f2119c4af123e27920d4c121012609b40d4876b014e08cc7418b8084671adc11942c5a0e61932136c121012606a404c8e83169908ce7418a06835327b435b806a824305ac049812104661da43b581a9276212bc0538a0b01da2e12119c121276206a425780a7166627da0d4d3b1014e21143b58a6301da2e02090c1a90242029c16287690ed650749d88393095e284468781f104da223c2b993690f8648dc33887ef10d609140d784990b56150466f84b90465126625184a919be08ce11982690d25120e25a8488858b165c1bc93b1095e284416293b10242223c91b886b2a7e26220d4c3792762169442c85a1014e06a44479237101e120c3b58b8104da51749b482f90ce2044c95c894f0eb5120e2cb93b1169a54fc2f68379058b16a4089816f0142222a0efcd0d0a8233720d4c4830fc1024e04981a903be2e2419282c5172212642528b8d0aea12cc2d5853b171e05eca69958915122e5c35980af0eca043c5cc864b14462c22252c4990126077c5c481a9058a2e441929583172e15dc3b28b9902f6288c5448b09131212b4aa9853b0a7e09ac5c78b8b0dde12e430644998126077c5c481a9058a2e44435886d246e1e8c8198b87077a05ec58493b315110b160d4809303be2e2419284df17321d941cb8b972b0622b45c68a8901322c2410bc3692811077e0d4809307121dac3b48b9717320014483884f171e2f245c68b87094a077c5c8853b14bd077e3ae8b09120e2e342e886fd10de16843388335093223cc54441a9972a024e049831f03520dbc55d821727ae0ef4143880b0132029c0bd8343068a0e0c4988a9303be1d945d48a9d2066049c16241df97de2e9cab88bd90dd6077a10bcbb10e8222ec321836f17ba085a45dcbb111761d9458e48bb97621d945d88bd10aee1d0480587a30f7621b445d89150c8e56245ef86b31c462f4a48ac54112292f7e1b685772b121acc3a38641100609ac6034bd182f62f2e3b28a9c97632ec42bc86cb16362fbc47393ae976305ec54d86cb8d96562255dc1a901260e74144831894db0e3c52fc127057906a60498a5f0aee1dac3b28bb9126212bc5d78bb1035214ec5e841a9824a049c0d48b9a895f0c7c4378d410ba219ec1014463895e118a52fc093126216940c18093063e48e45db8bcb157629b42568a5e94db243cab84a5f8b564d7c435409394da024c18b874114be288c4ce4a5f862e0dbc3a08b1902f62a64056899d287a09ac2568928812729b4049831706de2674a1e8a2302f609ac58d84ad14bd024e0bd8be3106e560c54c8bd7179e14ec5ef80a70d6e2c640498bec97c705ec1b788372b062a4c5e784b30b5621ac43692370f462f8a603c4ad2aa52f8e5df80c7014e40cc5d24a6d980e29bc5f1883714da2f7a603cc0714de20dc9d88bc9176a2f7c5e783890ed22fb435a8ba5024e129415e4c0794de2f8e35b8ab395662ed2549c5790ae62a4a5f0c30502661c4c17a861f0a692f761a18224931b2aec4c64bd182e6)))) (q (q (ReplayFast.packedGroup 6 0x2040b580a7139e22941c4822b174a51a458c422b810205ac4e780d70bbe06141508271095a169436a81830b4223d470f9373276e0cbc11587ce8103177c0c285a504c228340c98081070a13d424e45e987121f5a1c2c3890bd22f5a040c18504c2169411e827101ae12b40c18a0d11ea16641c09373031a0204115c68d045509862ef8185054209842568385174a0e240bb8bd10f862cf43d082732aa603a455f80b10baa318a1c2c5df030a0e143368796870b0e142ef835b030a0a843c187978d0a273458c478397a2502c54c9409179d1a16342886084c306142d282610edf17540c142618bbe08f40c2826118c6301c74185910b6a2cf22efc1850cd605ac483884f000a1d743f385df17921dbc5858b9f071209cc333476f895a0e140938025057a09cc29d8b128bbf06141ad85a503060cd437d896311c1117650589fa84c309c401241b18a7e20ea0c2c1b1030a0e8c6948683139e1b942ef827f08ba0984170cb3900be12b4625838f05c229b222ec27f139e017c341820f1a521b941d181b11cba023c62591bb25f61a6c34a828d05be12e433782f908ba1e640f645df939e017c69486e50d060e8c3b5886118fa169e13f8261837a09840ff8980830b06c41508a6f01ae223c91b886b0ede169c5f189151942177c04c8b4d01da3a0c225818513d9177e5f1888f0f8649fc2ef805e8b4f06c453780d70ede223c3df8393095a169c04c88a5169a312c741828d13da52fc25c8dca8edf06c444787c324fe1e84256876b06b609c401488e10bb60bec63e88a500be1dbc5f1853f27da152c244476f895a100c7339157110a16cc82c902b09720a144f689d71701177e60c85a98a964fb22d3ca6f095a169402f8bdf13da060c3d4950f2a7e12220d8c2a10b4a06c423ac327121e066c69486830d0e0884358827f0dea09a494f92a5097e023c21d8e1d03d906c6193890f03610b862a485770f0614720d8c77f08ea017c193875510de14fc396872b0df606c457d8bab1882323415b93fd10ee0a341c6873106ce1efc641877303de3dfa0d8c05f0eaa11d4437853b011e06c45db8b9b175e40cc47287c30f8e245c5d641b188ea1d5443785a900be14ec193872d0e561bec04786e50d66169c29f82a1111e1efc45981b12976190443b82e1056e239433d884716650b860ec83d9192106c644787c10ffa1f0c1c98ca30ede31343c188e5118e233c14682e1193220543cb81b10bbe084c8c58e671b0921be02f83271102017c465872b1186035c629886e91032204465cb3f17352206201886f81ae223c83092370b6621ac44088cb0ede15dc4c444758efe1dac02f832708ea14fc39586e5188e21bc4308c5890df0c9c047872b0df61b94845872d00be14ec3b5827110c231b415b88e50cf6141c437447580be11d406b805f0e56230c3b58c3f18b2314e1f8904a88eb035c39586e508ea311e3b58861174d11d661f84ad08ea12e482b4c3f85f640e21ecc5bd09720f6259fcbb7095a0e3c0938577057929462568c0e88b316ac4359237091205dc5d78bad0666116243bc88f0f861f1c48b486f8ed60e246328667167d1c3e91b951124862942317c35b272d11d624485750aee3192200c68708ea1002157c64112f9033e59f8765168102ce1b48575016605743db88350f76033a133c267068618bc19c86fd0ba20abc48886c70e9d033e43b80cf1af119ae437826706860ce4317870f29d619aa619ca7726ba2d1a599cc990e622cca43bc57910ed0a46651956f052128c60938a3098631ae4617c53b11bd30a619d957c983b1cc4a5f4ac381fa1d1a560cac30eca2b02535cce3009252dc0d68a5b80224aba4d3ca5b134d08fe819812706b6009417d828d047d284e5358c0a8a57130c295474d8326164462585b514251ba61d088f525721d3437485530cb61d2a60ccbe31672120a5efcbdf111e1f0c3e38cb5122f49fc237850b122d303e2d5886b246e40cc6218bdf17352766435886d246e1e8c81989d8980f318c5d28c6b0a762f7a5f7c7310eca2ee4a808c4e97c7322c3b58cda97bf15d43924bdd824e14fc15e4a51a46e1424a9390330e62310c22c8c448edb0be4a7244c9873a0dd427286630b76154c4be84c889b715942ab876d2ac5033e26d80ce89f713ec528443987de10e25ecc38f0712312a5e8c37f0cc625f424e49b98886126a449cc91188a32742218e888daf15d4a9886d72a71054e39d85a1099a224c096813102a626e2531c3272395268e4d18cec81730c6c05c49158ae62452245c58f0915112e5318ace85d3557c22541698abe0ba2001c00302d1117619d845c8d935614364494d8b0e25325c9c65d100504ae1c4812a945b0dd496544a98a1212a2275c33f09d528362e38a2c831f560c0c7462f8dee28320cac5bd032918960498b9282430a84090423f871a08fa018c5930c490026018800885d3155c317416986960ba201fc03f02d12ec65428639165d2e862bc857514f529761eb8f6511ee03ec05086db1fb617c45c746db9fb6297426786da973324b402f49fb93f62ada224c449186528be2f886da82871c040a14a03828e078a44fc115113d268e29d8ce4889314ec61541858b42175439d814f0f524934728904f13460f8c8638449145d01061878a02801f01040c2800f00152e5e19c948282570e5c1c98bb8821b) (q (ReplayFast.packedGroup 6 0x1e8c1b288f71eca028405480a3046e1904306895914321bac12180268c1b0d944598ac28a9300ac56085490c721d94632451d8056287444787bf0f4618e44c38cfa890703f401584830a39177e4d4888e8a9354c40158ac113aa319a28ec02b0542223c3df87a3096e1d945d88b64896f223c3df87a32aee1832241c0ed1d0627fa1f1cb1d0eca2c6a0d0d0ad0e5503f60bd84832b0600ac19280fd00be029c0d084e1096e237458e8ba928664eca0d0c8dd005606845608393111e0a343df83e30eca201c54243e3960e307454341a18af206841f18765289214169d7935d16dd0f8e2bc802b28920e469d7935d16e106861c88765099a163c1b2857911ba00ac44787bf0f861e8c93f93af11ee3d9406780a101f60a3471b84ff004e2d641f181ef096a035c894959d0cee06843728af9093d0e46266858f06ca15e446e802b05420e4c44787bf0f8a1e8c9d788f71eca298406780a101f61cc4146923d1c6e13fc19b8b5b07c607bc25a80d7225206840a6807f00da176c135945a81fb560c01580fd072213865e58a9a8723560c01580fd090613841c885050c8513862bc84832b0600ac1b88287100a24d433283450c8e08dc25080a115ed0e46ac1802b01fa120c1928391096f1d9458d88e727650e462bc8b1d27661ec43d1923710da40cc2508ba90c8e0efc27040fd8906560c01580fd2a560e4444787bf246e21ac25084b7126a132656e876515bd12de4599583005612dc3b28a8515ba09bc9b4880724e212e43388ac10bb21a4a25bcb07150e2bcc56f892b04de4da425c88488723560ca958391005612dc3b284c88a0b1e1c61744c981da223c2828b6e896f03b45b88c31170903f62848483064a00ac07e83bd0cca132419740fdab0600ac07e888f246e21ac3df83930c9a2c1c543857704de07c4250821915be190427040fd890615e407e839186e20a1c4028665068a08dc050944911ed03f61b29583005603f43998765072a03b444792370f8a21ac46284b7019e0e445c886eb0487090c1bf44b7ab0615e42418325077e13842508b5881fb0d942bc84830a120c94ac1802b01da2e1444783930f7e1f0491b87a311661ff443588f71eca028405480a3096e2d0409380fd0e8e0a2432086950993466c39544b7805615e42418325077e4ddc5ad84a18a7e2622241d583005628744ce85790056223c3df87a3275e4d745028315014e15e401582a1111e1efc3d18a5d00b614fc2414467862611662e2872a877f1764395438587ae2464395432f85121a52148c57905210af62c98d3c855f14ec4104081871e049c040418581d23b840b940aba45a23da040c51d0a920af2015c081073a06141ba8225010205ec0c2832f055e0efc040958306ea02ac2568385139e4e145458a910ce200ac9fe4385a54e2a52055c2af077e0a8404083852b060d9405587b1246e11644e79385179e19c422b4459a7fa31c2157c3bf01020abc54c8abf1a521db451642af877e0a8404083852b060dd42bc922911ee1ec491b9033174a2cf4631849d055e39821dfc08102f60a8404083bf070b02641c243bf8102560c1df40ab8af223dc31c93b326ba02ac36a8b5c877f0efc229c4ad0ec6222c54143bf911e1efc3d180ed0c722d8a1c2c4c914450cbe0c2808104c30dd412041ada6ba2d720c2c081035a0614115c30b037a296210acd290e121a0c50684b6830b02040c2822b035a031c06b88a500be0a8410a84ad04c22c649d988210f621edc29f9237106a2fac5e181730b360ff42888bcf253a12e48244261895a0d942bc8393091250241304215818e035c5068a99150612b41378e8311164da457380a10ce21f2c1e285530abe1c24134848f1c3a0a2410a40c786e2031a0d6c22b030a0204150832f1a521a0c4e78281077e1b948dd805f06424b2c52c833d035e42cc23f81ad06fe2afc59e84ad104214fc98f8c5686ff0a341c786e6865f08ac0c28081073a1cec06b828906424a84a1e832f06b20cf419f888f07261efc91b87a310d612b41bf8d3313de09840768b6300be3dfc9c285a113a619c45c9879b16ee29a2130c579111e1efc3d182a101da09821bfcabf15060a341378db7297d0cbe5d293fd0f7e1e8c5df426196c628ac29f8a5d16ad08ae3bf82a10b4a11d4040819505420c94511828914d6338c34a867b0e561cb42fc8628830b05ec040c22b030a23d4040868308a6196c1104081845622941308081030a064ca87832f135a17b45da432f845622941308081030a064ca87816b0baa12b4aa38458845708ac0408185065e05ac05389cf161a2e6c9fe87bf0f4620cc9d98a8d26e6175432088271c9a2eb2197c1850b4a1dbc0c282a104c202041158bb5095a0cbc3a6808104c20614150822b176a12b4197838105422f4408a827f11710cbe5e885092a1e551c2d584a113b108ae0408185045605ac053832f0baa1e043308339049a4aec338888f07261efc3e187a30fde08cc619432f8456029c0408261169a3a0c64b422b830a16943b780810a1208f40c285a5095a0cbc115888f0f7e20cc0c19373022a19040f180a1111639345a2432f8a120984040818511ea0a841bf86630b6a25f423385712a1e2942130c081030a19ac3f3875d000a213c483816b04c212b4aa38baf0a76303a130c4ad02d608aeaa38c0f15263a0c52f40818bbe) (ReplayFast.packedGroup 6 0x54c40748a87160e2dd457581b18162192c398859b115620c4419923710da05cc28685aa81d354c4013802b036203a2148c6b30e5906c628484ad036214fc1488b8516ce2d6c6ce80af0e2d0a4619293b30f6e20d4148927128ae422c2e98d7f1cba11ea148ccc30b36337a0d8c8210b562e144e88b6681d300ac50293b30f6e20d45078cfa818b009c01580c5143a0c945838577143a142425680ab15be14fc0d88a6d0ce22b041df8220818b009c062947d064a0cec2bc8509004e0a0401580ab01d214fc5ad93af0f6248dc81987bd18b503a601584ad0af220842d5886b246e05cc53681252962033a062c579004e0a0401582a1140a4ebc3d1886d0942016c25c83d7172627e436d82bb0faa0c8498f40ab89720e12013c02b004e03a405380ab15662634a0582390b761acc062876917b630bc54e40c5951a30bc5d740ab81d2029c01580c50ed202ac2dd86630b6a19b435993730ae216441488af316ea06b2148c271185e147467440ab818a03a40538027005602ac1da82cf0ae60a421dac37d0ed21ebc15e824101422272055c0c504e21dac3b480e9014e009c01582a1090e15e41da80ab13361e8c315886d0942278a1dac02b090e15e413887690a3a0902055c579004e00ac07480a70cca12b405540c581d2029c013802b018a16ec33185b50cda1acc9b985710b220ed4270853b185e2b1c2a187b489c32b24648860f0c711326a878acf11be32821dacad3185e3292062c0e90132009c01580c5076a1d94264953f2ade17b2264c7af0a3627921dac0c5004e00ac07480a7076a27942598cb90aee12d643b8488876b32e42bb87af059e0a4625681ad8a761222062c5a5004e00ac07480a70132121c4d980c513ca12cc31c87b10f464a3c43684a10b56278c29d82cf297a216465c895b04d60c9c04794e129521cac84588a908f618742eb84fb0386211c8af843a818b009c4d9802b090e169442c80e9014e02640d68765072a0314167829126ba30bc25a87b10d66278c45e93cd24d21c8a062c0e90cca009c01580a70cee06c44f188e5076a03140438908835b03a43328027136600ac05384ad035a09ac40189e328ce06c20d6c02b004e03a40538487197230c41678665136602ae05580a126ee278c0d88671108d03a6013802b035a13243c4898d0a921da4aaf84e1153a4eb42ea8bdb17a602c4074816b0c070c9c45640e9896614ec30180e889c313242a487690056557c01387890af24ebc3d188110c122ea44c681ad09c206ac46e8bd317b605ac25982ae8c130bec31744e18a921da40158027099226340d688752b0a1acc5ed883f185e13845d445498056009c264898d035a2ee42a493ad0baa387c9b9833504aa2ebc4138bad0d8e190432884b308c62eac0a1846702d62e6c29d86eb01011526015802709921e245468bb90e6626340d68549175a18240598bae8c1314bc93945498056009c26487890af24ebc3d89237131a06b443a95850d662ebc617816b11ba24fa264c1ad099200ac0138549142217549d686090ed20d6c3c58b7911c2122417c88ad1575182601580270a92284426485d5035a4eb412a83350c1218865a38a930a82050c5a146098baa2d1425995470911152626481ad005615243b486090baa387c9b986c70ca20d8c74188e105f6119c63346098a921da4013802b0c123a0c12046098a921dac3b4826f06c613240d6802700560a84447936911c21f0c91b867105f20bec93f886b190223740b58609059e15cc29d848909461cb4a1c81d88c1323740b587a913c616a62d484a08a9313240d68027005615242ea93730ca2387c363888f1d061efc64d880708ce310a2a4c91d004e00ac2a48e8319351526013802b197215240d64229845205aa2a4c57703e209bc013802b0256223c9b487bf246e19c45f7821910d62374320816b0942271c4f1451d896602bc05544e191ba05aa264c0270ef90f8eac28661111e4da43df92370ce21e8c43593b315e6245434984b915bd090664d876b19f906b6013802b156600ac0138a070b4a21640d685d51d0601aa0d6c02b004e281c07680fd959e1da458240278056169407e8027035a090404c84e70c1216ec05386b307c6114e1de845287c72a646178bd6848305ec01383e306ea0a8419282890482120e396872b28b642b477188a90faa05321f1c1ad153206b4144802706ea0c841db838301fa1f4c5e741ad804e0dd407e802b0b4a09040d6809909ce18242dd86b307c6114e50d860d097d0f8e053953901320f8c25994490c722a2424441ad804e03f40bd837504820a240158321076e0e0c22994d3035a120c741851b150d120e53d8aeb156e0d8c0f88964835b51240d644538196114c2bc848316c6512431c448384de07c40568fa51b02057a1f1cae7185e33920d6c639276606b20acc45301da056c5b14027805603f4013899d02b20f8c04c80a725420ef41c1860d0906544c5ee864687c700ac013899d05120c9415083e311ba0684395872d274e1c0452d945a87c700ac013899d01fa05ec270815907c64ebc3d1886d0542017c250864707fa023c94e86210041120e5d387651751009e0bd80fd051200ac241809906e24a8412083450706147430680a72a6200ac44787bf0f8248dc3d187fd10d612842a480270991183693895890f560ff2013c127051a))) (q (ReplayFast.packedGroup 6 0x12b40ef8143014e2ca445d8b2483bf223c91b886b091227bc36b8ba082872b2c2738b2c81d300acac1802706ea02ac062d2a7012502ae0768e83154900ae0d4802b09be017c2d2839d100a0c9401384750126031451f8b2f14e60db4256839328121224592853b0a7e2c9c0558b22818b009c2d2802b08ea024c26f80c52a56223c0769237154e2d3a062c02b09be0c9401385a5018a11d404940c5911e03b47419237155e2a94435857701562aa44c4402b83520e740138aad00564a84059c027165900ae01393b30f6248dc4478093139e017c819822b17f5009e07480c5004e00ac059821b0286077c9b986411c3e1acc2ea93ad095a0eec3b48b6716e208a44f8924287774dcc3208e1f0d6617549d68255066a2d145a38621045202841dd43d1aa3e2d120a1c02b018a03a405981df095a05440a182e584e617a20a1c02b018a03a405981df004e1754256815126e6190470f86b3275a095419a814305ca21e496642e5866a4eb410d8c910452515483f8a088287329464d83bb2aba14ec0a1816a82a3387c35985d5275a0284058822902a2324212ec14304b908a60f18a0301f622b411441df81d21df207ec66110ea51d435e85cc816703a4062802b0166281c04c80a70b76198c2da86b326e6164407e84c9185e1da468640b3805603a4172806b0162009c06280b30542081c9b98641008e0f041dd8e4d106220e491b878d259a077a1e0d3730ca20e0413f82bd0d4e28240e08a14877715d472683d1131102ce015802701d20b940358575077603f49d987a3102203141e081df0e661da40598ca083bf077c65b8e5d04e6182463f43c180d614bc1e04499aa1e1da4a9b43c18b221d2c36986c30b990eee07e93b30f4621b44c442e581d200ac06285d501fa4ecc3d89237259a03a401580c50baa03f49d987a3004e09fc150820710ea0b944088c7f290e32da18ad3fd2486313a172c30f037a516a12ec4d704b903a601383c1018b169401580e910b2031401382a1062a09fc193808f29c20b940ec43158056031407482cf004e278c2a08573131221ac42692370b4a216419393fd0666280449686e5214205aa12dd033066503a60748323004e0a0406282a104b649c4ac4808f0d4a1b84172c5f903d9096e013828101d21ac4062947d06e654ac19d839b100a0c8c01582a10b4a126402f88dd03b21cb42fc945b0be20084110869d00fe022c0a2813f04b6128c25f938d005a23cc05082e5062a2b041dac92327f90c56015831507761ec41da923727f90b96a95802b07220b9418a4499804e0a04074947d06e60cec1cd880506460314a95802b095a1ef4157886b10da48dc3d19033062a2b021c8caf10eca2bca18ac02b0a0a1d941c842af8a1212842d5853b19921d9466540e9805603a40538027050205ec27d40e9818a00ac18a817b143a03a450284ad055d0cce4ed87690ed63202062c5a50056126442c80c50b26009c28580a706fa226415e8241014202dc19988a109a21ac444b43338aea12cc22182130f8621c40bb81730b560ccc28688088a171694015849910b2031401382a10a16147402f8e51249a38742fb86bf0ba60c9c0f68221124a1a6a28ec50b0b4a00ac24c8859004e0a8428487528a1709fc013424193ca1da4120449982f60312216d2d316b50ed662c876518b50316013802b018a0d6c1da80a70ed61da4216890d12b110b613d80990b4a0e9c42c86651006278c4b3853f07e246541d68a62876b03143b4802b0ed60e9c508827314c21e8c4088609190221b424385790b4a21641da89e309422e621dac0c50ed200ac3b583a7142209cc53087a3102218246408e5d004d031601580c501d2121c4d9802b014e0ed44f28639015e1edc3d1886d0942084c4f143b58056009c13d80a70132199440189e3095a259c29f83f10942465443688710f4620bc47b8f650142037407d842d07922e3a074c02712260be41b8827b014e00aca3e9471143a12642bc85eb2066348c3df87a31b3a23dc67d80a10ea1031601580c5090e28449d987b7106a1ec491b80e913ca166c9668cb881d3031401585a510b203a402f848714224ecc3d89237057624b49fe89da81d300ac062848714224ecc3d1886d0f6e20d43d8928f0f7626cc01384a113c60aec4f284b3104209fc2cd8e61088632e432087330d2a03a42a842bb811e2392062c0c500be009c01582a10a1654c415d8a1d0a8624b4560838f0a3a1d945748a85076a2b7228eca8715d62b7c1dac0b10f910aee015802700be142c1b283b5057614722a1d47d067a0c94140927128ae1bdc2e990b30442023c23f94f703d9147602f8027073651f419d9353005614745b387e9168114769d987b10f6e48dc41a85430a390a461488e228a87166c9fe8c668a3b4ff44fa43b5804e0a0401583b48a170a0427084fb876a2872270c3250e5a1cac84586cd0d46174c3bb43b5940a15e49d787b1246e4ff40b98499024a51c41c2c30b126503a62858612818b1424013802b018a1d940749531070a28745748a85072e02c43e48add1cba18321c2c0e906ca0aee3b288e712d903a63b2802b01d22874192850901562b7496687c3246e49fc43585a881d31d9401382810af203a419285790a1202ac47393b316b24b343c784a081d31424013802b14ca1e8c43684a111b2016a062c02b018a) (q (ReplayFast.packedGroup 6 0x269c04980ed111619242434003895a013c69486e50006066c9b8802b00a212bc0b58931009a025ca8880a50a7602043b583891992339c5b78177016202ae10987c2810354440408a930362297a052d511005616ac387886a810355bc0408c4c812f013c9c3855f000634a437a86870d06014418f8269261e1002027c4ad000601443bf8d750056014400184af02d6009c0498931009a013ca8884890a76025c3b58ce71d062dba027c4ad00a2000c18f804f03fa4c3c314872a809f009c049802b00a2000c257816b063e24c402680970ed609c401485db014201fc05284890a7633245b784b90e5a10f421f804f0e5601a433886530d2502962b88ecb2a55025e447923710d61efc1c9802b00a2000c257816b126201340858489094214ec549956f0efe31144db826f111607c41b580a50e6250ac3b9828f00110146001802b004e01443ae87e7000a241c3358093095a05ac44787c30f42025c244853b1836275c59340978aea15cc60d4051800600ac013805100be029c9d285d1012619c40278b2f0ed62c82028c4ad0006009c028809701264dc40cd80ab0ed62cbc6118bfd04e602c40938184815700ac0138c0316423034a8c81b0812f01442848027012e02ac3b582710052308c0ad80a10aea2abc244837d057a1122055c0510056009c6018c0d2a3212d204bc02701121dac0148b2f0162308a044c02b004e300c7418b2080a31424001802700a2066c0498089012e1dac61584490d95025e01580272a7e06b46024089804e000c028819b0126223c91b886b0f8649fc33280890ed600a405093770b52305a044c02b004e16946068577094230043d4818280a3000c01380511146024a028c02b004e0144244853b011230ac3b58c048113223c91b886b00a2128401380890ed609c45978c172aa61ea455740898056009c5908c0101da1ea45504051911e1f14001802b004e15342bb8c0d165e013c3f886710dc62ff2001c02b004e000c47a80890132502c2da85bb0cc619b40b585530ae216449c3809300a2082c33f86950d2609ac25180c509110146013805115961c92044c4ad012e4e1c2a9800301560dec94386411a5223d44f4861b0c3a17fc4e786b5106e4ec4015816b0dca0e8c06482550226078c45c955b28aa1a4483f84370ce628940228088819300ac0b59539019228ac06740c9805605ac0648b151cc2268a064d539019d02ae0158097270e154c0018027016602ac02880b102b20e0450b8c0b17b21fe2055c097000619843418220812f000c01580270126223c3df87e3012e4ec441b86b70156044c9b981e30c8202840a184b3192e4e845b14097804e024c44787bf0f46000c0598e83276601442ea8aac80a3009c610404f84de4da2001c02b004e284c0018377009e1a0c107894a809f000c0138093095a00ac447923710d6029c0138a13009e112ca0f89ed0aea12844b78be2809f48dc43587bf0f46029c013802b142615e44f784a10a762f8c02789ed1b3a4ed465a404f813200ac33280d113ee1daca874003804e00ac509873b01d234a43419387139e0e8c107855d0aa60564089837902de0474a2a907f00060d5c0ff80c9012e01440278305020a38aca8b91408007000c158411d81d2273c0158027142605649c3855306f2044c0b78d290dca0e8c341873b065a047418d837902264e641a5829504fe1cba08ec02b095a05640138a1302d61ea45f1853f0102047401582e10ed631f20acc02b0ef903a6256802b004e024c447923710d6284c25480e90896044c1bc815901421f840b785710b2e16ac4f68e8314ad05660158143911600a45a640e98056009c04980ed143d033e2d5808110da2afc4b98b3c818b2c540ad89a280b714ec4f7402b80b600ac18b922f00b6560c015883714ce05ec18b8027012612a4055819f120902aea9c815904de2d8c52b87248057016cac1802b0b4a0314067817b004e016c1ba80c528fa024cac1802b01562c9428d8b30818b016cac18027018a081c0c785b5014e050c0498571091212cc61040c582f602cc02d8375004e2ab49d987b1246e223c06240cf8132114a02dc17b02e600ac02d80cf150e1d94542405b81d20e9c1b78027062e4b2c015805b1262042c049888f246e21ac09081f512de0aba0fac28700b60ef4074802706de0c5c96584a900564e8c93895890d824fea067c02701d20dbc18b92cb0126223c090802b00b624c40b987c110a249c437281f5019e049c6bd8b710eca2dba0fac0e900b600ac013836f062e4b2c049888f246e21ac09083a71262042c2508173085a56243679271291e119c135815b045612e40fa422b911e1efc3d184b70eca289a0fac73f0bb21a4c3d3863c80b705cc01380e906de0c5c9658093111e48dc4358121005628140bd8a1d0af212844b7805a82e7009c074836f062e4b2c049888f0f861fbc1c98121005609bc0f880ed048a06bc0bd8a1d12620e4429d81731582049ca1781a98dca349a0b9c399060607d42e140e98056009c5b9832501d22d4404c83bd014e244c0bd809316be223c2bc923710d612843068b6881d300ac01380e902f62d7a074c02b004e2dcc9d987b1246e223c049947d0676009c9d987b1246e223c0498b73259a4ff40b98bff024a52c2015c17b035200ac1ba839d044a03a40158375004e03140159583004e) (ReplayFast.packedGroup 6 0x1cc41b087f1066e2cac0f781f3050a3a8c60f846f2566036c83b84cb0011020e0018c370106175459589d7183d009e0bd8097007602040018c09004e1d9c3bf8c38804f000c604888f0f7e1f8c1388c370baa502c9b98c1f004e2caa04cc00d0c49025e01d80810113000c61a40838006502c61b408180060032039c7671a1900f62018082807705f4001803d0112020404b803b259e000c3778ba30352218201ec0970112020401d817d000604542c9838906ce1cc415082710ece2384447823f05f21efc3e187e30fde0264524803d16fe1cb439588fd219e01cc3668cf70ce202842e283bf10ba05ba04cc0030fc60be408a85930e621bbc396872b21161b3437d86290cf6141c59d88fd00e6318405094d11efd02260be8003010200ec04492cf000600ec040838901122f5426180970e821cc41509243246e1f1c4078d79179a0c9c0528b171b761dfca664089800602041c4809700760d9c3a08731054209c43b388e1111e0be43df87c7013234242618d7919ee165c04480a516fd022639881f1297e01cc15280a10111029614288f90346076204cc003010200ec398823f012e02643bf8c6881330a8401d8081012e0d9c4708731047e223c3df827107121d0404c800309861fcc398877f1676110c0f894bf00e6318415280a10b2e022204cc2f90efe0a14453409782fa025c01d874101020e9c42c409782fa000c01d808107120e9c1b387410e620a8404b811501ae2f9413888e1111e0be4a4487bf0f860e843d0809916f607c4a5f885f054e0a8c15287091fbe53ec7f54099800604541be8205057a33cc05092b2812f000c3a082a10ef21b74682800307120e9c1b387310542130c5f2827111c2223c17c94890f7e1f0c1d087f30fde035c817828516f607c411994bf10be125c10e80d920a502060be8080812709bc5a2408182f600ec0408050811315f435c81cd04321fcc1e384ee8103000c5d980811966022448e8b4a8113000c0408cb31766022464f87af192a16040ed403d86fa0af408a810d007a06ea044c0031766223c3df88b3039a020465987410542130c35c857d12561fcc3208441011232542cb80c3040a123c07d87d08113136422a84510fbe249c135807f064e219c0ec408180062ecc1c983670e6202045a5826f03e202243b9828b051a312418983a129d1022600183930f7e1fb4819824927d63122040c00317660df40408c9f0f5e1bbc15e8c9518920284447858101121f0c26082131141022609388448103000c2be86b90986081c3aa8bb30e62223c3df87c7039a22cc3f9892b0ee218c446488891af2325432782050bce03ec2774051800632ba01dc17d000600ec0288be717ca387c9b9940b0be2194458b89cd08ce2e8a01dc17d0006014401d8271111e00943e18c790fde49fc68e877f1a4202044398b7c8103000c14294bd272a33d40f78ea28077014400182710702166444780250f7e1e0470f93730b6a1f8c32085f10ca202042338c6100762cea040c00319e600ec5bd40738fc60d52035c1f111e101460bd800300d617540bd800300a201ae0be8cb080a3000c0be8c951766223c3e1940b0f42275c5a5404d822a0af4086804d0375013e44b801302d90136a14812e807b0214097402b8f460d947b2818901fd00a61be81bb24b9009e320835d1da5000e256802b0b4a00f40148ae3007a00a49d88837000600ac013806b0aea013450380990b76198ca1084990d8a12244098092809b000c015803d00524ec403580b105ca00f40ac93730c8200a49d88003005601ac0588e4d1062516465b4029807a000c015802700a200a410d804f009a01cc3b4838904e6199c6124073807a05649b98641004e000c01580511c3e1af43598381009a4eb42cc8103066a053c014821b009e1ce42d28c03180a02c423182291802556c12e404d8006009c0158051007a00a410d804f0baa198443a9475009a1af42e982012aa5013e0158027009d0136015802715421da45584029804e000c0158051007a024c0268029040e502c11c80a703be14ec6168769180900a60018027012601340158051007a02243b480290f2a0544598405198161da461e404d807a000c01580270cda0134027cb310ed22c82026c003111e1efc3d1803d0baa19b4026802b004e09bc9d983e30ed22a82026c02701664ecc556403d800600ac01385a510b2269c0268241126215d41678051007a017c05380f114220ccc058804f0a82278c02dc0ab27f9013e0158003004e269c2d2885900a200f402f80f106660e3c02682410aea26ac2d5403d80a2000c015804d048215d401389a70b4a216418f803d009e16ac508886b04f648dc039825a80a3000c015804d048215d401389a70b4a216418f8093024200f4244404d8056009c00189a70b4a216418f804d00a22844053941f126209ec01e952b00e629b41994051800601340158027134e169442c831f009e017ca0e8761059e4c3c2e980510a8209b44f140518056009c4d388210172121a027c02b004e000c4d385a510b20c7c01e8821009e121c1c481cb12620ccc167812713e500f60158027134e169442c853b007a0b3a027c02b004e000c4d385a510b2208424381cb12620ccc0858a6c809b00ac01389a70b4a21640498121111e48dc435804d1422507c498848700b60b3a026c02b004e))))) (q (q (q (ReplayFast.packedGroup 6 0x7b2068d3b70dbe1a9481885348193000c3f540c5826e27748eb84232385030e00194ce817b522445288588177000c66a404f9f763f3420f8fce805305ec01d82a901760df402780c3005219f449c86b120fd00a606181f9009e00ec15480bb06fa02f413d80c5028204b40dd80290462195422f40c584f600ec15480bd03f20df4488867920fe00a4118816f0caa051c22f40c381ae013a05ec13100ea14d2027c0bb06fa00ec15480c30dee19f4062804f03f209ec49c802902c204b49c6834312f20992027c0c5018600ec15480bb0e0a02f41d280e902fa19f40278205053d031605d86b101760c9c06180bb029e0df400e803b055202f438283a5023e021443440c3809e00ec15480bb06fa030c062827b0192050409681bb00521fec32a85f48193088c29a40c580760aa405d80c306fa031409c812d037605bc2ab85e302d9031601d82a9018602ec027892d017a0e9406d940b06fa14d410f891101924a34102816f0b9216f406288a10dc2052c39440c3809e00ec15480bb026214d410f891100de03141be8e9f01861ebc332848f1b621ca2062c17d0176013c25f80d102c20a1407040bd80760aa405d8087864e243a03ec0032931013e05d837d00760aa402780870dee01f413d867d127200a40b080bd025a4e3205ec1f906860c9c047886904c901f609883f700f9021e05d888d00760aa4497804f03f20df429a821f12220fd4064816f01ea06ec1a1829d04f6175c425944e809f00ec15480bb06fa053c0628087009e04cc09f8139025a0e940dd816f0aae05b405e852d07be047a05ec04f111a02ea027c14f00760aa41be80bb28160314043804f0e021bdc05e850706fa0af434485bf064e0762074c37d029e044408480c90ad6062a05ec03b055202ec37b870101ea0d3c2838161018602f40b3803b055202ec380814f0d124cd42df92c301d24934390808f029903a61f694db03b1036e1be855509aa257c16b404f829e00ec154837d0176502c0628087009e14d410f89110aba0fd4064816f017a04d407a81bb01f21bb414e85d701b618fc34b816481b700ec15480bb0a6a0fd434485bf1326394421880d1864e0532067c003192a257465940c9822204240b64087803a24bc1fb80870e0a0e9408f8327087617dc39640c580760aa405d85a10dfa24bc0278141121d013e299821f1222135402740bb82fa502c42c80bb06fa00ec154814f07661684452827b0d0620b4a7f92268177000c01d82a9281602ec74f87af11fe1de436e8859114a522481d40bb8006502c01d82a910b22294a4480bb071202fc13880c506c2496a062c003186e31e445f862e817f000c5f240bb80062294a4485a1176630246588c9518921cc41b38393051a110c25381771a561e6c3df87c10dca1dcc3fe82dc8077000c01d800d82fa003205cc27f064e5384a2d908b03a902de4498c8481670f2c6228a21188214f48f1403b82fa00ea046ccb5169a325c49b8b48809b1ab434087148077000c004803b009a05ec604847518721d9c61b940b016501360018c35007705ec004803b011a02dc0268767017211d40018c7b139a2dfa05cc003011a00ec3b3804d016e00240cd8c7b14920a340d482de809b02dc004804d113202e2026c003001202dc046803b0ece4dc41898cf7009a09fc72e81bd00920a0a026c00326e209ec026844324860b6c684404d83f20df41cf804c816f023401d8009016e000c3a088591a520acc63b40b780761d04004809910b1023600180b71892002401d8051011a2d2c05f8c95024e1d0481987c30f8249fc428832708ea32cc37593f701761ea464440bf92f602ae71180ab116d02ee0018509193e02ec2618c8907e214f43ee87570a3102de001808d16960024028803b016e02e464a40bb87b2076205cc597062609fc35887e5037a4f5405f81e50092250470e9401013a123a05bc313015622dc14840ab906a166a046c00300a200ec004837d03f2066c44c827b196632542c080ab18921bac06280b90d661ae464f8593022a0af42818501016e02ec1bf84d1011a06bca5440b984f602e2062c671143102e634a86412976267c45840ab86fa053c00481f9073e255402880a784ee06f434b85d281331a0c1d185a68077000c0048099014e00ec05582e318f102ae001838b01562df4139800304fe39749ea8cd700fe4fa2055c003113233d492187c324fe036c72e8cd6807700ec00480ab0167011c12c8334814f000c65880990012029c62480b3008e1bac2f5837f05f206bc13f81e48167000c65880ab8076086c00440a7800632c4053803a8133000c01d8009013202ac690800326e21a1463c40ab800600243f38599014e31ec4e685b516fd029e70f93730d8e029632884668133000c65887e7196500ee001803b01060264a4485eb18ed0266001940b07021ccc04c838916f609cc05282bd014225746978cf309561ea466a40a58006341426192430f8e35e42ea8cf281330024001839702ee1f0c93f85d5192a036c4214097837a5192041c0031a3900ee001803b1a3e000c68e8009008e0e042ea849d1c3e17242de83c10dbd00ee0018d1f06fa00240a7894a801305f400440278ece30f2004c003007602640bd80030076009c006800317f225dc604838d024e09c40bc87c3246e1f143e387a10fde49fc407832b0106) (q (ReplayFast.packedGroup 6 0x8140b694e10e56422c37282bd035e4c6c6d782dd865e1ec416dc6711dfd0af627087d304150a3e15182bd02b50a2e1848de08507110c4f0427784ee0a2c141828f1e7d097612e841b081e436a16bc5c108e50b4e74a92cc859f00bc0c142bd816202b409a4247840e091a15cc207054602b456a40cf897a10dc395908b2825013e25882a3019e013a15bc2b113410ace15183d1015a2b1a158c73700aa562a152c2a5211e426420f9096854b0a9484d840721250a9620982a4855f3f447de84091f890a9e8d682d323290a962049090852b0a540c442a3815e02c412442a18afe32ea114c4e304510a7e02591aa853b1dd41f3804b02990a5e14b91c1238610948e24297852e474c20d91d6852f107c20c91d4852b0454148c76702090a3e145840f1e990a2e13b8283084a10347a042838852109c4a7427794a65494215841523f109b639a91d084cb0ce49fc425da1e2439c20290e084b70d444c142598b161f3212ac5250b9e15ba11ad523046909369a4924284932a0c12a8a8502a305449b78a73049229dc1c4824d150e490c3e288c5064e1cac84586e50eb256743388a710442530c4f380b884ab092453b81510ece2a0c543887d0f26167c5388dc914ea29ec1268a73126212bc53e8a7f024e130c422424d82a221f453882710f2629d445f8608849306040a84247905602b4575424589761a72121c34f00020b02053c0a70df20fea018c031030509060c1823f810200ba11cc5f30d3908ce33e88d30bad08ae1ff81ea8453107c93b8816822f13342c587390b3a1aac12681170ade18dc1dc84ed0d4e0f4c30b84f68007000c3bc422380061c6a10ec0030a8d086e00194c08433000c94d42138006215a107c003162d08360018be68417000c67a420580062bfa100c00319e507fe001854483fb000c3b841f980062e8a0fac003157907ce0018bf883df000c63041e3800631520efc0031891076e0018c7683ab000c63c41cd800631ea0e5c0031989070e0018c688377000c64f41b1800634120d7c0031a0d06b60018ccc8353000c57a41a38006344a0c7c0031a29062e0018cb08313000c644418580062caa0bcc003183d05ce0018c2682df000c604416d800630da0b3c003187105860018b7c82b7000c5b0415980062daa0a9c00316f505460018a80829f000c566414380062c0209bc00315b104d60018ae4825f000c555412d80062bb2090c00315f9047e0018bcc823b000c54b41158006335a089c0031a4104460018d1e8217000c5f4410980062dfa082c00319b1040e0018cbc81ff000c60940f980062f0207ac00316a903c656880af193103b63b38b0481d3322c06dccdb0ece3372068c65f2959033e1f3933d00963bca064c73d0e7e0592061d5091b3902f619c92e681570a1449d824724b10036001800d005101b637583931722090c50c405b8cc221d44a988e912ad00be001806d00fa05f4023802900760aa405e8b4b181232c41b58731005e04549268e510d9a054c35f8e371c3a32cc4968397259a016c62487bf0ba60a343b981ef04b2247c15b402f82fa02f40368029008e00ec1548003193e30245a5802f274a26d402d402f800632c4398836b19660e5c96687bf116624ac32088dd18920a343b9820d0412000c4398bb304fe00bc3ef407d82fa011c014803b0552030c926889f00061acc03e8b4b196202ac64a407d937601f2062c27308c902f601d82a90052011c0be806d0179030e036817d008e00a401d82a9000602f45a58c09193e32c464a86b9015502f6043807d8712237403e8895000643a203ec00300fa1d9c524406d80760aa4301804782fa00c6023885900760aa4023802900620be44e780c9114a016c89d806c80b7000c5a58c09196231245d9836303e20e3c398828d205a4ff2023c03102960504014803b0552011c5018e1f26e6016c72886c3115e02f4a0a831c817b251c348831d0a6a18740f3405b9c3e00c450183810b320504014803b05524edc912818d0a6a016c94685d528a9016e00185991c3e4edc1c09225031a00ec154803102824dcc2f886df09a6053c10f82b91406028401482f90baa0c3c05e80ed0006327c6248c950af6016a05ec0cf018601b61c4925a808b04dc4ee8045146a10748f7404588525552018c00300760aa402280bd008a2164014804501a2051409f803b0552273c452806d018a493401880da818b000c36e8779211a452473e90d723ba221c5bd8caf018a30d2068c003008a00ec15480bd008a00a401d82a901a203a406d885881d3000c926877923b23cbc8ee842b19a9036e2d0873b029e1b742c98115099a394427885f707720cc2068c8590006273c4528031249a1de473e8b7b195e0a5c61a40c58a722f92018c5a10e76053c36e8593022a1334728803107ba1ea427883b90f9e4cd40b74045800600ec1548e1f26e617c406294890266175406d814d008a023c39380d081b7000c9b980c50ca200ec15494890266387c2f883810b32058408a93b70dbe063435483fb043e0bd417981c3068a035c3ed40c59c3e4dcc2f8803b0552031409f814503c6036c06888af1ca1036e04780c581d203c409c937303c622bc06d8691018903c62ea8e1f029a44c425f80c5818a02ea076c27316f503a69b986510baa0e0401d82a901b61a44a0a843f0d4e095206dc029008e) (ReplayFast.packedGroup 6 0x4e2c2df869300b64dcc9398307109e12f41f2827f06221cac382959901aa089c11b812b25b203fe07e899502ba28e415040d586720cec0eb85e4816b3db47b085111ee1029635e829b0aaa1d2a02dc695009f1d0402d807d009e01ae32d80a4809f02d43a0805b00fa06ac183884f023e19c434e937304d6035446e83130e5a1cac36381370dca230c2e2806b0c7609dc03f828503ba022c525916f2a6a0a5c06582ab009e05e206ac11f0d3a09ac9b980b50e82016c03e81ab060e213c33888dd06261cb439581370dca230c0358277028a0354152406b81fe04140e580fd035a03e40358395020219b408140b5823e4ef43a0805b00fa047c30b8335016a19b4330947510ea165435e81650c760c44246872b2aea1c148af40b58c2e1d0402d807d0356047c0ba80b50e0a293448c41758e82078c02dc05b0d1a198408f935b02ea538409b80d702fa07e20bac05b02ea1d2422d41758b161b44a23405b823e162c2d8825305fa45ac94386bd06760ce402d8327011e10f4395929d1c4a0bbc9fd405b8b164a1c1ac8339067645ac09b86bd1c424dcc08f869d24e616c412982fd26b64dbc02d90cd0ce20c9c39586e527f60974092813f04ee03f411b812b02ea08643e287b1118a055c3ac897484bb0bbc0eb8277029a03f411b80fb02ae1ec410cd237025605da0fcc0cb01c1079e12e81e6803f2e1c54f8b1f17ea007c5f841e7a1e2437420490e2823f1a2c9b98741023e01f425d935b097a00d411b927303f21b1c1f281371ada1a3c10c91811e36061c00893a703cd08661138ebf064e516a08fc1f90d8e04dc345937324e61a3c33894d5109e086425d935b097a00d41f2823704ce047c188872b0dca04ac16982e884cf23748664237857216da08fc11f05da0a9a035c0f901ea01ac08242198d1e1a2c9b994d5030507e6345874122d6078e03e815186261cb209bc6c71361045e1c48cbf022e248407e411782fa02ea05bc17d01f900160d280fd06be1e4c0029249016e06943988793249203141d8859f06be045c5dd888f04e207e491b8b53101e18241d78c1105f211da08bc7932492248205bd4091981001607e936f03221e4c062800510fa2eac5c580b704e64d6c58740b783222eac3048025102205ac3d1811726ba2ef2002c25309464dbc0c88793018a241c335800502d604dc600950b016d04de483935b26de0544138813682a32c8c51e8c10826f1e4c06282fb0c5e203c91b838d032200940b594e704cd03f609b8181158a2b6c10c8add03c64d6c0a88adf04e6490c43987c3151e1e847fc80fd15a9086609b821903022b1210cc21903c604da10cc76715bd078e11b80c5034a2b5443e8a8f111e08643e18add0f42078a11bc79315b508661c98177246e203c3e1927f0f421efc419859f034a2b54a46859b0ce229e423492b9158a0d1413892b30c120a140509259154507e644787c50fe2145452080c483c74d6c4eb82488367110c3cd40c5818a31040c081e2818b03140fc8c50818b078c0628c59034a188a062c1b3018a316a0d9c38903c6315c9b78bf306b6241c1d88c51066a06ca0fcc1e302fa13a455a41ef87125022062c1e307164d6c59a835d018a31440f1817d0367502455a40c583c61624062876718ae3164364805b0b6103160d981e309764d6c62880c5166906ce3b38c5883430fa47da83e6831f45bc2fb81b309e2111c1f4411f87de0a9c20384132311025e1cf8096818719bc34a406d86ea51c2014c66900da063c0148371050e51c403e81a1064a51f4402810b07061cac37282370e82199433e811f0186017a0d0c371254e02fa0c7c371050e51c40fc947d03b501b60148371050e51c403e866900da076c0e694d9098e20143df81ef0f46199469b80a1017901b61b8828728e219a4014807d00da0444a6c84c725421efc0c7820080db19a4040802906e20a1ca38807d100a01b40b394d904fa1efc0c7c9711ac901b61928371050e51c410c823d00fa00a42c2836d00da06840c790330f7e1cacac488b321161acc3a393fb0c820cba0d0c07d034217d432a893d017901b61b8828728e201b4014c081057a00a43348142857b0dc4040802902420c94a3e880b023909f6263817880db01f41b68325072a1d04398872b04fa01b402f427d8dca0a1c33e8237817a028416e8d3680e70b6c197404780ea457a013c27d004e24dc1c480730d72011c1d58b0280e7000c13e89371a1608dc67281a500e508de13e89370712011c57780271a160d9ca04402780060b3c15e8aad18761d1400180270b3e08dca048dc918410af600182bd059f060449b42bd874e011a13ec181000508de1c58387187a4e1c5ca420b852206220b6c17b005d01f60b6807d03ab560c120407d810207540bd807c83ab05b4040818306ea0c841448a2d04fa0edc1a281d509ce198c11b85bb103e082c4be9225255e1a241fe93dc841713942a985550cc60a24190827d145a114c4e284a5097d07560c182890642032c147848301ae3d9c0d7c0bf04de054a0b7c16b0076060a0a7c16f029e542c0dd416d810602041678327035e08340b684df0e56044c372959c82db06bc040816d051205ec1028365064e07540d190330f7e1e8c699872b2116120c1058a2327f6272a0d7c1d5071e02041938475122602e4040847502260c9c489816102f6))) (q (ReplayFast.packedGroup 6 0x16241b8818281eb187c2e5842f01c201ec06940e3885e4c4c070409580ae01ec07180950cf200b200bc61f00f6005a071c1cf0c3e172c8c0842f1216100c03d80f901fa038c07a905881fb073c30f85cb230210bc485840300f603d478440f9839e187c2e59181085e242c201807b205603d62d98883210a4c8c0ff40e9848e2d9a06dc2731621033e26692eb0add0116022843f00090316897822a8177000480d933108d6413a05bc3f1000902d64a88268816710f413b800480d7089c00240698bae02f2017c17b04910016002802f00d6323c0c48069034a320a034c02f000a01ac64782b50312167c95c867100d203f405980b5191901ae0178005018a02ec359806b005e00140c4806901fa02dc6e4855d25fe4b3407d91f48177001401780bb018b02cc64640c18b3a13341758479079d02ee05b806901fa16141b6802f000a06246e484bb259a1efc3d188b31a6e1d1c0508a54816f00bc00280691a8a03f44738d3680d700bc3aa80b701d200bc002806b190e06242488005005e06242c5839700d203f464185b5042e2d0a05bc02f000a01ac6438069031202dc646936f11ce265205bc005005e06241cb80b70922320a05bc069105203f2035c997005e001464280b7018a01a407e857f0f464ebc5a1806b00d2001401787a3132a0ddc182818901fa4dbc646924b1a6e03ec6a292512662199425d958c816f130c03480fd0afe1ccc3759033024e28643df87c10f4a214424b851e816302bca3f402f830201a407e802f015a0da405887bf0f4634dc69981152b06040a058c181259a04149fe888f018a026407c40a5871e5022034c17b000a05f40c4402f805203d2002c06b00d2029401780b1000901a605880bb005e01a45e3859d04e200546e48cdf19860304251895b016d030605d802f00d216746e48cc301622f1c13885b10b1a1c7c07e40b1805e21f405d80cf19860e2406080b1094609cc32b40b1817602c466f806905fa00ba067c02f0176124403440b1817601a4017859d0182372466185810c9602c412640c1819e02ec01780690b3a0e9c06d935b01d2372466192430886129c3e1927f291a126c33883ef2996030206dc0bb005e21f45ad40cf90fa00ba05dc76701661d5406d92cd246e203c05980bb16b209cc1c58dbb05f2033c4398bc4819f4b343e187a1016600bc05d8b5904e609fc7fc8cc10976091434d865d2116174a05dc0b30ece02ec5e2827b259a02cc3b3802f02fa03f43df87a3276a092c66040bb81661d9c017817d01fa53643df87a3276a330425d8665138902960be802f81020e9c01780a5017502ce00a806a814b02cc07e80a504e6088c80587a300d6204430480c5019e0e1c9b880f8819f0294139822301fa402c3d188110c12031403585850e6202cc0568dbb02be4dc40f880f881670e9c0598294814b029405dc1150167005405d40a580d603d405280c5074e1dfc10540a5844601ac1ad82fb0522066c47080f880d702cc66e80a500d6322a059c0ff01fa02cc65f80cf017503fe05980bb02fe045c64540cf822e322c23481910ce2336c05ac36d08ad02ce0d280ba814b060405d406b814a2f0c13f806a814b02ec3aa80db26b628ec5ab406b8eaa4d7c3d880db0176045c03585d50976198407e887b26ba331a035c3a7022e01ac60a406980d23372035d3b101d101a60348c8f19a600ec07e806b06be0e24082801519be502466185891b92157c92187bf0f4634dc80580a112d62d6a035c35f0712041425d9409198501a60c0810480b7155489e404f8b3a1c4200ac3270029007e18e916a802b1d0402d807d02fa0604034858b26b64dbc027929921161cb439586c7003e12ec1f280b500d6049409c9075027e089c11b801502d6238c098865100a64a1c069835901fe02943d88a2912e90056284847b002a04aa035c74100b601f4395872d0d8e02d40349299003e12ec1f285ad02fa4d6c06584a30dca422c0c0936f009e033c0b588c308f604dc0a6807f00d61a44024406b8e8201f42c5935b250e1a541ac826b02a20a9403582af020211741c78a3080d714f4035812701662fdc62e88db1571054611b942d01fd04de0a287d503d1033e034874100b601f42c5936f009e238c3808651250e0cf431f85650a6240c44cc40b591ea18a2035c06b21c2101c873406b8426104c86d401f8e82016c03e872d0d8e1cac845929902fa0604034935b26de013c17e806b0d361a4c129816b08f6230c1f28641026e033c11e80d7016a079c00f81dd044d007e14b816b03d205147f6801f054902d611e80d7019608dc05a4137802a04fc095d3a703d1033e027869b0e82016c03e872d26b6033c3ea9490819f013c34986410d3609ac034874100b601f439686c7253201ac1f2872b05fa230c845825308f606040b5817d26b64dbc0f481450172035c7f680cf018a2eac0128b8a819f0a9414b81e7003f0aac093801e80d31d0402d807d0b16013c25e894305fa01ac3498651064e4a64396872b0ad201a4067411f9dfa144c775410185462b840568b5c814b032c11b8f5e80d7013c4b0405b80d60c4c027805b28a216d42ab903508b1016e052804f00b651d43c0833b06720cf498c810102c9016e02d81510d8e119a080c5c506260714178405b809e016c9b9858b065e060a02dd3732716060c027928706b2) (q (ReplayFast.packedGroup 6 0x12f4017410f8b0e23bcac5410b96da06fc289850f21c503ee07d810b0a26145c825410b9aa23fd207dd05520d2144480040e39f86073c7e740b9800a06247df40a7814e02e482c81c5209902e60bc81cf2091029e82b904b0392418204cc0992082412c0d590608133026481e8219209902660cd81cf208501ce03980050312410a039d04104464182026cf6b1ee208647b94047807a3f447e3819b1f7d00f601e8fbd03563f1201ec1cf04323ee201cc181005f09040bd802f028e090401e8047007201f401780fb0242492c3a08139014e273c0264039808e00f401c4047810200f4120802904d606bc1928482807b09ac120802f007a51c409c8384807b00f41378047017d00f6135824102f601b401780fb005209240b0924b0f6248dc447820f005251ac04c8108805f090401e802902a6090401e817b024200f4017807300fa1d0405f900b0f6248dc05389cf0172017a053c7b1246e086c0bb4073807a00bc120802904d605ec03680bf28d602640f981130212402c3d89471246e0cec4fe828a807b00bc040826b007a029c023c77f04820c9400a802903fe05ec107811d02161cac1cb86e512f601ca01ec241064a0204014826b090600e6120839b005205ec03e82590e620c94040847529c21cac023821b0d661b9401c8249025e07d40a1828d007a265c4598e230e8e04d427080e2807b1904104832f0ee619c446087588073086c03e87310102161401c816702120734056828d007a043a01cc08100e600e414792cd09c21efc0ac87a326ba061201cc0391a6d01ce056900b0073043c3d8864100e500be120802904de223c3df802f04de09040148081030a0d9411e832104d61e8c9ae8d3302b2056cac181611a6e028401c8213029a022c0a982bb064200a4395872d0906523c1df87030e0a1bfc1a08b8f0b46063a109c3210052054c09f896904f1029e18980a728c107fe0b0826f041a28b4a35811283e751ac0a1404d8052054c041805f012e09bc05f804d0242402c3d89237017340cc0ed404d84d60264026409780760aa2033c47f01c101969ad8b4c80bb05cc0f984c310a5013604b8b09009a3782023c0b91b220faa01ec2090f7100ce0198f2703a2464a019c1c503ce3c9200cc01903da006478c910d00660624887403380323c640a390710066011c852805d221e00f48ab8212808f443c033888500ca011a033c0191e32443489a818880cb006478c8033050d011e42d915700323c648868189008e44040ff803d0a124a740309108808f006478c82d5221900661488047086244248878605003244340ff8855200a0064032823b0522089c24a80672006444cad19100808f011c8834213910a44d2023d10f221a05141099070803301942848fed04760a44886826d221210c4023910f220e444c10986011cb241c47c68019214a2464803426d84da4432032c291221a10cc21a910f2212441c1099071052a4434148910f086a441c21991090c0a084c838813b214a07fc032827c852b4434288813b21490a4688682912212073c8874291a0620a4411d910d0c3e443c8808219027e441c8528925222217740af814b22090a468868179221d055e06f92d902ad09b6288826c80b7016c09e4287827241c213ed179044d09ee2f08605217e4f9a13bc15505b24ac2136c13f2149090e05b805e833b067412191cb0a2e476a121c51104d901c6121807084cf12f417e425d815a05b410240e581ca4fc43ce425b8e5a1cac126869a84b30db41b58248849b1a942ad42438486111490f424b80960682123c55512223d7409e40e7815e129c073879d0f3e48dc3d18245865205da066c587019903fe2ce80ff247d090e288850f21fd08de8c49197033646b211ad187039e460a116d1d9238e066c8e741ff880607fa115c4032021089e20183f2800b108400242238846001210cc41f0009085e25580048417107400241f9883600120f3c4270009078e29e800483c3105c00241d1882a00120e7c4130009072e20880048393103c00241c5881a00120d6c40b000906ae20480048337101c0024191880a00120c4c42b000905fe214800482f310940024175a59a0c520b4c38f172103a641580e881ab078406a415f8c0e0b9a0a8c35304b504de99e8234825b0c9c841412b8ada05a2004c23d0011034614280d082330d04121411784b2020208ac34709d5041667d876719f1040e5f6876717d50406897804481ff161c2ce89bd099a562c30d84ff251a00440c740fd82d6064402f40f9903e3c6a07ac4190009038e2be8585025902760b5938b00bd025637b88d280e3483490190ed0a6a144c0b5807100bd01ee3ee80048047000402b9181085e07442fd861f0b96073c04a80e100460fb4071800d0e3a187c03d80f901ea053408c809d09e6005c07e40f5827203d42c380fd8052060a07ac501267603d207cc4cd2625038e01185fb00ae0fb4000871d0c3e172c8c0842f039e0254070807b1c3a020400b80e301eb224427840e390024c4a011d181085e008c2cb80f501c6020207ac16d004717ec02b9181085e008c70e8081215e038e00b85b08047000402b871d23020f5c30f85cb085e07440e7809501c2067c07a80230136027409180e30752196411686af06ae54ec02d824081c710bc070861f00f6038c07c8529029903e6240856f0392) (ReplayFast.packedGroup 6 0x472003c00710fa0204004807d0e82003401281110b1e1a0c1d184a302da04740c1828100521f2c1e2855d00560cf4a1e947b148d00ae43e802f00fa3dfc5c6925502a50026003887d022202040b682150305001e003817d0056001c06b800d094601644c8816b016e371482580730012110c3bd849b0a1a20f442087a50f8e160c4478a8c801301cc006802b00b205ac05b80071322035c82581e31b86167c25d84a3158e2eb464b8c91111e00541d880090f7e326433887a3201634dc95c875b168a028414286f500d101ce015805902d6003405b80071322035c2cf84bb0946490c3e187c124fe214403d849b0ce2152c2a784430eb60f0c372851f024e2e7c55b82710bbe40941428b3680b3001c043859f0976128c02c838900e62f3c1388d2f01422b9c05680a316c64d3c95c867b01a213b2051c0a1010e12ec05680a316c501ce003805924861f0c93f87bf10661e8c04380d70b3e12ec9da948d0ce24ae419c8345014a166c1248a9924861f0c3d08389001a128c1388d2f20ee0284039901b11a90296003859f0946110c695870d0e0e490c3e1927f291a19c495c833901261efc3d193b50f420e2454d827113ae34bc12480a101470a1405140938b1616e202cc007114a00ac25d80a500b22eb45468b9b176e0e3c35b87d31711016601580070976128c1c9805919324d6c04982b31a5d016644787c324fe1efc419802b000e167c25d800d0946110c0d989df093619c438692b9067202a42c580588153110c56880f10b06039c0d68460814b001c452802b01ae167c25d800d09461cc40528a8d158e223c22185810e8606cc3df87c30f4a0924338883324fe130414292b909360b1405190170142066c23040a5800e229401584bb06da02a45d680a5173502a60038087005612ec1c99409192d028e2cf8339068a02f411886550d1613b43ad405991ea0632015c181000d00262c3888f0f361f0c220927f0de201ec07e4007805e02040b68007001a00940c1802901860a2406b80090b1e408c6da846b0de2016405b8321018a4092003c00d004a0f240038029018e060a003c00d004a128c088844f00121cc41e484d9005e031c08e82590b0a49540408929041e061405480a30726223c2ed87bf000e1e8c459802b2496208c0cc83d50bce1d1a063ce51012d00260068025094601f40c988a502c208340d1826f072600240a1811c81070a7c07b405d87da011201dc03b004a0034041874105120204014806100061b7495280da804b00ec0418741018e00941448051805e020400188d6807701440b74025805e020406380830e82014402f803b012e1dfc08e805d004a14ac0e1405d8102031c041874100a2017c05b805c80771dfc041874100a2017c07581df0076053a075c0c701061d04028805f051206541fc80b72329031e041874100a2017c0f181b1012e00bc3bf811d0386020481981730f7e00943d181bb201600a40ac4083810601f4063940b04c2060a063c07d0422020c063818a810701f43bf81d500fa03ac041411582f60472075c3a1141a014447a81150dd21a0c06b8213044a196c18e868d0c8a1d7c2ae80eb12aa45ec04780e0844b1a749b982890305084e1fc80a683ab01f45068051001a0fe4088821303aa020a109c00d00fa00549b886e300be058410680d70d1e09bc05b9024842301441d3816e80a30144452807c80a302043a08051010e16849c382890dba000c06dc0d7005e40ba028c8a5010e05b408e805103b606c447d80888127036c04941af82fa02040b6415b8422056c0d781cf23cd08468f8921903564802104d1b3233a066c8c742059e16419400290448403184413b41ffa586230a0feca4f09e606a62de81a900364a320fac223208107ce0f981f5039e07847a741f59e86062490041f39eaa48640e8920683e307347a78f3904323d520e6c1cd23e206248f941cd8446001490c41bf8416079c8f841af82b647ca0d4c5bf07c211320b3c35f06ba0922097c30f029904860408587026616bc2c48305053a01140408133048d04760c18029024200bc08e8289010201841cd947b067a059c0fa86b1103a085ca15807f0042387409a411d82ce07d408e838d010204bc146807d0e6200a412494bf0f7e4ff20b3c121002a08143988289077a0964124830d07320c6401788dd00c206a405b8167023a035c0f88393111e4094461885e82cf4dc40f9415b8432066c9034143815a34ba09ac237046a06ac10c919480c3005400680612b1249c434d863517260932088c00d097d030e14780cb0512035c0178f6680c3003419295890d3a18d412d94570ac5003625e8061001a060a030c00d097a08fa006c28900c223b409a8289001a12e406584bd051e3ebc03083091f4a0b341d3901f2269018614483a7001a04d425e84b900c21d5406180cb051e050c7d740c380c21d5425e807d0e820a240068135097253d408889cf0d0634a48dd92fb0185044606b815a80c305ec0888289001a04d425e84b901960a3c7d7808f06420ff40408eef03da41cc70e8fa91f4e018413d82108223003425c84bd026a04442518166831f023c144832103da3874938958908764e9c06c93d082cf0a3c10d8d2e82230e6c1b9822502a608042328110801b12f4014800c82b70e9c8158143a26a07f44328882801b12f40068182826b)))) (q (q (ReplayFast.packedGroup 6 0x4ba055c0850116052c0a28061011e000409f81af0d2202ac3b184a300fe001c49383b518fd04be06b804c8157197c0da819f06ee02ac93e82c104be1bb2030c08f00c104ae0cd91f8824300c40e7821923c10176090923b00b904860d381e880470a1401140b1816220c441c92370f760912087cc9701ce2b3a064c0931eba206a033c067011e032206fc4cd022103260338061827e024c23e80608147028c030402383d6008c0f64067808a019c049802900c202a40909337029a04cc05ac0b3015b07a40f6827f20e5019e0a5812b282a024c02280b30be60fdc064806707b609a46f780b480cf0c6c0a580450be604ac1938141282a03940a381af012602b42eb828509a614cc087911f00ce0fb2056c0450be603940658e49145e02b41f6847f004e037a095c14b0052011404980a92a45049e049952c81bf3ddc82f80df1e19048602a900e823b024c2784031806247a48f181c923dd00c601891f70356483a018c19103f247fa004c031001101ee03d8008804b00940044117ab2a002202dc05b001101960328008822b099c004407180e20022089c13d0011033606680088223451c004410f821e002200bc017001103fe07f80088213124400441039486002207ec8eb001103de0d0800881d70adc00440e585fa0022070c97f0011036e519800881ab264400440c7a2d60022062c46d0011030e4a68008818321f400440bf834a002205ec8b5001102ee1298008806b00d400440adab160022054cdc9001102969ad8008814742bc00440938b3a0022044c587001102062cf800880fb0604004406b89760022030c5b10011013e2d78008808716b4004403b8b160022017c589001100ae015918704463ca2015c18904323c8a014c2eb001100862de92ee803309ac6b4400b887601aa004c2410042002c0048e5d005e002c00c800904820a2410b800112ce090c8c9400b80fa002c014802b043605dc3df87a3035e013c08e402b8482008403e8741001600241cd802901020a2401d8683078a1f2c9c2869923764bec2ae85530abe19bc0d7811d148e0edc19e8b9700562b5c10b400b848200240148081051200840c7832308ea00bc10b86350d361a7481386810a6e0122004c02f01ae0904010802901020a24813800900c2085a004c009017e0e4c03e8731005202040ed815301122404447400984820a24010869d035e035c12080210512006400580e10052030c017830b28e204fc329865d1ece30a400485c502a500661308240801702044a480a101ae09040108029051200bc0bd830b28e240848138019023a032c1ac844f090a408c02185ef0126082c030822b017e208c1c987850016055a049d41101ca0832014c029048101b60c49196809f402c0a9403189aa04f200fd1bd236e46cc8c781632111000e8e391dd23b208a48464001800200c42668003003e008497e401f800600c449681330b3a26f4aca82b10e6e46047ae80bd069a02ec8c081e8800304cc49680310006013c000814b09ba14d4389813d0aca051405281810b3a06bc45283491b92092c00f80270266052c26e85350e26000c0188349125a08b403682090d1e1a440eb81dd148a17f4481406d80fe128c1d6898f124e32da027c1af0042060a000c001000616bc0d7804f061e01b2041c0331ea101b62ce8133029a01b409e806b0aca159c041406da302246c946404f800216741828be1251a3724aa1806a8003000c2d781810b3a06bc4528031125a04cc00d804f028e541c08b881901ae3724aa1881f00d6460417a834d05861484000856f04ae01344c78205020a040c0578677160901467ea80b91df5013e099812e8067009c7888f3b04523d5a001c133000616740be82eb009e016c2d887131eba1624090928d0022541c0d08044800709044528031069224b40998399061606040148003099a0a2401783b7201a30a48c088cd0e26154c2af84fd0a0208e4527814504d21a7c01985611215000e028830b073202041308289005e000c8068f2d235246040e5919c80a30c2c26e808104c20a24017800300a246740e291a8807b00f47e84031925a024c0368305061600c2036c093125a028c1208289010201b436e40a3812624b409980a9230214d491f870b0e26154c05185b906ea13d2054c09302660a6417a870b0e2602a491f85530b7224b4051c133247e154c2668081218e028c27f40a982660bd4389870b069a0a6449684dd029a046c27c80c10e7204ac9614093925a04cc2ce80a9015a45fc91f870b0e2646049468011017a053408d829901260306a7d81e8817b13342ce813322fe161c1828a47028e030406640ad861e02a4099814d02fa44c4035918105ea1c4c9469507057e07a2054c0bd0266052c26e85350e261c2caca88a5125a02a418e8093244a0cec05640bd8266052c26e85350e261c2caca8145114a24b494486dd0b7e17c41498493015b378434480d50d2902a61bd8092814b0c140a287ff058e0ce40e981c681470514035407b84fe12ec31a825a80e7460430c4069807a3f1a02cc03d1f7d00969ad80150ec5008600384a30222560c040802f00520094010810924aa0452004c0ad001100861cb84a3000e0444ac18081004a00a40178289001a361403f81af023a49540a98021295238748c08134804b00a4017811302c209743ef4009835e) (q (ReplayFast.packedGroup 6 0x1401d80a5035e032c001800b2302006c1358025025e00d413182cb00ea034c04d881d06721d3c0db93b68037003c001801d00f5006634780c8800b0014001800a800b0014135807900b6006436e9517001e460481881b6800b016c03c80192a2e01ec035800f0006013c005800500564a34347801b0262008439d81270f9e01dc36c402180f2016c00c86dd001e545c001800b251a04c40008093270214cc26986d90bf20c6c05640198006003c03d8019003b00ac02d81af0d1e01ac03c805500d6032200cc00f0006002c8c0807b00d609ac00c8021035e007411780ca803b000c005800f230209ac03c805b0a1207ac18d8147004e014406e8082803309ac007800300161904046864104d6000c005807b00d6003c00c81af01f21a5200cc019001e013200cc64104d6003c001800b230201ec035807900b614240508095035e1a5478d801d00221d8c00c80dd2ad6014c019409584d6003c005808da69a1a52043cb03281233e203dc003008901e604484cd09fa037c02d800f0002024c03d807900061ce436a80050ade04e40fd821e80f7037c08b813b001501e606f811b00b6022426684fd173a003c000809320624a340028045003604c403c806b006e432403bc98b2585016e084800f00b6000c0a080678e560364005901b03d207b413f88a880b7000c0078327029a016c13594a929c24604898800a80b70c9c0a6800f00025384898802b00160a143ea80ac80af02e40fa8fd080ab003c03395230d2200aa024cad101ce3262007c00f064e003c0068093015200a403381af022a012406d807d131e325c18d8285094e0232024c00f0282003417c80e500ce06bc04980a900b60fbc024826b01b501261c492430f8648dc93f880f075e27ac25389b8801f000c00680b3008a003c0a6813300aa012402b80ac80ab003405980450bf602b2024c093001a028a007c0930152000c006804500520154a0a83ed0b7e01dc4528049001e1a24128800d00ce1a72007c00d001d01264528067035e01243d94077800600340228029266e02d2037c11f1de900fe025814b007e45bc396403f829600fc03783e100f6035c053406f80de000c8a24069899e1a94081403f809603cc1f486cd08b5001601f80691d8e001474840698312088c745403f9ab2355410c8d48804307cc01083c903e1008604380211daa00fc04a918122ea00bc03b921903ce48542358069020e03bc772809d0a2643ea077c61100ee1424049856f0a4643ec16c81550fb21eb4431812902e2427c8989220812b021c0358095007d021e0108ed500ee021c8f94095837e47b2043c9af0126021c07b801300224a3431385bd07ca13c4075403f9eaa008603b80211e72357c7a781791e9600fc7ad91311e1e03a4017846b00d246040838f21012a1424049856f0a46272478b40e98bee06e41f48013002226bc313811c807f3d3c0bc8f4b1abe01dc01f81070a4e01a4055c61b1186021c946801101ed01a6017846b03fd00fe7a781791e96357c03b86a1007e00bc23591811e42025428480930ade148c0348f16812b027477285131e2d00fe6af807720363c744d284d9007e3c3c4d78093010d008601081cc810f07f43ba4021831200843c89062804306240bf92111d9a01dc0498021011213342b7846b035228da010c9a5230245cc04985091d9a01dc017846b0ade4b0c291810721ee0b640aa87d90f5a04a484e906300aa0084165407380e63d140e78f5880e707440c4920880c301847e6406d92ae02a2034c6a10401018e031806903a201b2034cf25039e3caa031d1ad1e5207848ca403d9ea6486c0f09204803f007c01e402b805646248d680051e5501867e281c91fa100c61f280f307ce16f412780b280130024018405980fa05aa00fc01f23ae066c8e2401f87de06ac00f403d807a4732029c1af24fa048a024c39f0c16071c091403da37e08648e5400f80ce1a4a004c00902f20482004c009038a03d48f24009825647aa001c109011e0214045813f029605140d7807d01ee0184001872d0e561c04004802d1eba003c101803d026a1a443478052807b1cb4395870104060054049804900b2018c11980cb007a066c034405984d6021c05088d101d20acc3b382a304e62d92024c26b0e5a1cac380820300b2028446880490565016604980630466032c02c406380a6270c01a400f8e563d7400a80910e021cb40498095010e037c28481d9263616fc2fc815b001e075c34a8537013101261d691c5003f470c0e791be801304fc004400f803e01240cd8219239a439c84c915d224603bc031800e809301248eb90f5213647fc31691708093179c0d591cb21ca057c8ad401f8092177400f914f2386057c86f4049a38a424c870911d22a24794168887e803f073c2ee91bf21b6057c8a54003815601840a2808f011603dc000813f029606bc00180a50196024c0128035025e032413f9387009207040394003815601840a2808f011603dc06f814b035e01f403f85090dba044c0138003028601fc3488f5d027a007a0a1c691026a04f61d6810e82270514047808b01ee0184000813f035e04f429a811309a603240039262827b0184047808b028a03dc0d7818701931a54142827f01961d8c097400989aa032400440ab80c20514047808b029606bc05580f71386032c3b180350442) (ReplayFast.packedGroup 5 0x1f40088c972486001c3e1800919f649fc00786eb093e318c33b8041179d0046221807d016e002c002800300d6128c00080070ef6002424d8125108203ec3e380d702ea09fc9ea400f80e600f2004d01b05ae1c645278041061e4f6c0a640058002000c0358005064e1cac39688c3001644c4033814c800b052c001806b0e5a00140259358800b000c000912f003e005402f809700d6010c03e8145011602140028009026a003c02381970131003e00a806b014203c439882b3040e034446881d90222134426d802d0122027c06b823d270e09d4a9e87f50fee1bcc18082ff098a05a450c863303ed002614280cb0566011a002c001225e0eb409a827f01ae0262001c0010006001401f814b00120bdc39540058006000405988c31a4d000e0008003000a052c0a0800f008a45141fc90cd135e004434980bd26ca030c9e98b9c801f00140a580b2800b01f4002800f00020ffc8a283f9225e3b9400885bd004607a40a692ef02363872007c00102d6003c059813f042e042a007c0050166012c042800f017e000416b92ef0e3204340168003002609fc0eb80d7225204fc5224013800a02cc025800f017e000416b92ef010a1c6408680030916199432984710026079430e81bd0ce9004e059804b25de00bca79811b00d2059430a869a801f0014059804b001e000404b8003003a0fa2007c00300c2038c0e281791f8d001600081010011000e0018005032e029a002c0b30007000404b89c10002025c001881f2289000e3328001219a1a4a000c093015206bc02d801b00021d8c0014001811200a42668005001e406c02d800101260544009810301d604e42de853122fe00dc94680ab103e0cfc46a40138126133404481510052406c89885f7019a209400988d5067e0d041dc80e9019e095407f4003803600a406580350042009c0038005001e44c4266805b0002024c0018031006e050408c4003801e0014001901b0002024c0194027800a003c8988003099a406c02d8001012615640138031006745fc27b8141015900c689880cd00260224a4085c70c3611342788d891b1a073c6cc4027800a016c36a90c70f9d008600184cd000a003c80d80010126040c09c8147015a14c200dc005001e406c02d80f303721dd499e9523018e006c0108763006600c416480268063008495d8035006100ce77d8fd503123f62010d523267a406c09b826525761a3c018401b800a003c1f2933d00b6006c00ec0d10ec5006e007800507ca16f41f38011251a003c000800507ca016c4a281b92a46031c2de933d01e6024c30c81412a86009c7ee8efb1faa08747e5400580b6003c03c807b00d6))) (q (q (ReplayFast.packedGroup 4 0x20cc93f8583015e000c03e81af001a002c02484a708860a0c03f84390935002e699835900764a1c32080b080130024001807d035e003465b8acf072e002c65a836d0b0a4b648058d9d02ba2d3464b80a10cca01b2005c00300fa06bc567800d01c201941b4817728121efc64b87a30d7636bc65040098006003400480e1014a023c0028045002e002c0f48e1d276220dc02e400b8006003400480e1000a005c0478045035e02940b382f902920e249f2826b24b500260058003035e003400787671606004407e92cd0f7e1e8c35d8d0b1b5e15fc5c080092a9d00460d7800b001e1d9c1c48086801f0d7c1b08b02801724346918003035e2c1400689bf1a6e402c07e80a1101a2e0a004c6651309001e0008058800b000c00693bc80070004001809700d60014003912f135e451446180d51dca1e4440f800900fa002c02b876301ba0a14015400b80de043c0128105015e03b45814009800601ac0008007135e44bc0b58289007200aa003c00100b2002403f80050002000c04b806b000e01f40a5801f021e0eb409a86910031001e0038009000a0004001809700d6012c80d83e90bee0b5c03f813f028a052c44d8071058e06741568aad01ce3082003c00700050026000800902d60a2401c80628013000c035800b203600142518001016e) (ReplayFast.packedGroup 2 0x3405d80c1017e01f40d78bb715a23264005888e800f002406080bf00fa06bc0038acf131e2ed4a248d36800f001c39880030012020406280c1017e06bc0088ae715322bbc44784c30f8e35e2008c3610006002404080c5018202fc0f78ce5179e0f344478b630f7e1e8c9ae896f1841002e3df87c30f46)) (q (ReplayFast.packedGroup 1 0x1c0068001011e0014a708327008a008c39580d9253a05343ea812c800f001c001800d001202ec05f81af00162c0c67c800f03dd002e00380030012) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41429 : (runProg 6 (evenMask 217) (s41429,get4 s41429 0) p41429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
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
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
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
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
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
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h15 h20 h39 h60 h64 h72 h76 h79 h80 h84 h103 h108 h116 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s41429 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3582,(R Z7066 u7 7),(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),Z4588,(R Z7777 u108 108),(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),Z5598,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2576 49),Z6244,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z148 8),Z3795,(R Z7231 u108 108),(R u8 Z148 8)⟩,⟨(R u120 Z1236 120),Z5097,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1967,Z5707,Z1967,Z1967⟩,⟨(R u120 Z2820 120),Z6528,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z478,(R Z4178 u60 60),Z7489,Z478⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5186,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R Z2185 u108 108),(R Z5840 u60 60),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3033,(R Z6736 u7 7),Z3033,Z3033⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4459 u60 60),(R Z7637 u116 116),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1536 93),(R Z5506 u60 60),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2337 45),Z6055,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3326,(R Z6911 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,(R Z7107 u7 7),(R u65 Z27 65)⟩,⟨Z1127,Z4651,(R Z7834 u116 116),Z1127⟩,⟨Z1833,(R Z5622 u60 60),Z1833,Z1833⟩,⟨(R Z2626 u116 116),Z6362,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z247,Z3852,Z7285,Z247⟩,⟨Z1307,Z5116,Z1307,Z1307⟩,⟨(R (R u39 (R Z2003 u7 7) 39) u47 47),(R Z5735 u60 60),(R (R u39 (R Z2003 u7 7) 39) u47 47),(R (R u39 (R Z2003 u7 7) 39) u47 47)⟩,⟨(R u49 Z2895 49),Z6572,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z504,Z4334,(R Z7532 u108 108),Z504⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5432,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨Z2229,Z5868,Z2229,Z2229⟩,⟨Z3082,Z6813,Z3082,Z3082⟩⟩,⟨⟨(R u84 Z921 84),(R Z4502 u60 60),(R Z7660 u108 108),(R u84 Z921 84)⟩,⟨(R u93 Z1592 93),Z5526,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2420 109),Z6088,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3395,(R Z6965 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R (R Z7130 u7 7) u108 108),(R u1 Z44 1)⟩,⟨Z1155,Z4685,Z1155,Z1155⟩,⟨Z1871,Z5653,Z1871,Z1871⟩,⟨Z2734,Z6432,Z2734,Z2734⟩⟩,⟨⟨Z292,Z3882,Z7330,Z292⟩,⟨Z1354,Z5136,Z1354,Z1354⟩,⟨Z2083,Z5759,Z2083,Z2083⟩,⟨Z2976,Z6614,Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4378,(R Z7572 u116 116),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1488 93),Z5453,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2253,Z5982,Z2253,Z2253⟩,⟨Z3158,(R Z6850 u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u84 Z969 84),Z4530,Z7689,(R u84 Z969 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5546,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6132 u7 7),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3463,Z6996,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R (R (R Z7152 u7 7) u108 108) u116 116),(R u1 Z92 1)⟩,⟨Z1196,(R Z4723 u60 60),Z1196,Z1196⟩,⟨Z1946,Z5675,Z1946,Z1946⟩,⟨(R u120 Z2774 120),Z6474,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u8 Z369 8),Z4143,(R Z7356 u116 116),(R u8 Z369 8)⟩,⟨Z1386,Z5158,Z1386,Z1386⟩,⟨Z2150,Z5796,Z2150,Z2150⟩,⟨Z2997,Z6682,Z2997,Z2997⟩⟩,⟨⟨(R u80 Z708 80),Z4418,Z7601,(R u80 Z708 80)⟩,⟨(R u29 Z1504 29),Z5476,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2320 109),Z6014,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3261 u128 128),(R Z6885 u7 7),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u84 Z1032 84),Z4552,Z7733,(R u84 Z1032 84)⟩,⟨Z1755,Z5575,Z1755,Z1755⟩,⟨(R u49 Z2525 49),Z6170,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3527,(R Z7040 u7 7),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3594,(R Z7087 u7 7),(R u1 Z9 1)⟩,⟨Z1099,Z4599,(R Z7785 u116 116),Z1099⟩,⟨Z1821,Z5603,Z1821,Z1821⟩,⟨(R u49 Z2586 49),Z6256,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3811,Z7235,(R u84 Z177 84)⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5102,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨Z1972,Z5712,Z1972,Z1972⟩,⟨(R Z2839 u103 103),Z6538,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z486 76),Z4186,Z7503,(R u76 Z486 76)⟩,⟨(R u84 Z1444 84),Z5418,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2189,Z5846,Z2189,Z2189⟩,⟨Z3038,(R (R Z6742 u7 7) u116 116),Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4468,(R Z7646 u116 116),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5510,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2357 109),Z6062,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3335,(R Z6926 u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R (R Z7111 u7 7) u108 108),(R u65 Z31 65)⟩,⟨Z1137,(R Z4662 u60 60),Z1137,Z1137⟩,⟨Z1837,(R Z5635 u60 60),Z1837,Z1837⟩,⟨(R (R Z2652 u20 20) u60 60),Z6382,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z258 8),Z3857,Z7312,(R u8 Z258 8)⟩,⟨Z1316,Z5121,Z1316,Z1316⟩,⟨(R u39 Z2035 39),(R Z5740 u60 60),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2928 113),(R Z6580 u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4346,(R Z7540 u116 116),(R Z536 u12 12)⟩,⟨(R u29 Z1468 29),Z5437,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2233,Z5935,Z2233,Z2233⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z6822 u108 108),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u84 Z925 84),Z4510,Z7664,(R u84 Z925 84)⟩,⟨(R u64 Z1615 64),Z5531,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u64 Z2452 64),(R Z6104 u7 7),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3417,Z6973,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3712,(R Z7137 u7 7),(R u65 Z64 65)⟩,⟨(R Z1172 u7 7),Z4691,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨(R u109 Z1906 109),Z5658,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2752,Z6450,Z2752,Z2752⟩⟩,⟨⟨(R Z296 u72 72),Z3888,(R Z7336 u108 108),(R Z296 u72 72)⟩,⟨Z1358,Z5141,Z1358,Z1358⟩,⟨(R u45 Z2095 45),Z5772,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2984,(R (R Z6632 u108 108) u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z605 76),Z4384,Z7585,(R u76 Z605 76)⟩,⟨(R u93 Z1492 93),Z5458,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2298 45),Z5990,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3202,(R Z6857 u116 116),Z3202,Z3202⟩⟩,⟨⟨Z979,Z4534,Z7697,Z979⟩,⟨Z1712,Z5552,Z1712,Z1712⟩,⟨(R u113 Z2512 113),(R Z6138 u7 7),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3488,Z7004,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R (R Z7156 u7 7) u108 108),(R u65 Z115 65)⟩,⟨Z1200,(R Z4728 u60 60),Z1200,Z1200⟩,⟨Z1950,Z5688,Z1950,Z1950⟩,⟨Z2778,Z6484,Z2778,Z2778⟩⟩,⟨⟨(R (R u8 (R Z377 u7 7) 8) u16 16),Z4151,Z7365,(R (R u8 (R Z377 u7 7) 8) u16 16)⟩,⟨Z1401,Z5163,Z1401,Z1401⟩,⟨Z2157,Z5801,Z2157,Z2157⟩,⟨Z3015,(R Z6713 u7 7),Z3015,Z3015⟩⟩,⟨⟨(R u80 Z713 80),Z4427,Z7607,(R u80 Z713 80)⟩,⟨(R u29 Z1508 29),Z5488,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2324 109),Z6022,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3274 64),(R Z6890 u7 7),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R (R u84 Z1039 84) u116 116),Z4564,(R Z7741 u108 108),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1761,Z5580,Z1761,Z1761⟩,⟨(R u49 Z2529 49),Z6192,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3534,(R Z7045 u7 7),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R Z7097 u7 7),(R u65 Z19 65)⟩,⟨Z1108,(R Z4610 u60 60),(R Z7798 u108 108),Z1108⟩,⟨Z1825,Z5608,Z1825,Z1825⟩,⟨(R u49 Z2590 49),(R Z6272 u116 116),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z194,Z3821,(R Z7250 u108 108),Z194⟩,⟨(R u29 Z1267 29),Z5106,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1976,Z5718,Z1976,Z1976⟩,⟨(R u120 Z2882 120),(R Z6546 u116 116),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u76 Z496 76),Z4316,Z7507,(R u76 Z496 76)⟩,⟨(R u84 Z1448 84),Z5422,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2198,(R Z5854 u60 60),Z2198,Z2198⟩,⟨Z3044,Z6761,Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4476,Z7650,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),Z5515,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2361 109),Z6070,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3351,Z6951,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,(R Z7116 u7 7),(R u1 Z36 1)⟩,⟨Z1142,Z4667,Z1142,Z1142⟩,⟨Z1848,(R Z5640 u60 60),Z1848,Z1848⟩,⟨(R u49 Z2687 49),Z6412,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3873,Z7322,(R u8 Z263 8)⟩,⟨Z1327,Z5126,Z1327,Z1327⟩,⟨(R u8 Z2043 8),Z5745,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2942,Z6588,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z547 76),(R Z4358 u60 60),Z7544,(R u76 Z547 76)⟩,⟨(R u29 Z1474 29),Z5442,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2237 u108 108),(R Z5960 u7 7),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6839,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z953,Z4518,(R Z7669 u108 108),Z953⟩,⟨(R u80 Z1638 80),Z5536,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6118 u7 7),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3451,Z6977,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R Z7141 u7 7),(R u65 Z68 65)⟩,⟨Z1181,Z4702,Z1181,Z1181⟩,⟨Z1927,Z5663,Z1927,Z1927⟩,⟨(R u120 Z2762 120),Z6458,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4130,Z7340,(R (R Z347 u72 72) u79 79)⟩,⟨Z1368,Z5146,Z1368,Z1368⟩,⟨(R u109 Z2116 109),Z5777,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2988,(R Z6648 u108 108),Z2988,Z2988⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4398,(R Z7591 u116 116),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z5463,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z5998,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨(R Z3208 u128 128),(R Z6866 u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4543 u60 60),Z7703,(R u84 Z1017 84)⟩,⟨Z1735,Z5557,Z1735,Z1735⟩,⟨(R u113 Z2516 113),(R (R Z6144 u7 7) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3495,(R (R Z7016 u108 108) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,Z7203,(R u65 Z125 65)⟩,⟨(R u8 Z1209 8),Z5088,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1956,(R Z5695 u60 60),Z1956,Z1956⟩,⟨Z2787,Z6500,Z2787,Z2787⟩⟩,⟨⟨(R Z429 u13 13),Z4156,(R Z7371 u116 116),(R Z429 u13 13)⟩,⟨Z1408,Z5176,Z1408,Z1408⟩,⟨Z2170,Z5806,Z2170,Z2170⟩,⟨(R Z3023 u60 60),Z6722,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),Z4442,(R (R Z7612 u108 108) u116 116),(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16)⟩,⟨(R u93 Z1528 93),Z5493,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,Z6034,Z2329,Z2329⟩,⟨(R u64 (R (R Z3289 u56 56) u60 60) 64),(R (R Z6894 u7 7) u108 108),(R u64 (R (R Z3289 u56 56) u60 60) 64),(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩⟩,⟨⟨(R u29 Z1044 29),Z4571,(R Z7749 u108 108),(R u29 Z1044 29)⟩,⟨(R u39 Z1770 39),Z5587,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2553 113),Z6200,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3542,(R Z7056 u7 7),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R (R Z7101 u7 7) u116 116),(R u65 Z23 65)⟩,⟨Z1117,Z4616,(R (R Z7818 u108 108) u116 116),Z1117⟩,⟨Z1829,Z5616,Z1829,Z1829⟩,⟨(R u113 Z2614 113),Z6284,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3839,(R Z7259 u116 116),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),(R Z5112 u60 60),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u39 Z1998 39) u47 47),Z5723,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R (R u120 Z2890 120) u128 128),Z6556,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R u76 Z500 76),Z4327,Z7522,(R u76 Z500 76)⟩,⟨Z1452,(R Z5428 u60 60),Z1452,Z1452⟩,⟨(R Z2210 u47 47),(R Z5861 u60 60),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3048,Z6794,Z3048,Z3048⟩⟩,⟨⟨(R Z905 u20 20),Z4487,Z7655,(R Z905 u20 20)⟩,⟨(R u93 Z1580 93),Z5520,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2365 109),(R Z6078 u116 116),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3361,Z6959,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3679,(R (R Z7121 u7 7) u108 108),(R u1 Z40 1)⟩,⟨Z1146,Z4675,Z1146,Z1146⟩,⟨(R Z1866 u108 108),Z5646,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2714 113),Z6420,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z282,Z3878,(R Z7326 u116 116),Z282⟩,⟨Z1347,Z5131,Z1347,Z1347⟩,⟨(R u120 Z2068 120),Z5752,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2965,(R Z6604 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4366,Z7568,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1484 93),Z5448,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2241,Z5968,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6843,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z959 u20 20),Z4526,Z7680,(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5541,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2500 49),(R Z6124 u7 7),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3456,Z6992,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,Z3729,(R (R Z7146 u7 7) u116 116),Z87⟩,⟨Z1191,Z4706,Z1191,Z1191⟩,⟨Z1937,Z5670,Z1937,Z1937⟩,⟨Z2770,(R Z6466 u108 108),Z2770,Z2770⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4135,Z7351,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1380,Z5152,Z1380,Z1380⟩,⟨Z2136,Z5782,Z2136,Z2136⟩,⟨Z2993,(R Z6664 u116 116),Z2993,Z2993⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z4410 u60 60),Z7597,(R (R Z693 u13 13) u16 16)⟩,⟨Z1500,Z5471,Z1500,Z1500⟩,⟨(R u109 Z2316 109),(R Z6006 u116 116),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3237 u47 47),(R Z6872 u116 116),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u84 Z1023 84),Z4548,(R Z7715 u108 108),(R u84 Z1023 84)⟩,⟨Z1750,Z5570,Z1750,Z1750⟩,⟨(R u113 Z2521 113),(R Z6154 u7 7),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3503,(R Z7024 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,Z7219,(R u65 Z129 65)⟩,⟨Z1229,Z5092,Z1229,Z1229⟩,⟨Z1962,Z5700,Z1962,Z1962⟩,⟨(R Z2809 u56 56),Z6516,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z455,Z4167,(R Z7380 u108 108),Z455⟩,⟨Z1413,Z5181,Z1413,Z1413⟩,⟨Z2181,(R Z5814 u60 60),Z2181,Z2181⟩,⟨Z3029,Z6726,Z3029,Z3029⟩⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),Z4450,Z7633,(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨(R u93 Z1532 93),Z5498,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),Z6046,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3320,Z6905,Z3320,Z3320⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4580 u60 60),(R Z7770 u116 116),(R u93 Z1070 93)⟩,⟨(R Z1812 u103 103),Z5593,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2557 113),(R Z6210 u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3564,(R (R Z7061 u7 7) u108 108),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,(R Z7083 u7 7),(R u1 Z5 1)⟩,⟨(R u93 Z1088 93),Z4594,(R Z7779 u108 108),(R u93 Z1088 93)⟩,⟨Z1818,Z5599,Z1818,Z1818⟩,⟨(R u49 Z2577 49),Z6246,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3797,(R Z7232 u116 116),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1238 84),(R Z5099 u60 60),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1968,Z5708,Z1968,Z1968⟩,⟨(R u120 Z2822 120),Z6534,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4179 u60 60),Z7493,(R Z480 u12 12)⟩,⟨Z1440,(R Z5190 u60 60),Z1440,Z1440⟩,⟨(R Z2186 u108 108),Z5841,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3034,(R Z6739 u7 7),Z3034,Z3034⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z4462,Z7643,(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨Z1553,(R Z5507 u60 60),Z1553,Z1553⟩,⟨(R u45 Z2338 45),Z6056,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3327,Z6918,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R Z7108 u7 7),(R u65 Z28 65)⟩,⟨Z1128,Z4652,(R Z7835 u116 116),Z1128⟩,⟨Z1834,Z5623,Z1834,Z1834⟩,⟨(R (R Z2649 u56 56) u60 60),Z6366,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u8 Z249 8),Z3853,Z7307,(R u8 Z249 8)⟩,⟨Z1309,Z5117,Z1309,Z1309⟩,⟨Z2030,Z5736,Z2030,Z2030⟩,⟨Z2916,(R Z6574 u108 108),Z2916,Z2916⟩⟩,⟨⟨Z510,Z4335,(R Z7533 u116 116),Z510⟩,⟨(R u84 Z1457 84),Z5433,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2230,(R Z5872 u60 60),Z2230,Z2230⟩,⟨(R (R (R Z3099 u108 108) u116 116) u128 128),Z6819,(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4503 u60 60),(R Z7661 u116 116),(R u84 Z922 84)⟩,⟨(R u93 Z1594 93),Z5527,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6092,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3397,Z6966,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R (R Z7131 u7 7) u116 116),(R u1 Z45 1)⟩,⟨Z1161,Z4686,Z1161,Z1161⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5654,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2742,Z6436,Z2742,Z2742⟩⟩,⟨⟨Z293,Z3884,Z7333,Z293⟩,⟨Z1355,Z5137,Z1355,Z1355⟩,⟨(R u45 Z2084 45),Z5760,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2978,Z6616,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z599 76),Z4379,Z7574,(R u76 Z599 76)⟩,⟨(R u93 Z1489 93),Z5454,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5984,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u64 Z3169 64),Z6851,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u84 Z970 84),Z4531,(R Z7690 u108 108),(R u84 Z970 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5548 u60 60),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6134 u7 7),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3464,Z7001,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3737,(R (R Z7153 u7 7) u108 108),(R u1 Z102 1)⟩,⟨Z1197,(R Z4724 u60 60),Z1197,Z1197⟩,⟨Z1947,(R Z5677 u60 60),Z1947,Z1947⟩,⟨(R u120 Z2775 120),Z6478,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u8 Z372 8),Z4146,Z7362,(R u8 Z372 8)⟩,⟨Z1388,Z5159,Z1388,Z1388⟩,⟨Z2151,Z5797,Z2151,Z2151⟩,⟨Z2998,Z6683,Z2998,Z2998⟩⟩,⟨⟨(R u80 Z709 80),Z4419,Z7603,(R u80 Z709 80)⟩,⟨(R u29 Z1505 29),(R Z5478 u60 60),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2321 109),Z6016,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3263,(R Z6887 u7 7),Z3263,Z3263⟩⟩,⟨⟨(R u84 Z1036 84),Z4554,(R Z7734 u108 108),(R u84 Z1036 84)⟩,⟨Z1756,Z5576,Z1756,Z1756⟩,⟨(R u49 Z2526 49),Z6184,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3528,(R Z7041 u7 7),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3595,(R (R Z7088 u7 7) u108 108),(R u1 Z10 1)⟩,⟨Z1102,Z4600,Z7789,Z1102⟩,⟨Z1822,(R Z5605 u60 60),Z1822,Z1822⟩,⟨(R u49 Z2587 49),Z6260,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3813,Z7236,(R u84 (R u76 Z181 76) 84)⟩,⟨Z1254,Z5103,Z1254,Z1254⟩,⟨Z1973,(R Z5714 u60 60),Z1973,Z1973⟩,⟨(R u120 Z2869 120),(R Z6542 u108 108),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4187,Z7504,(R u76 Z488 76)⟩,⟨(R u76 Z1445 76),Z5419,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2191,(R Z5850 u60 60),Z2191,Z2191⟩,⟨Z3041,(R Z6744 u7 7),Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4470,Z7647,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1557 29),Z5511,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2358 109),Z6064,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3337,Z6946,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R (R Z7112 u7 7) u116 116),(R u65 Z32 65)⟩,⟨Z1138,(R Z4663 u60 60),Z1138,Z1138⟩,⟨Z1838,Z5636,Z1838,Z1838⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6402,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u8 Z260 8),Z3861,(R Z7313 u108 108),(R u8 Z260 8)⟩,⟨Z1321,Z5122,Z1321,Z1321⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5741,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u113 Z2933 113),Z6582,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z541 76),Z4350,Z7541,(R u76 Z541 76)⟩,⟨(R u29 Z1469 29),Z5438,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2234,Z5954,Z2234,Z2234⟩,⟨(R (R (R Z3103 u108 108) u116 116) u128 128),(R Z6823 u116 116),(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R (R Z3103 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z927,Z4514,Z7665,Z927⟩,⟨(R u64 Z1621 64),Z5532,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6106 u7 7),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3422,Z6974,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R (R Z7138 u7 7) u108 108),(R u65 Z65 65)⟩,⟨(R Z1173 u7 7),(R Z4698 u60 60),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u109 Z1917 109),(R Z5660 u60 60),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2754,Z6452,Z2754,Z2754⟩⟩,⟨⟨(R Z297 u72 72),Z3889,(R Z7337 u116 116),(R Z297 u72 72)⟩,⟨Z1359,Z5142,Z1359,Z1359⟩,⟨(R u45 Z2096 45),Z5773,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2985,(R Z6634 u108 108),Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4386,Z7588,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1493 93),Z5459,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2299 45),Z5992,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3205 u128 128),Z6858,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z980,Z4535,(R Z7698 u108 108),Z980⟩,⟨Z1723,Z5553,Z1723,Z1723⟩,⟨(R u113 Z2513 113),(R Z6139 u7 7),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3489,Z7006,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R Z7165 u7 7),(R u65 Z116 65)⟩,⟨Z1201,Z4730,Z1201,Z1201⟩,⟨Z1951,(R Z5690 u60 60),Z1951,Z1951⟩,⟨Z2779,Z6486,Z2779,Z2779⟩⟩,⟨⟨(R (R u8 (R Z378 u7 7) 8) u16 16),Z4152,Z7366,(R (R u8 (R Z378 u7 7) 8) u16 16)⟩,⟨Z1404,Z5164,Z1404,Z1404⟩,⟨Z2158,Z5802,Z2158,Z2158⟩,⟨Z3018,Z6715,Z3018,Z3018⟩⟩,⟨⟨Z714,Z4432,Z7608,Z714⟩,⟨(R u29 Z1509 29),Z5489,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2325 109),Z6024,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3280 64),(R Z6891 u7 7),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R (R u84 Z1040 84) u116 116),Z4566,(R Z7742 u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1762,(R Z5584 u60 60),Z1762,Z1762⟩,⟨(R u49 Z2530 49),Z6194,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3536,(R Z7050 u7 7),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R Z7098 u7 7),(R u65 Z20 65)⟩,⟨Z1111,(R Z4611 u60 60),(R Z7801 u108 108),Z1111⟩,⟨Z1826,Z5612,Z1826,Z1826⟩,⟨(R u49 Z2591 49),Z6274,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z218 u7 7) u13 13),Z3823,(R Z7251 u116 116),(R (R Z218 u7 7) u13 13)⟩,⟨(R u93 Z1281 93),Z5108,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1980 39),Z5719,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R (R u120 (R Z2887 u116 116) 120) u128 128),(R Z6548 u116 116),(R (R u120 (R Z2887 u116 116) 120) u128 128),(R (R u120 (R Z2887 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u76 Z497 76),Z4318,Z7508,(R u76 Z497 76)⟩,⟨(R u76 Z1449 76),Z5424,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨Z2199,Z5855,Z2199,Z2199⟩,⟨Z3045,Z6766,Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4478,Z7652,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5516,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2362 109),(R Z6074 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3352,(R Z6952 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R Z7118 u7 7),(R u1 Z37 1)⟩,⟨Z1143,Z4668,Z1143,Z1143⟩,⟨Z1851,Z5641,Z1851,Z1851⟩,⟨(R u49 Z2694 49),Z6414,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z267,Z3874,Z7323,Z267⟩,⟨Z1330,Z5127,Z1330,Z1330⟩,⟨(R u8 Z2045 8),Z5746,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2946,Z6592,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z548 76),(R Z4359 u60 60),(R (R Z7546 u108 108) u116 116),(R u76 Z548 76)⟩,⟨(R u29 Z1476 29),Z5443,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2238 u108 108),Z5962,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6840,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z954,Z4519,(R Z7670 u108 108),Z954⟩,⟨(R u80 Z1640 80),Z5537,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2490 49),(R Z6120 u7 7),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3452,Z6980,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3724,(R Z7142 u7 7),(R u65 Z69 65)⟩,⟨Z1182,Z4703,Z1182,Z1182⟩,⟨Z1931,Z5666,Z1931,Z1931⟩,⟨(R u120 Z2763 120),Z6460,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4131,Z7344,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1369,Z5147,Z1369,Z1369⟩,⟨(R u109 Z2121 109),Z5778,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2989,(R Z6654 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4402,Z7592,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z5464,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2313 109),Z6000,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3209,(R Z6867 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4544 u60 60),(R Z7705 u108 108),(R u84 Z1018 84)⟩,⟨Z1736,Z5558,Z1736,Z1736⟩,⟨(R u113 Z2517 113),(R (R Z6146 u7 7) u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3496,(R Z7017 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,Z7206,(R u65 Z126 65)⟩,⟨(R u8 Z1215 8),Z5089,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1957,Z5696,Z1957,Z1957⟩,⟨(R u39 Z2803 39),Z6504,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u65 Z434 65),Z4162,Z7375,(R u65 Z434 65)⟩,⟨Z1409,Z5177,Z1409,Z1409⟩,⟨Z2171,(R Z5808 u60 60),Z2171,Z2171⟩,⟨(R Z3024 u60 60),Z6723,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),Z4443,(R Z7613 u108 108),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1529 93),Z5494,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2330 45),Z6036,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,(R (R Z6895 u7 7) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u29 Z1056 29),Z4572,(R Z7754 u116 116),(R u29 Z1056 29)⟩,⟨Z1789,Z5588,Z1789,Z1789⟩,⟨(R u113 Z2554 113),Z6204,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3543,(R Z7058 u7 7),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R Z7102 u7 7),(R u65 Z24 65)⟩,⟨Z1118,Z4618,(R (R Z7821 u108 108) u116 116),Z1118⟩,⟨Z1830,Z5618,Z1830,Z1830⟩,⟨(R u113 Z2615 113),Z6288,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R (R Z7272 u108 108) u116 116),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),Z5113,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u39 (R Z1999 u7 7) 39) u47 47),Z5724,(R (R u39 (R Z1999 u7 7) 39) u47 47),(R (R u39 (R Z1999 u7 7) 39) u47 47)⟩,⟨(R (R u120 (R Z2891 u116 116) 120) u128 128),Z6560,(R (R u120 (R Z2891 u116 116) 120) u128 128),(R (R u120 (R Z2891 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u76 Z501 76),Z4328,Z7523,(R u76 Z501 76)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5429,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R Z2211 u47 47),Z5862,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3049,Z6798,Z3049,Z3049⟩⟩,⟨⟨(R Z906 u20 20),Z4491,Z7656,(R Z906 u20 20)⟩,⟨(R u93 Z1581 93),Z5521,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2381,(R Z6080 u116 116),Z2381,Z2381⟩,⟨Z3375,Z6961,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R Z7125 u7 7),(R u1 Z41 1)⟩,⟨Z1147,Z4676,Z1147,Z1147⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5650 u60 60),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u113 Z2719 113),(R Z6424 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z283,Z3879,Z7327,Z283⟩,⟨Z1348,Z5132,Z1348,Z1348⟩,⟨(R u120 Z2070 120),Z5754,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2970 u60 60),(R Z6606 u116 116),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u76 Z593 76),Z4367,Z7569,(R u76 Z593 76)⟩,⟨(R u93 Z1485 93),Z5449,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2243,Z5974,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6845,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z960 u20 20),Z4527,Z7683,(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5542,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6126 u7 7),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3458,Z6993,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3730,(R Z7147 u7 7),Z88⟩,⟨Z1193,Z4707,Z1193,Z1193⟩,⟨Z1940,Z5671,Z1940,Z1940⟩,⟨(R u120 Z2771 120),(R Z6468 u108 108),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4136,Z7353,(R (R Z352 u79 79) u103 103)⟩,⟨Z1381,(R Z5154 u60 60),Z1381,Z1381⟩,⟨Z2138,(R Z5786 u60 60),Z2138,Z2138⟩,⟨Z2994,(R Z6668 u116 116),Z2994,Z2994⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4411 u60 60),(R Z7598 u108 108),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),Z5472,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),(R Z6008 u116 116),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3258 u128 128),Z6875,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u84 Z1026 84),Z4549,(R Z7716 u108 108),(R u84 Z1026 84)⟩,⟨Z1751,Z5571,Z1751,Z1751⟩,⟨Z2522,(R Z6156 u7 7),Z2522,Z2522⟩,⟨Z3505,Z7029,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,Z7228,(R u65 Z130 65)⟩,⟨(R u120 Z1231 120),Z5093,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1963,Z5701,Z1963,Z1963⟩,⟨(R u120 Z2815 120),Z6520,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z459,Z4168,(R Z7383 u116 116),Z459⟩,⟨Z1414,Z5182,Z1414,Z1414⟩,⟨Z2182,(R Z5815 u60 60),Z2182,Z2182⟩,⟨Z3030,Z6728,Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4451,Z7634,(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1533 93),(R Z5500 u60 60),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),Z6050,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3322,Z6908,Z3322,Z3322⟩⟩,⟨⟨(R u93 Z1076 93),Z4582,Z7772,(R u93 Z1076 93)⟩,⟨(R Z1813 u103 103),(R Z5595 u60 60),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2558 113),(R Z6212 u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3566,(R (R Z7062 u7 7) u116 116),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R Z7085 u7 7),(R u1 Z7 1)⟩,⟨Z1091,Z4595,(R Z7780 u108 108),Z1091⟩,⟨Z1819,Z5601,Z1819,Z1819⟩,⟨(R u49 Z2578 49),Z6248,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3799,Z7233,(R u84 (R u76 Z175 76) 84)⟩,⟨(R u120 (R u84 Z1240 84) 120),Z5100,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z1969,Z5710,Z1969,Z1969⟩,⟨Z2828,Z6535,Z2828,Z2828⟩⟩,⟨⟨(R Z481 u12 12),Z4182,Z7501,(R Z481 u12 12)⟩,⟨(R u76 Z1442 76),(R Z5191 u60 60),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2187,(R Z5844 u60 60),Z2187,Z2187⟩,⟨Z3035,(R Z6740 u7 7),Z3035,Z3035⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4463,Z7644,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),Z5508,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2339 45),Z6058,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3328,Z6919,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R Z7109 u7 7),(R u65 Z29 65)⟩,⟨Z1133,Z4655,Z7844,Z1133⟩,⟨Z1835,Z5624,Z1835,Z1835⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6368,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u8 Z250 8),Z3854,Z7308,(R u8 Z250 8)⟩,⟨Z1310,Z5118,Z1310,Z1310⟩,⟨(R u39 Z2032 39),Z5737,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2921 113),(R Z6576 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z4336,Z7537,Z512⟩,⟨(R u76 Z1458 76),Z5434,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨Z2231,(R Z5883 u7 7),Z2231,Z2231⟩,⟨(R (R Z3100 u116 116) u128 128),Z6820,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u84 Z923 84),Z4506,Z7662,(R u84 Z923 84)⟩,⟨(R Z1604 u79 79),(R Z5529 u60 60),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2435,Z6096,Z2435,Z2435⟩,⟨Z3410,Z6971,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R Z7133 u7 7),(R u65 Z62 65)⟩,⟨(R Z1169 u7 7),Z4687,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5656,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2743,Z6440,Z2743,Z2743⟩⟩,⟨⟨(R Z294 u72 72),Z3885,Z7334,(R Z294 u72 72)⟩,⟨Z1356,Z5138,Z1356,Z1356⟩,⟨(R u45 Z2089 45),Z5769,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2979,Z6624,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4380,Z7576,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1490 93),Z5455,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5986,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u64 Z3171 64),Z6854,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u84 Z971 84),Z4532,(R Z7691 u116 116),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5549,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6135 u7 7),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3465,(R Z7002 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3738,(R (R Z7154 u7 7) u108 108),(R u1 Z103 1)⟩,⟨Z1198,(R Z4726 u60 60),Z1198,Z1198⟩,⟨Z1948,Z5678,Z1948,Z1948⟩,⟨(R u120 Z2776 120),Z6480,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R u8 (R Z374 u7 7) 8) u16 16),Z4147,(R Z7363 u108 108),(R (R u8 (R Z374 u7 7) 8) u16 16)⟩,⟨Z1395,Z5160,Z1395,Z1395⟩,⟨Z2152,(R Z5799 u60 60),Z2152,Z2152⟩,⟨Z2999,Z6684,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z711 80),Z4423,(R Z7605 u108 108),(R u80 Z711 80)⟩,⟨(R u29 Z1506 29),Z5479,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2322 109),Z6018,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3267 64),(R Z6888 u7 7),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R (R u84 Z1037 84) u116 116),Z4555,(R Z7735 u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1759,(R Z5578 u60 60),Z1759,Z1759⟩,⟨(R u49 Z2527 49),Z6186,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3531,(R Z7043 u7 7),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R (R Z7089 u7 7) u116 116),(R u1 Z11 1)⟩,⟨Z1105,Z4602,Z7794,Z1105⟩,⟨Z1823,Z5606,Z1823,Z1823⟩,⟨(R u49 Z2588 49),Z6264,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3816,Z7245,(R u76 Z182 76)⟩,⟨(R u29 Z1255 29),Z5104,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,Z5715,Z1974,Z1974⟩,⟨(R u120 Z2870 120),(R Z6543 u108 108),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u76 Z489 76),Z4188,(R Z7505 u108 108),(R u76 Z489 76)⟩,⟨Z1446,Z5420,Z1446,Z1446⟩,⟨Z2193,(R Z5851 u60 60),Z2193,Z2193⟩,⟨Z3042,(R Z6745 u7 7),Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4471,Z7648,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z5512,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2359 109),Z6066,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3339,Z6947,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R Z7113 u7 7),(R u65 Z34 65)⟩,⟨Z1139,(R Z4664 u60 60),Z1139,Z1139⟩,⟨Z1840,Z5637,Z1840,Z1840⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6404,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u8 Z261 8),Z3866,Z7318,(R u8 Z261 8)⟩,⟨Z1322,(R Z5124 u60 60),Z1322,Z1322⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5742,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u113 Z2934 113),Z6584,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z542 76),Z4351,Z7542,(R u76 Z542 76)⟩,⟨(R u29 Z1470 29),(R Z5440 u60 60),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2235,Z5956,Z2235,Z2235⟩,⟨(R (R (R Z3104 u108 108) u116 116) u128 128),Z6826,(R (R (R Z3104 u108 108) u116 116) u128 128),(R (R (R Z3104 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z934,Z4515,(R (R Z7667 u108 108) u116 116),Z934⟩,⟨(R u64 Z1624 64),Z5533,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u80 Z2470 80),(R Z6108 u7 7),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3427,(R Z6975 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R (R Z7139 u7 7) u116 116),(R u65 Z66 65)⟩,⟨Z1177,(R Z4699 u60 60),Z1177,Z1177⟩,⟨(R Z1920 u103 103),Z5661,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2755 u56 56),Z6454,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z298,Z3890,Z7338,Z298⟩,⟨Z1360,Z5143,Z1360,Z1360⟩,⟨(R u109 Z2110 109),Z5774,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2986,(R Z6636 u108 108),Z2986,Z2986⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4388,Z7589,(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1494 93),(R Z5461 u60 60),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2300 45),Z5994,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3206 u128 128),(R (R Z6863 u108 108) u116 116),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z988,Z4536,(R Z7699 u116 116),Z988⟩,⟨Z1733,Z5554,Z1733,Z1733⟩,⟨(R u113 Z2514 113),(R (R Z6142 u7 7) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3491,(R Z7009 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,Z7175,(R u65 Z117 65)⟩,⟨Z1203,Z4731,Z1203,Z1203⟩,⟨Z1953,Z5691,Z1953,Z1953⟩,⟨Z2780,Z6488,Z2780,Z2780⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4154,Z7367,(R (R u8 Z379 8) u16 16)⟩,⟨Z1406,Z5173,Z1406,Z1406⟩,⟨Z2159,(R Z5804 u60 60),Z2159,Z2159⟩,⟨(R Z3020 u60 60),Z6718,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z715,Z4434,Z7609,Z715⟩,⟨(R u29 Z1510 29),(R Z5491 u60 60),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2326 109),(R Z6030 u7 7),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),(R Z6892 u7 7),(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩,⟨⟨(R (R u84 Z1041 84) u116 116),Z4568,Z7743,(R (R u84 Z1041 84) u116 116)⟩,⟨Z1763,(R Z5585 u60 60),Z1763,Z1763⟩,⟨(R u49 Z2531 49),Z6196,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3538,(R Z7054 u7 7),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R Z7099 u7 7),(R u65 Z21 65)⟩,⟨Z1114,Z4614,(R Z7803 u116 116),Z1114⟩,⟨Z1827,(R Z5614 u60 60),Z1827,Z1827⟩,⟨(R u113 Z2612 113),Z6276,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,Z7257,(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z5109,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1983 39),Z5720,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R u120 (R Z2888 u116 116) 120) u128 128),Z6550,(R (R u120 (R Z2888 u116 116) 120) u128 128),(R (R u120 (R Z2888 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u76 Z498 76),Z4319,Z7510,(R u76 Z498 76)⟩,⟨(R u84 Z1450 84),Z5425,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2205,Z5856,Z2205,Z2205⟩,⟨Z3046,Z6770,Z3046,Z3046⟩⟩,⟨⟨Z883,Z4479,(R Z7653 u108 108),Z883⟩,⟨(R u29 Z1568 29),(R Z5518 u60 60),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2363 109),(R Z6075 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3357,(R Z6953 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R Z7119 u7 7),(R u1 Z38 1)⟩,⟨Z1144,Z4671,Z1144,Z1144⟩,⟨Z1857,(R Z5644 u60 60),Z1857,Z1857⟩,⟨(R u113 Z2708 113),Z6416,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z272,Z3875,Z7324,Z272⟩,⟨Z1332,Z5128,Z1332,Z1332⟩,⟨(R u8 Z2048 8),(R Z5750 u60 60),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2953,Z6596,Z2953,Z2953⟩⟩,⟨⟨Z554,Z4362,(R Z7550 u108 108),Z554⟩,⟨(R u29 Z1477 29),Z5444,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2239 u108 108),Z5964,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6841 u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z957 u20 20),Z4520,(R Z7671 u108 108),(R Z957 u20 20)⟩,⟨(R u80 Z1644 80),(R Z5539 u60 60),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2492 49),(R Z6122 u7 7),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3454,Z6983,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,(R Z7143 u7 7),(R u65 Z70 65)⟩,⟨Z1184,Z4704,Z1184,Z1184⟩,⟨Z1934,Z5667,Z1934,Z1934⟩,⟨(R u120 Z2764 120),Z6462,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4132,(R Z7346 u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1370,Z5148,Z1370,Z1370⟩,⟨(R u109 Z2122 109),(R Z5780 u60 60),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2990,(R Z6656 u116 116),Z2990,Z2990⟩⟩,⟨⟨Z671,Z4403,Z7593,Z671⟩,⟨(R u93 Z1498 93),Z5468,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2314 109),(R Z6002 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,(R Z6869 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u84 Z1020 84),Z4546,(R Z7706 u116 116),(R u84 Z1020 84)⟩,⟨Z1737,Z5567,Z1737,Z1737⟩,⟨(R u113 Z2518 113),(R (R Z6148 u7 7) u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3498,(R Z7019 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,Z7207,(R u65 Z127 65)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5090,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1960,Z5697,Z1960,Z1960⟩,⟨(R u39 Z2806 39),(R Z6508 u108 108),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R u65 Z440 65),Z4163,(R (R Z7377 u108 108) u116 116),(R u65 Z440 65)⟩,⟨Z1410,Z5178,Z1410,Z1410⟩,⟨Z2179,Z5809,Z2179,Z2179⟩,⟨Z3026,(R Z6724 u108 108),Z3026,Z3026⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4447,(R Z7618 u116 116),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1530 93),(R Z5496 u60 60),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2331 45),Z6038,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3318,(R Z6896 u7 7),Z3318,Z3318⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4578 u60 60),Z7761,(R u29 Z1057 29)⟩,⟨Z1799,Z5589,Z1799,Z1799⟩,⟨(R u113 Z2555 113),(R Z6206 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3545,(R Z7059 u7 7),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R Z7103 u7 7),(R u65 Z25 65)⟩,⟨Z1119,Z4619,(R Z7825 u108 108),Z1119⟩,⟨Z1831,Z5619,Z1831,Z1831⟩,⟨(R u113 Z2616 113),Z6354,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3848,(R Z7273 u108 108),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),Z5114,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u39 (R Z2001 u7 7) 39) u47 47),Z5732,(R (R u39 (R Z2001 u7 7) 39) u47 47),(R (R u39 (R Z2001 u7 7) 39) u47 47)⟩,⟨(R (R u120 (R Z2892 u116 116) 120) u128 128),Z6564,(R (R u120 (R Z2892 u116 116) 120) u128 128),(R (R u120 (R Z2892 u116 116) 120) u128 128)⟩⟩,⟨⟨Z502,Z4329,(R Z7525 u116 116),Z502⟩,⟨(R u84 Z1454 84),Z5430,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2212 u47 47),(R Z5866 u60 60),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3050,Z6801,Z3050,Z3050⟩⟩,⟨⟨(R Z907 u20 20),Z4494,Z7657,(R Z907 u20 20)⟩,⟨(R u93 Z1583 93),Z5522,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2409 109),Z6082,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3392,Z6962,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3682,(R Z7128 u7 7),(R u1 Z42 1)⟩,⟨Z1148,(R Z4683 u60 60),Z1148,Z1148⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5651 u60 60),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u113 Z2720 113),(R Z6428 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z290,Z3880,Z7328,Z290⟩,⟨Z1351,Z5133,Z1351,Z1351⟩,⟨(R u120 Z2073 120),Z5756,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2973,(R Z6608 u116 116),Z2973,Z2973⟩⟩,⟨⟨(R u76 Z594 76),Z4368,Z7570,(R u76 Z594 76)⟩,⟨(R u93 Z1486 93),(R Z5451 u60 60),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2244,Z5978,Z2244,Z2244⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6848,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z967 84),Z4528,Z7685,(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5544,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6128 u7 7),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3460,(R Z6994 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3732,(R Z7148 u7 7),(R u1 Z90 1)⟩,⟨Z1194,Z4708,Z1194,Z1194⟩,⟨Z1943,Z5673,Z1943,Z1943⟩,⟨(R u120 Z2772 120),(R Z6470 u116 116),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u8 Z365 8),Z4138,Z7354,(R u8 Z365 8)⟩,⟨Z1382,Z5155,Z1382,Z1382⟩,⟨Z2140,(R Z5787 u60 60),Z2140,Z2140⟩,⟨Z2995,Z6674,Z2995,Z2995⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4414,(R Z7599 u116 116),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),Z5474,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),Z6010,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3259 u128 128),Z6876,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u84 Z1027 84),Z4550,(R Z7720 u116 116),(R u84 Z1027 84)⟩,⟨Z1752,Z5572,Z1752,Z1752⟩,⟨(R u49 Z2523 49),(R Z6160 u7 7),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3506,Z7034,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z139,Z3793,Z7229,Z139⟩,⟨(R u84 Z1232 84),Z5095,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1965,(R Z5705 u60 60),Z1965,Z1965⟩,⟨(R u120 Z2817 120),Z6523,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z465,Z4170,Z7390,Z465⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z5184 u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R Z2183 u108 108),Z5816,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3031,Z6729,Z3031,Z3031⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4452,Z7635,(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1534 93),Z5501,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2335 45),Z6052,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3324,Z6909,Z3324,Z3324⟩⟩,⟨⟨(R u93 Z1077 93),Z4583,Z7774,(R u93 Z1077 93)⟩,⟨(R Z1814 u103 103),Z5596,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2574 u116 116),Z6220,(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3575,(R Z7063 u7 7),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R Z7086 u7 7),(R u1 Z8 1)⟩,⟨Z1095,Z4598,(R Z7782 u116 116),Z1095⟩,⟨Z1820,Z5602,Z1820,Z1820⟩,⟨(R u49 Z2579 49),Z6252,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3800,Z7234,(R u76 Z176 76)⟩,⟨(R u120 Z1242 120),Z5101,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1971,Z5711,Z1971,Z1971⟩,⟨Z2831,Z6536,Z2831,Z2831⟩⟩,⟨⟨(R Z483 u12 12),Z4183,Z7502,(R Z483 u12 12)⟩,⟨Z1443,Z5192,Z1443,Z1443⟩,⟨(R Z2188 u108 108),Z5845,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3037,(R (R Z6741 u7 7) u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4467,(R Z7645 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5509,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2356 109),Z6060,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3333,Z6920,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R Z7110 u7 7),(R u65 Z30 65)⟩,⟨Z1134,Z4656,Z7846,Z1134⟩,⟨Z1836,Z5633,Z1836,Z1836⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6378 u116 116),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u8 Z251 8),Z3855,Z7311,(R u8 Z251 8)⟩,⟨Z1311,Z5120,Z1311,Z1311⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5738,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u113 Z2927 113),(R Z6578 u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4343,(R Z7539 u108 108),(R u15 Z531 15)⟩,⟨(R u84 (R u76 Z1459 76) 84),Z5436,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨Z2232,Z5907,Z2232,Z2232⟩,⟨(R (R Z3101 u108 108) u128 128),Z6821,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z924 84),Z4507,Z7663,(R u84 Z924 84)⟩,⟨Z1606,Z5530,Z1606,Z1606⟩,⟨(R u64 Z2447 64),(R Z6102 u7 7),(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3413,Z6972,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R Z7135 u7 7),(R u65 Z63 65)⟩,⟨Z1170,Z4690,Z1170,Z1170⟩,⟨(R u109 Z1905 109),Z5657,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2751,Z6444,Z2751,Z2751⟩⟩,⟨⟨(R Z295 u72 72),Z3887,Z7335,(R Z295 u72 72)⟩,⟨Z1357,Z5139,Z1357,Z1357⟩,⟨(R u45 Z2090 45),(R Z5771 u60 60),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2983,(R (R Z6630 u108 108) u116 116),Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4382,Z7580,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1491 93),Z5457,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2268 u12 12) u60 60),Z5988,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3183,(R Z6856 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u84 Z972 84),Z4533,Z7694,(R u84 Z972 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5550,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6136 u7 7),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3467,(R Z7003 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,(R (R Z7155 u7 7) u108 108),(R u1 Z104 1)⟩,⟨Z1199,(R Z4727 u60 60),Z1199,Z1199⟩,⟨Z1949,Z5679,Z1949,Z1949⟩,⟨Z2777,Z6482,Z2777,Z2777⟩⟩,⟨⟨(R (R u8 (R Z375 u7 7) 8) u16 16),Z4148,(R Z7364 u116 116),(R (R u8 (R Z375 u7 7) 8) u16 16)⟩,⟨Z1396,(R Z5162 u60 60),Z1396,Z1396⟩,⟨Z2156,Z5800,Z2156,Z2156⟩,⟨Z3012,Z6704,Z3012,Z3012⟩⟩,⟨⟨(R u80 Z712 80),Z4426,(R Z7606 u116 116),(R u80 Z712 80)⟩,⟨(R u29 Z1507 29),Z5480,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2323 109),Z6020,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3268 64),(R Z6889 u7 7),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R (R u84 Z1038 84) u116 116),Z4556,Z7736,(R (R u84 Z1038 84) u116 116)⟩,⟨Z1760,Z5579,Z1760,Z1760⟩,⟨(R u49 Z2528 49),Z6188,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3533,(R Z7044 u7 7),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R Z7095 u7 7),(R u1 Z18 1)⟩,⟨Z1107,Z4603,(R (R Z7797 u108 108) u116 116),Z1107⟩,⟨Z1824,Z5607,Z1824,Z1824⟩,⟨(R u49 Z2589 49),(R Z6268 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3818,Z7248,(R u84 (R u76 Z187 76) 84)⟩,⟨(R u29 Z1266 29),Z5105,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1975,Z5716,Z1975,Z1975⟩,⟨(R u120 Z2876 120),(R Z6544 u108 108),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z491,Z4314,(R Z7506 u116 116),Z491⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5421,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨Z2197,Z5852,Z2197,Z2197⟩,⟨Z3043,Z6759,Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4475,Z7649,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5514,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2360 109),Z6068,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3341,Z6950,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3656,(R Z7115 u7 7),Z35⟩,⟨Z1140,Z4666,Z1140,Z1140⟩,⟨Z1845,Z5638,Z1845,Z1845⟩,⟨(R u49 Z2682 49),Z6408,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3868,Z7320,(R u8 Z262 8)⟩,⟨Z1323,Z5125,Z1323,Z1323⟩,⟨Z2041,(R Z5744 u60 60),Z2041,Z2041⟩,⟨(R u113 Z2939 113),Z6586,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z546 76),Z4352,Z7543,(R u76 Z546 76)⟩,⟨(R u29 Z1473 29),Z5441,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2236 u108 108),(R Z5958 u7 7),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3105,Z6836,Z3105,Z3105⟩⟩,⟨⟨Z936,Z4516,(R Z7668 u108 108),Z936⟩,⟨(R Z1627 u16 16),Z5535,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u80 Z2476 80),(R Z6114 u7 7),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3430,(R Z6976 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R Z7140 u7 7),(R u65 Z67 65)⟩,⟨Z1180,(R Z4700 u60 60),Z1180,Z1180⟩,⟨Z1924,Z5662,Z1924,Z1924⟩,⟨(R Z2757 u56 56),Z6456,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z299 u72 72),Z3892,Z7339,(R Z299 u72 72)⟩,⟨Z1362,(R Z5145 u60 60),Z1362,Z1362⟩,⟨(R u109 Z2115 109),(R Z5776 u60 60),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2987,(R Z6640 u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4395,(R Z7590 u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),Z5462,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),Z5996,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3207 u128 128),(R Z6864 u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4542 u60 60),Z7702,(R u84 Z1016 84)⟩,⟨Z1734,(R Z5556 u60 60),Z1734,Z1734⟩,⟨(R u113 Z2515 113),(R (R Z6143 u7 7) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3493,(R Z7010 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,Z7176,(R u65 Z118 65)⟩,⟨(R u8 Z1204 8),Z4732,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1954,Z5693,Z1954,Z1954⟩,⟨Z2785,Z6496,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z408 1),Z4155,(R Z7370 u108 108),(R u1 Z408 1)⟩,⟨Z1407,(R Z5175 u60 60),Z1407,Z1407⟩,⟨Z2161,Z5805,Z2161,Z2161⟩,⟨(R Z3021 u60 60),Z6719,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z722,Z4435,Z7610,Z722⟩,⟨(R u93 Z1527 93),Z5492,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2328 109),(R Z6032 u7 7),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R (R Z3286 u56 56) u60 60) 64),(R Z6893 u7 7),(R u64 (R (R Z3286 u56 56) u60 60) 64),(R u64 (R (R Z3286 u56 56) u60 60) 64)⟩⟩,⟨⟨Z1042,Z4570,(R (R Z7748 u108 108) u116 116),Z1042⟩,⟨Z1765,Z5586,Z1765,Z1765⟩,⟨(R u49 Z2532 49),Z6198,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3540,(R Z7055 u7 7),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R (R Z7100 u7 7) u108 108),(R u65 Z22 65)⟩,⟨Z1116,Z4615,Z7810,Z1116⟩,⟨Z1828,Z5615,Z1828,Z1828⟩,⟨(R u113 Z2613 113),Z6280,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3837,(R Z7258 u108 108),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),Z5110,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1989 39),(R Z5722 u60 60),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 (R Z2889 u116 116) 120),Z6552,(R u120 (R Z2889 u116 116) 120),(R u120 (R Z2889 u116 116) 120)⟩⟩,⟨⟨(R u76 Z499 76),Z4326,Z7514,(R u76 Z499 76)⟩,⟨(R u76 Z1451 76),Z5426,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2209,(R Z5860 u60 60),Z2209,Z2209⟩,⟨Z3047,Z6774,Z3047,Z3047⟩⟩,⟨⟨(R Z904 u20 20),Z4486,(R Z7654 u116 116),(R Z904 u20 20)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5519,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2364 109),(R Z6076 u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3359,Z6954,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R Z7120 u7 7),(R u1 Z39 1)⟩,⟨Z1145,Z4672,Z1145,Z1145⟩,⟨(R (R Z1865 u108 108) u116 116),Z5645,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u113 Z2713 113),Z6418,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z281,Z3877,(R Z7325 u108 108),Z281⟩,⟨Z1342,Z5129,Z1342,Z1342⟩,⟨Z2067,(R Z5751 u60 60),Z2067,Z2067⟩,⟨Z2964,(R Z6602 u108 108),Z2964,Z2964⟩⟩,⟨⟨(R Z564 u79 79),Z4363,Z7559,(R Z564 u79 79)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5445,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R Z2240 u108 108),Z5966,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6842 u116 116),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z958 u20 20),Z4525,(R Z7675 u116 116),(R Z958 u20 20)⟩,⟨(R Z1654 u128 128),Z5540,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2495 49),(R Z6123 u7 7),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3455,(R Z6986 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3726,(R (R Z7145 u7 7) u108 108),(R u65 Z71 65)⟩,⟨Z1186,Z4705,Z1186,Z1186⟩,⟨Z1936,(R Z5669 u60 60),Z1936,Z1936⟩,⟨Z2769,Z6464,Z2769,Z2769⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4134,Z7350,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1374,Z5150,Z1374,Z1374⟩,⟨Z2133,Z5781,Z2133,Z2133⟩,⟨Z2991,(R Z6660 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4404,Z7595,(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1499 93),(R Z5470 u60 60),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),(R Z6004 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3216 64),(R Z6871 u116 116),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u84 Z1021 84),Z4547,(R (R Z7712 u108 108) u116 116),(R u84 Z1021 84)⟩,⟨Z1749,(R Z5569 u60 60),Z1749,Z1749⟩,⟨(R u113 Z2519 113),(R Z6150 u7 7),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3500,(R Z7022 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,Z7215,(R u65 Z128 65)⟩,⟨(R u84 Z1228 84),Z5091,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1961,(R Z5699 u60 60),Z1961,Z1961⟩,⟨(R u39 Z2807 39),(R Z6512 u116 116),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z441 65),Z4166,(R Z7378 u108 108),(R u65 Z441 65)⟩,⟨Z1411,(R Z5180 u60 60),Z1411,Z1411⟩,⟨Z2180,Z5810,Z2180,Z2180⟩,⟨Z3028,(R Z6725 u116 116),Z3028,Z3028⟩⟩,⟨⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),Z4449,Z7625,(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1531 93),Z5497,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),Z6040,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3319,(R Z6898 u7 7),Z3319,Z3319⟩⟩,⟨⟨Z1065,(R Z4579 u60 60),(R Z7769 u108 108),Z1065⟩,⟨Z1800,Z5591,Z1800,Z1800⟩,⟨(R u113 Z2556 113),(R Z6208 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3548,(R Z7060 u7 7),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,(R Z7105 u7 7),(R u65 Z26 65)⟩,⟨Z1121,Z4620,(R Z7830 u108 108),Z1121⟩,⟨Z1832,Z5620,Z1832,Z1832⟩,⟨(R u113 Z2617 113),Z6358,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,Z3850,(R Z7278 u116 116),Z244⟩,⟨Z1304,Z5115,Z1304,Z1304⟩,⟨(R (R u39 (R Z2002 u7 7) 39) u47 47),Z5733,(R (R u39 (R Z2002 u7 7) 39) u47 47),(R (R u39 (R Z2002 u7 7) 39) u47 47)⟩,⟨Z2893,Z6570,Z2893,Z2893⟩⟩,⟨⟨Z503,Z4332,Z7531,Z503⟩,⟨(R u76 Z1455 76),Z5431,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R Z2215 u47 47),(R Z5867 u60 60),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3051,Z6809,Z3051,Z3051⟩⟩,⟨⟨(R u84 Z920 84),Z4495,Z7658,(R u84 Z920 84)⟩,⟨(R u93 Z1590 93),Z5523,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2411 109),Z6086,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3393,(R Z6964 u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R Z7129 u7 7),(R u1 Z43 1)⟩,⟨Z1149,(R Z4684 u60 60),Z1149,Z1149⟩,⟨(R (R Z1870 u108 108) u116 116),Z5652,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2731,Z6430,Z2731,Z2731⟩⟩,⟨⟨Z291,Z3881,Z7329,Z291⟩,⟨Z1353,(R Z5135 u60 60),Z1353,Z1353⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5758 u60 60),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2975,Z6610,Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4371,(R Z7571 u108 108),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1487 93),Z5452,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2247,Z5980,Z2247,Z2247⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6849 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z968 84),Z4529,Z7688,(R u84 Z968 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5545,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6130 u7 7),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3462,(R Z6995 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R Z7149 u7 7),(R u1 Z91 1)⟩,⟨Z1195,(R Z4722 u60 60),Z1195,Z1195⟩,⟨Z1945,Z5674,Z1945,Z1945⟩,⟨(R u120 Z2773 120),(R Z6472 u116 116),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u8 Z366 8),Z4142,(R Z7355 u108 108),(R u8 Z366 8)⟩,⟨Z1383,Z5156,Z1383,Z1383⟩,⟨Z2145,Z5788,Z2145,Z2145⟩,⟨Z2996,Z6680,Z2996,Z2996⟩⟩,⟨⟨(R Z696 u13 13),Z4415,Z7600,(R Z696 u13 13)⟩,⟨(R u29 Z1503 29),Z5475,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2319 109),Z6012,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3260 u128 128),(R Z6884 u7 7),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u84 Z1029 84),Z4551,Z7725,(R u84 Z1029 84)⟩,⟨Z1754,(R Z5574 u60 60),Z1754,Z1754⟩,⟨(R u49 Z2524 49),(R Z6164 u7 7),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,(R Z7039 u7 7),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3794,Z7230,Z141⟩,⟨(R u120 (R u84 Z1234 84) 120),Z5096,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z1966,(R Z5706 u60 60),Z1966,Z1966⟩,⟨(R u120 Z2818 120),Z6524,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z476,Z4171,Z7395,Z476⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5185,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R Z2184 u108 108),Z5838,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3032,(R Z6735 u7 7),Z3032,Z3032⟩⟩,⟨⟨(R u80 Z819 80),(R Z4458 u60 60),(R Z7636 u108 108),(R u80 Z819 80)⟩,⟨(R u93 Z1535 93),Z5502,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2336 45),Z6054,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3325,(R Z6910 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u93 Z1082 93),Z4584,(R (R Z7776 u108 108) u116 116),(R u93 Z1082 93)⟩,⟨Z1815,Z5597,Z1815,Z1815⟩,⟨Z2575,Z6228,Z2575,Z2575⟩,⟨Z3581,(R Z7064 u7 7),Z3581,Z3581⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41429 ok41429)
