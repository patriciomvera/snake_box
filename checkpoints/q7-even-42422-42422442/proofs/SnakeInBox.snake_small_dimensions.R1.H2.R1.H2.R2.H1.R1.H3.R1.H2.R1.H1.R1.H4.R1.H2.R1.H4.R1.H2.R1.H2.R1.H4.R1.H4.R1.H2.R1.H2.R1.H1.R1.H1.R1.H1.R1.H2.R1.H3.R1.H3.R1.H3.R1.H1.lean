import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s37137 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 118756383326216) (lf 57349)) (node (lf 990895282651873420) (lf 11543085091) (lf 8560181070686570725444) (lf 990895282651873420)) (node (lf 864792845361676440) (lf 7084333436405832597532) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 119311307448473) (lf 698140414741495816) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 40133852209157) (lf 3178809) (lf 1153040261258608652) (lf 40133852209157)) (node (lf 2751782949) (lf 14362632278) (lf 2751782949) (lf 2751782949)) (node (lf 1153027620231151800) (lf 7379562407478526738462) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843297) (lf 972862741193359374) (lf 1843297) (lf 1843297))) (node (node (lf 86871016292486) (lf 3178857) (lf 90170020102166) (lf 86871016292486)) (node (lf 3154436111) (lf 819750793317302288) (lf 3154436111) (lf 3154436111)) (node (lf 119310502109321) (lf 7084360466799689891884) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798663) (lf 15838961772) (lf 7986798663) (lf 7986798663))) (node (node (lf 87421443301511) (lf 711652308504789016) (lf 17181638744) (lf 87421443301511)) (node (lf 134702591025301) (lf 9297933715856727310360) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 963869282075787316) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880243) (lf 140750642962500) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1597587) (lf 3457291) (lf 9002758780282980319240) (lf 1597587)) (node (lf 303139) (lf 98961281540148) (lf 9076870048736472842308) (lf 303139)) (node (lf 1466523) (lf 9297978754052024352796) (lf 1466523) (lf 1466523)) (node (lf 12765570287955020955674) (lf 1044920334828765192) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 110512261111941) (lf 3227973) (lf 17181032462) (lf 110512261111941)) (node (lf 3825541129) (lf 819738698689216528) (lf 3825541129) (lf 3825541129)) (node (lf 11953940559313576148996) (lf 6641602578033813061672) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 942183) (lf 1130511268542185492) (lf 942183) (lf 942183))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 9076843001849941131286) (lf 7748434236364146507923)) (node (lf 3154485289) (lf 954863182198259728) (lf 3154485289) (lf 3154485289)) (node (lf 13624713357) (lf 900814488709169196) (lf 13624713357) (lf 13624713357)) (node (lf 7047028777) (lf 972867689868099620) (lf 7047028777) (lf 7047028777))) (node (node (lf 7896026205551489900678) (lf 810737553593761820) (lf 8707610890496253411364) (lf 7896026205551489900678)) (node (lf 34638307581975) (lf 7379562404179991855128) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426781003799) (lf 954863182198456374) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135041812513980596) (lf 1071975468972752984) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 13221568645) (lf 3326231) (lf 8781623031379431981064) (lf 13221568645)) (node (lf 95119098552453) (lf 900825483422752832) (lf 1153056757825585222) (lf 95119098552453)) (node (lf 8389107741) (lf 123155772080156) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 10403020812) (lf 1810525) (lf 1810525))) (node (node (lf 13624270987) (lf 3375445) (lf 1153040261392826382) (lf 13624270987)) (node (lf 1044928033423917192) (lf 10469212176) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1035945575462789314) (lf 95668786282536) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990819) (lf 882790749182656534) (lf 1990819) (lf 1990819))) (node (node (lf 86321931657349) (lf 1335363) (lf 129753513033766) (lf 86321931657349)) (node (lf 4362412049) (lf 6198808653873847435288) (lf 4362412049) (lf 4362412049)) (node (lf 12322848423038629232654) (lf 98967723868206) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1941613) (lf 1071947981182058534) (lf 1941613) (lf 1941613))) (node (node (lf 10330573028832560971784) (lf 864777994370547742) (lf 8781695104366632828964) (lf 10330573028832560971784)) (node (lf 7010591510958326464662) (lf 116558433779736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 8265096213702441074752) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805122822326) (lf 140754334613612) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2617434119) (lf 3260709) (lf 78074720927756) (lf 2617434119)) (node (lf 88859811120682653817520134) (lf 13423370312) (lf 1153055660595642472) (lf 88859811120682653817520134)) (node (lf 516151) (lf 8264916051025648255006) (lf 516151) (lf 516151)) (node (lf 16980353181) (lf 1107970729880502284) (lf 16980353181) (lf 16980353181))) (node (node (lf 774704907278172292) (lf 3440987) (lf 17181081620) (lf 774704907278172292)) (node (lf 3020201997) (lf 900812289282998288) (lf 3020201997) (lf 3020201997)) (node (lf 12101460469257547055112) (lf 7896107275837910876200) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15638241477) (lf 16845668388) (lf 15638241477) (lf 15638241477))) (node (node (lf 1237015) (lf 107215269134352) (lf 130855037943876) (lf 1237015)) (node (lf 31339638464533) (lf 9297870665461944008728) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 117659421818926) (lf 64327403610181) (lf 64327403610181)) (node (lf 7449731119) (lf 1130537659237564472) (lf 7449731119) (lf 7449731119))) (node (node (lf 972878684850651272) (lf 954870334661230632) (lf 7969876246530466807864) (lf 972878684850651272)) (node (lf 11511025036863824265240) (lf 6420223628153316507676) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48934106505241) (lf 1135023662652096590) (lf 48934106505241) (lf 48934106505241)) (node (lf 210014640521278) (lf 8707502788712033533960) (lf 210014640521278) (lf 210014640521278))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 134149546344456) (lf 1138821)) (node (lf 10551960965571011592206) (lf 1135001672419213347) (lf 8560262135479863541828) (lf 10551960965571011592206)) (node (lf 516123) (lf 95667980976156) (lf 516123) (lf 516123)) (node (lf 1008925627905638552) (lf 738675560167014408) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 40134926082057) (lf 3391803) (lf 81373390077966) (lf 40134926082057)) (node (lf 3825541159) (lf 15033172035) (lf 3825541159) (lf 3825541159)) (node (lf 1597507) (lf 105563719991326) (lf 1597507) (lf 1597507)) (node (lf 193520556818524) (lf 1130534357884059662) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 783713206178758790) (lf 3285391) (lf 127553416003606) (lf 783713206178758790)) (node (lf 96218744414351) (lf 954858784151683088) (lf 96218744414351) (lf 96218744414351)) (node (lf 15638012041) (lf 98967589650476) (lf 15638012041) (lf 15638012041)) (node (lf 16577798375) (lf 16375832692) (lf 16577798375) (lf 16577798375))) (node (node (lf 118207768879239) (lf 900803493190197272) (lf 17181769832) (lf 118207768879239)) (node (lf 6936804533563976614036) (lf 95667712540696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 116560312827956) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329415221) (lf 1044943975603830854) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 1409359877) (lf 3293453) (lf 7969876220142187741192) (lf 1409359877)) (node (lf 1351843) (lf 12080930868) (lf 8781623065464292442182) (lf 1351843)) (node (lf 2056347) (lf 105563585773596) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 1130534357481406472) (lf 2056413) (lf 2056413))) (node (node (lf 900812293645844612) (lf 3162439) (lf 1153012773601722382) (lf 900812293645844612)) (node (lf 101716168335525) (lf 954846689523597328) (lf 101716168335525) (lf 101716168335525)) (node (lf 117111478853765) (lf 7822194198753371848744) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 1044920335634071572) (lf 1925349) (lf 1925349))) (node (node (lf 29139004497941) (lf 3416479) (lf 108862657576996) (lf 29139004497941)) (node (lf 4362461225) (lf 954868679756480528) (lf 4362461225) (lf 4362461225)) (node (lf 1941725) (lf 963864884029276204) (lf 1941725) (lf 1941725)) (node (lf 128108541542600) (lf 1130534359360454692) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 31337759301653) (lf 963856087936163868) (lf 8560172045895129923620) (lf 31337759301653)) (node (lf 93696104730989123407757334) (lf 8265006119719660945432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 116560447045686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041811574325428) (lf 140751985139800) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 11074183301) (lf 3440925) (lf 8781695088973470040072) (lf 11074183301)) (node (lf 99517413499013) (lf 963875879145439267) (lf 9076843038133824847960) (lf 99517413499013)) (node (lf 16980123837) (lf 6715371534432717832222) (lf 16980123837) (lf 16980123837)) (node (lf 8389369941) (lf 882790748511567884) (lf 8389369941) (lf 8389369941))) (node (node (lf 24740957921293) (lf 3359063) (lf 1153052356020912142) (lf 24740957921293)) (node (lf 1400875) (lf 783713199668314128) (lf 1400875) (lf 1400875)) (node (lf 1035945575395639430) (lf 98967321215016) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315726437) (lf 972862741730230294) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108257235077) (lf 92369915805712) (lf 17181229094) (lf 117108257235077)) (node (lf 11215908652483279650832) (lf 7084252369413516525592) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1843401) (lf 100067235512366) (lf 1843401) (lf 1843401)) (node (lf 16980484331) (lf 1107976778201088038) (lf 16980484331) (lf 16980484331))) (node (node (lf 101715094462601) (lf 954849988058832926) (lf 1153056755543883812) (lf 101715094462601)) (node (lf 9076653869361651826838) (lf 9298167903037351002136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 117660629778496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056427) (lf 140754334629998) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 127552744914956) (lf 10134560903)) (node (lf 127005338443943) (lf 117660831105102) (lf 1153056760509939822) (lf 127005338443943)) (node (lf 12953575607) (lf 7379481342685233922078) (lf 12953575607) (lf 12953575607)) (node (lf 794719) (lf 698140415144149006) (lf 794719) (lf 794719))) (node (node (lf 25840603766799) (lf 3318163) (lf 8707601874500905631764) (lf 25840603766799)) (node (lf 95119232770189) (lf 11274616848) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147973) (lf 11274928168) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 16845832248) (lf 15906676901) (lf 15906676901))) (node (node (lf 47830836387863) (lf 13086867472) (lf 118760544075846) (lf 47830836387863)) (node (lf 93091568025198314593337380) (lf 7822176175558769311768) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632900) (lf 7084369478396991160372) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040935598) (lf 1130512371275055172) (lf 16040935598) (lf 16040935598))) (node (node (lf 1302683) (lf 783720904101576748) (lf 8560181064089500958776) (lf 1302683)) (node (lf 101717107974297) (lf 7822176177757792567324) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287234073) (lf 16912449614) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249042656) (lf 6051198663690790535176) (lf 17249042656) (lf 17249042656))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 7305649318299359805448) (lf 1138823)) (node (lf 105014031999119) (lf 864786796906020910) (lf 8707908145663846449220) (lf 105014031999119)) (node (lf 1548459) (lf 7822230220953321111580) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 828747552714588168) (lf 778333) (lf 778333))) (node (node (lf 79791760605869319544422404) (lf 3350935) (lf 107761669537806) (lf 79791760605869319544422404)) (node (lf 57728185999399) (lf 16912449603) (lf 57728185999399) (lf 57728185999399)) (node (lf 680003) (lf 954849988058923038) (lf 680003) (lf 680003)) (node (lf 141302345490649) (lf 1130485979774369812) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1140957193) (lf 3277173) (lf 7969822184643240591382) (lf 1140957193)) (node (lf 131404458746023) (lf 819754091852234768) (lf 131404458746023) (lf 131404458746023)) (node (lf 5302214667) (lf 7822239236948668891180) (lf 5302214667) (lf 5302214667)) (node (lf 16040911047) (lf 2097179) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782145171) (lf 10939990040) (lf 135255903092846) (lf 118209782145171)) (node (lf 9002857884217955877012) (lf 8264952076524132401176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 9298167918430513791028) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724904574675183108148) (lf 1130534361642156102) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483134469) (lf 3375377) (lf 7969885227341442498568) (lf 2483134469)) (node (lf 1351717) (lf 900819985864613942) (lf 8781695123058330501190) (lf 1351717)) (node (lf 4362575917) (lf 963856087936253980) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 1130538755527983112) (lf 2056415) (lf 2056415))) (node (node (lf 1138699) (lf 3293511) (lf 8781532962685419290638) (lf 1138699)) (node (lf 128105521160359) (lf 756690501989793808) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630279) (lf 6641611585233067819048) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 1130537656821645332) (lf 1925351) (lf 1925351))) (node (node (lf 46732801187861) (lf 3359103) (lf 130852890460196) (lf 46732801187861)) (node (lf 532527) (lf 116553870327824) (lf 532527) (lf 532527)) (node (lf 14832672909) (lf 116559775957036) (lf 14832672909) (lf 14832672909)) (node (lf 128108541313192) (lf 1130511269750145062) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 48932092846103) (lf 13087506460) (lf 8707755005684329529380) (lf 48932092846103)) (node (lf 105015777091751) (lf 109961363914776) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 123157516910646) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 1130534363923857512) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1105927) (lf 3408159) (lf 8781713103371979554824) (lf 1105927)) (node (lf 8412490009117514285188) (lf 12885450816) (lf 9076870059731589120088) (lf 8412490009117514285188)) (node (lf 12684992669) (lf 8264898036627138740254) (lf 12684992669) (lf 12684992669)) (node (lf 1843421) (lf 972862741059141644) (lf 1843421) (lf 1843421))) (node (node (lf 9887652990688889487364) (lf 3490135) (lf 90169885884436) (lf 9887652990688889487364)) (node (lf 15772000427) (lf 954849988058529808) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 7822239234749645635624) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 1130533258909286422) (lf 7852630117) (lf 7852630117))) (node (node (lf 117110136348821) (lf 107213926793232) (lf 127555697705016) (lf 117110136348821)) (node (lf 12148170899) (lf 85772107743256) (lf 12148170899) (lf 12148170899)) (node (lf 102158438002440724053245970) (lf 900815588220796974) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 15906676909) (lf 1130511270958104632) (lf 15906676909) (lf 15906676909))) (node (node (lf 119307280490633) (lf 13087522846) (lf 8707836071577133973542) (lf 119307280490633)) (node (lf 31339772813353) (lf 6420178592157042720796) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061472918) (lf 13422411848) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020088509751603462204) (lf 6124949611188743929864) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 11208351879) (lf 3326247) (lf 17181016076) (lf 11208351879)) (node (lf 100617059360903) (lf 138546787237955) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292319) (lf 95668115193886) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 738675560569667598) (lf 6376054815) (lf 6376054815))) (node (node (lf 25840603750407) (lf 3473761) (lf 8560117993903508357140) (lf 25840603750407)) (node (lf 130303739076749) (lf 819749693805658128) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490512009) (lf 123156577386536) (lf 13490512009) (lf 13490512009)) (node (lf 1892455) (lf 13288128539) (lf 1892455) (lf 1892455))) (node (node (lf 47832446984211) (lf 1335312) (lf 134153707094086) (lf 47832446984211)) (node (lf 101716973740181) (lf 9297915701458217795608) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400518164) (lf 9297978767246163886132) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 909421) (lf 1130531062973005892) (lf 909421) (lf 909421))) (node (node (lf 10478020865789331144716) (lf 878300894926897196) (lf 8707836081472738623544) (lf 10478020865789331144716)) (node (lf 106115288703145) (lf 6715389547731715719196) (lf 106115288703145) (lf 106115288703145)) (node (lf 123709622509781) (lf 138552693194836) (lf 123709622509781) (lf 123709622509781)) (node (lf 17248813248) (lf 8781316786604770230280) (lf 17248813248) (lf 17248813248))))) (node (node (node (node (lf 1204363) (lf 3211529) (lf 9002749773083725561864) (lf 1204363)) (node (lf 999903581552459926) (lf 11677491246) (lf 1153049061109858372) (lf 999903581552459926)) (node (lf 1564843) (lf 7084369465202851627036) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 891797947497889800) (lf 778323) (lf 778323))) (node (node (lf 110511187370119) (lf 3522881) (lf 129751902421006) (lf 110511187370119)) (node (lf 7046766629) (lf 756688302966505488) (lf 7046766629) (lf 7046766629)) (node (lf 1728707) (lf 117658348077086) (lf 1728707) (lf 1728707)) (node (lf 17248821465) (lf 747682760227078164) (lf 17248821465) (lf 17248821465))) (node (node (lf 12013707411) (lf 3252619) (lf 8560262110191096102934) (lf 12013707411)) (node (lf 1071952929991475342) (lf 12080021520) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1663173) (lf 7822284272944942678060) (lf 1663173) (lf 1663173)) (node (lf 15503777959) (lf 1130494776941264932) (lf 15503777959) (lf 15503777959))) (node (node (lf 6715326495144419672198) (lf 1135014318682636312) (lf 17181884534) (lf 6715326495144419672198)) (node (lf 65424767508519) (lf 7822239225953552613400) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 8265006136212335362102) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 140754334302278) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630814725) (lf 3195157) (lf 9076689871766028861448) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 1008913531129298998) (lf 9003074066341757288518) (lf 88255274378863047984037892)) (node (lf 4094074909) (lf 116558702215196) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 698139315498287116) (lf 1728667) (lf 1728667))) (node (node (lf 9597722763) (lf 3359055) (lf 8781541969884674048014) (lf 9597722763)) (node (lf 128104447385737) (lf 819740897712504848) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217821732469624815622) (lf 783718699374067752) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 738675561106538518) (lf 1990891) (lf 1990891))) (node (node (lf 117108257235091) (lf 3473791) (lf 107763280150566) (lf 117108257235091)) (node (lf 368681) (lf 1135023662652096528) (lf 368681) (lf 368681)) (node (lf 43435743043599) (lf 123156845821996) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726059) (lf 1130522264866586662) (lf 15906726059) (lf 15906726059))) (node (node (lf 48932092846089) (lf 774706001822973982) (lf 8707836070477622345764) (lf 48932092846089)) (node (lf 135802102669463) (lf 10201186328) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 1008911876090347584) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805928259798) (lf 140753058881640) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 4764803079) (lf 3522847) (lf 9076870015751124008968) (lf 4764803079)) (node (lf 30239724216359) (lf 109964249645128) (lf 8781713156148537688168) (lf 30239724216359)) (node (lf 4362592311) (lf 7379472335485979164702) (lf 4362592311) (lf 4362592311)) (node (lf 16980353237) (lf 1071941932861472780) (lf 16980353237) (lf 16980353237))) (node (node (lf 95118293049477) (lf 3277145) (lf 127553281785876) (lf 95118293049477)) (node (lf 1417261) (lf 783718697226534928) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 9297978760649094119464) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 1130537656955863062) (lf 7852564517) (lf 7852564517))) (node (node (lf 7822230220957885309074) (lf 107214463729680) (lf 108864805060676) (lf 7822230220957885309074)) (node (lf 16308920467) (lf 6420178589958019465240) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 1008901980485697582) (lf 16309215443) (lf 16309215443)) (node (lf 7449927759) (lf 1130531062167699512) (lf 7449927759) (lf 7449927759))) (node (node (lf 972861642219094152) (lf 783718705078321192) (lf 1153051258119880742) (lf 972861642219094152)) (node (lf 35737953542185) (lf 711654508266242076) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106603593) (lf 123158724870216) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445872513900345000124) (lf 78074452492296) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 8560036924712169029644) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 14227767363) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197744825) (lf 98966650126366) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321431) (lf 882790748645785614) (lf 15101321431) (lf 15101321431))) (node (node (lf 81605370723237347941498886) (lf 3162467) (lf 1153040261795479572) (lf 81605370723237347941498886)) (node (lf 1062952877763674252) (lf 954857684640038928) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14564270277) (lf 7822203208151649861676) (lf 14564270277) (lf 14564270277)) (node (lf 7047274535) (lf 14496784472) (lf 7047274535) (lf 7047274535))) (node (node (lf 84023517546408279781031942) (lf 138546787147792) (lf 129756868477016) (lf 84023517546408279781031942)) (node (lf 103916265447573) (lf 774702704026288152) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470319301) (lf 8265006135112823734324) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 1098986071620747332) (lf 16577896691) (lf 16577896691))) (node (node (lf 121506572181645) (lf 900827139401121836) (lf 1153051259327840312) (lf 121506572181645)) (node (lf 864792845495992488) (lf 7895981168451274506268) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123709622509721) (lf 698134917183275016) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195139) (lf 91268592222216) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 127552476479496) (lf 155653)) (node (lf 8117414155484147122316) (lf 11544059948) (lf 8707755023276515573828) (lf 8117414155484147122316)) (node (lf 516157) (lf 783712102304301084) (lf 516157) (lf 516157)) (node (lf 123709622395033) (lf 1130485978969063432) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 22541666230281) (lf 3211577) (lf 8781695091172493295628) (lf 22541666230281)) (node (lf 31338833174565) (lf 14362001475) (lf 31338833174565) (lf 31338833174565)) (node (lf 140750441922748) (lf 864777995108745246) (lf 140750441922748) (lf 140750441922748)) (node (lf 1585320401457348696) (lf 1044920335231418382) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 95667109314694) (lf 3211625) (lf 107762206408726) (lf 95667109314694)) (node (lf 7449468967) (lf 864786790262095888) (lf 7449468967) (lf 7449468967)) (node (lf 128106595131529) (lf 810742496161595436) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 15973179502) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615985504407) (lf 878296495538143256) (lf 129757942218856) (lf 100615985504407)) (node (lf 134702859460773) (lf 6641611576436974796824) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311307415701) (lf 12080234548) (lf 119311307415701) (lf 119311307415701)) (node (lf 16309182643) (lf 140754334285892) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 1153012773199069192) (lf 7158066364012550996100)) (node (lf 319523) (lf 954862087988478004) (lf 1153052359644790852) (lf 319523)) (node (lf 2056371) (lf 864776895597117468) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 1130531058946473992) (lf 1827037) (lf 1827037))) (node (node (lf 110512261243017) (lf 3260741) (lf 6125057700878335901710) (lf 110512261243017)) (node (lf 7046897705) (lf 864774695634010128) (lf 7046897705) (lf 7046897705)) (node (lf 97926681115941660810297348) (lf 7084324435803647606824) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843843) (lf 891797948303196180) (lf 843843) (lf 843843))) (node (node (lf 1220629) (lf 3219847) (lf 91270471270436) (lf 1220629)) (node (lf 4362461229) (lf 12214255632) (lf 4362461229) (lf 4362461229)) (node (lf 1810629) (lf 7896107278036934131756) (lf 1810629) (lf 1810629)) (node (lf 13282128667113555558440) (lf 1044925283906158628) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7896026205551422750854) (lf 900805692213452828) (lf 1153012775078117412) (lf 7896026205551422750854)) (node (lf 65424633159703) (lf 864774696573861912) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 963870381587415094) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513849524) (lf 1130534362850115672) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 10000375941) (lf 3424537) (lf 9076770936559321677832) (lf 10000375941)) (node (lf 125905692598437) (lf 900827140743299136) (lf 8707908156658962727000) (lf 125905692598437)) (node (lf 12953559221) (lf 138548935098396) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 16845471756) (lf 6510321749) (lf 6510321749))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 8781695092272004923406) (lf 7453250302387237781643)) (node (lf 8560118005452542083208) (lf 1134992876326060048) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 963880284776317062) (lf 7084360464600666636328) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1597603) (lf 1130511268676403222) (lf 1597603) (lf 1597603))) (node (node (lf 99516339658901) (lf 89620398407696) (lf 130853024677926) (lf 99516339658901)) (node (lf 532521) (lf 6420169582758764707864) (lf 532521) (lf 532521)) (node (lf 12322920480632667160590) (lf 7379517380278345973806) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389501035) (lf 1130534359494672422) (lf 8389501035) (lf 8389501035))) (node (node (lf 84122774184073) (lf 900806791725080606) (lf 1153049058962374692) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 9298113859841822457880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 116561118134336) (lf 135804653068487) (lf 135804653068487)) (node (lf 1112522164304265398) (lf 1130537662861443182) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764917767) (lf 3309861) (lf 90169349013516) (lf 4764917767)) (node (lf 88859811120685952352403462) (lf 1135017065582231619) (lf 1153056760107286632) (lf 88859811120685952352403462)) (node (lf 4228243487) (lf 94568603549726) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 1130538755796418572) (lf 1826911) (lf 1826911))) (node (node (lf 1171471) (lf 3473755) (lf 7231862348601457147924) (lf 1171471)) (node (lf 7315234853) (lf 92364211552272) (lf 7315234853) (lf 7315234853)) (node (lf 12101532535098123517960) (lf 109962437656616) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15638241445) (lf 11141341222) (lf 15638241445) (lf 15638241445))) (node (node (lf 17044108140563) (lf 109962102112272) (lf 134153572876356) (lf 17044108140563)) (node (lf 64325255864357) (lf 6346436649659320827928) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 9298122879135705120814) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040935654) (lf 1130538758749208632) (lf 16040935654) (lf 16040935654))) (node (node (lf 237595) (lf 11275624488) (lf 8560172056890246201400) (lf 237595)) (node (lf 11511056563710483300376) (lf 6641584557038233780252) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 53332287332425) (lf 14362001486) (lf 53332287332425) (lf 53332287332425)) (node (lf 210014103650366) (lf 9002650693891923230728) (lf 210014103650366) (lf 210014103650366))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 135249057988616) (lf 1204357)) (node (lf 10551960982613777399830) (lf 1135001675037114412) (lf 8707836088069808390212) (lf 10551960982613777399830)) (node (lf 11584834534455200006170) (lf 9297942725255005323292) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 977398781112287384) (lf 1130493675550572552) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 79790579942186610048679940) (lf 3473723) (lf 8781325797102559870990) (lf 79790579942186610048679940)) (node (lf 2751782921) (lf 15033983072) (lf 2751782921) (lf 2751782921)) (node (lf 565315) (lf 9298023791147809767454) (lf 565315) (lf 565315)) (node (lf 193520556818520) (lf 1107970730014720014) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 9346855575561) (lf 3482023) (lf 135249997512726) (lf 9346855575561)) (node (lf 131403384971431) (lf 963865983540641808) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668906121) (lf 9297969755648862617644) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 16509747227) (lf 15638257863) (lf 15638257863))) (node (node (lf 118209782161559) (lf 107212584894488) (lf 134156257230956) (lf 118209782161559)) (node (lf 9002857885867424759972) (lf 6715425574329711493144) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 9298113875234985246772) (lf 134704470204565) (lf 134704470204565)) (node (lf 64329148440629) (lf 1130531063107223622) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 8560172030501967134728) (lf 2483101701)) (node (lf 1368227) (lf 12080144436) (lf 9076770970644182138950) (lf 1368227)) (node (lf 9224227824150015983770) (lf 9298023790048298139676) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 1098963530357309448) (lf 1810587) (lf 1810587))) (node (node (lf 7379454317793297612932) (lf 3211591) (lf 7305793436785970806798) (lf 7379454317793297612932)) (node (lf 92919941079177) (lf 1008889885857349648) (lf 92919941079177) (lf 92919941079177)) (node (lf 15369674949) (lf 8264916056523206393896) (lf 15369674949) (lf 15369674949)) (node (lf 1990885) (lf 1130531059751780372) (lf 1990885) (lf 1990885))) (node (node (lf 46731190542357) (lf 3441021) (lf 118758262374436) (lf 46731190542357)) (node (lf 3154452497) (lf 12885426192) (lf 3154452497) (lf 3154452497)) (node (lf 1810573) (lf 11543363628) (lf 1810573) (lf 1810573)) (node (lf 128108541542568) (lf 828753601303609382) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 48929945346069) (lf 1008913529384468508) (lf 8781532974780047196196) (lf 48929945346069)) (node (lf 93696104730988573316399126) (lf 105563317338136) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038389123694614) (lf 9298113876334496874550) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 140754334449752) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221666949) (lf 3490077) (lf 9003056017858387312648) (lf 13221666949)) (node (lf 125906229502117) (lf 1008911880586788928) (lf 1153049062452035672) (lf 125906229502117)) (node (lf 12685058221) (lf 7084306415907579953182) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 1130511268005314572) (lf 6241820701) (lf 6241820701))) (node (node (lf 24740957888517) (lf 3408215) (lf 1153056754067488782) (lf 24740957888517)) (node (lf 3154485291) (lf 810734797835190288) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 9297969753449839362088) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 1130522263792844822) (lf 7852597349) (lf 7852597349))) (node (node (lf 117110136316053) (lf 107213658325008) (lf 107764488110136) (lf 117110136316053)) (node (lf 1466419) (lf 702645109988229144) (lf 1466419) (lf 1466419)) (node (lf 1835208) (lf 7822284274044454305838) (lf 1835208) (lf 1835208)) (node (lf 15906726061) (lf 1130538757541249062) (lf 15906726061) (lf 15906726061))) (node (node (lf 119307280507017) (lf 963857187447791646) (lf 8560118003799113007142) (lf 119307280507017)) (node (lf 9076653868811560468630) (lf 138548666662936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 123158187999296) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 1130538762775740532) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208302727) (lf 3227943) (lf 129751768203276) (lf 11208302727)) (node (lf 100616656707719) (lf 123158389325902) (lf 1153056760912593012) (lf 100616656707719)) (node (lf 12953575599) (lf 783713201815928862) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 1130485979371716622) (lf 6510338079) (lf 6510338079))) (node (node (lf 43432789811215) (lf 3375457) (lf 7231952420594004721684) (lf 43432789811215)) (node (lf 130303739125925) (lf 1134999473395925008) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 116559507521576) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 13153894427) (lf 16443547845) (lf 16443547845))) (node (node (lf 47832447000599) (lf 116553870237712) (lf 127556637229126) (lf 47832447000599)) (node (lf 93091568025198314593337364) (lf 7895963151853741735960) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762089264516544363790356) (lf 7822239241346715402292) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040902830) (lf 972885282054144068) (lf 16040902830) (lf 16040902830))) (node (node (lf 1269907) (lf 878297596391964716) (lf 8707755016679445807160) (lf 1269907)) (node (lf 106115288719529) (lf 92369446043676) (lf 106115288719529) (lf 106115288719529)) (node (lf 12691792317210438565960) (lf 117661971955796) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17249042624) (lf 6124985639985762959368) (lf 17249042624) (lf 17249042624))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 7969732104954111623176) (lf 1204359)) (node (lf 122606218043535) (lf 107214061289518) (lf 8781695121958818873412) (lf 122606218043535)) (node (lf 1548443) (lf 8264952078723155656732) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 1130504670667014152) (lf 761939) (lf 761939))) (node (node (lf 79791760605869320014209030) (lf 3375425) (lf 108861181181966) (lf 79791760605869320014209030)) (node (lf 57727112241161) (lf 16913031292) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 10603839518) (lf 1614019) (lf 1614019)) (node (lf 17248821471) (lf 9932333076) (lf 17248821471) (lf 17248821471))) (node (node (lf 1224988445433233416) (lf 3309941) (lf 9076626829067826954262) (lf 1224988445433233416)) (node (lf 131403384938639) (lf 864790088797028368) (lf 131403384938639) (lf 131403384938639)) (node (lf 12175328513094792527882) (lf 100067101294636) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911015) (lf 2097307) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615985488007) (lf 10201096216) (lf 17181818990) (lf 100615985488007)) (node (lf 9002857885867424645268) (lf 98966247473176) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 138550545711156) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576213) (lf 1130537660177088582) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630618117) (lf 3457297) (lf 8560181037701221892104) (lf 4630618117)) (node (lf 29140078370853) (lf 900827140072210486) (lf 9076843028238220197958) (lf 29140078370853)) (node (lf 4362575901) (lf 10469621788) (lf 4362575901) (lf 4362575901)) (node (lf 1826971) (lf 140747891343368) (lf 1826971) (lf 1826971))) (node (node (lf 1006739467) (lf 3342663) (lf 1153029266276384782) (lf 1006739467)) (node (lf 128104447402121) (lf 774704900767711248) (lf 128104447402121) (lf 128104447402121)) (node (lf 47834058006599) (lf 6715398561528040243240) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 1130538756333289492) (lf 1990887) (lf 1990887))) (node (node (lf 83418980840614172431630340) (lf 3383707) (lf 135250937036836) (lf 83418980840614172431630340)) (node (lf 385041) (lf 638992) (lf 385041) (lf 385041)) (node (lf 15906414733) (lf 9298113870836938735660) (lf 15906414733) (lf 15906414733)) (node (lf 128108407095464) (lf 891803996086911014) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 31337759285257) (lf 1134996726765027356) (lf 9002902910864219226148) (lf 31337759285257)) (node (lf 135802505339063) (lf 9298059816646293913624) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881991) (lf 138550679928886) (lf 122610110881991) (lf 122610110881991)) (node (lf 13798700558169410289718) (lf 1130537662458789992) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1006706695) (lf 3440927) (lf 9003074032256896827400) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 13087801408) (lf 1153052360986968152) (lf 8412526037914533249156)) (node (lf 16980091053) (lf 92369580261406) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 1044920335097200652) (lf 16980386013) (lf 16980386013))) (node (node (lf 95118293049483) (lf 3539287) (lf 107762072190996) (lf 95118293049483)) (node (lf 11745452171) (lf 10603446288) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745223) (lf 7896026211044618059816) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693637) (lf 1071941933532561430) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136283269) (lf 95668450738192) (lf 129754720993336) (lf 117110136283269)) (node (lf 16308936883) (lf 9297861658262689251352) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 109962840309806) (lf 14430150867) (lf 14430150867)) (node (lf 16980484269) (lf 1130512370469748792) (lf 16980484269) (lf 16980484269))) (node (node (lf 119309428007061) (lf 1134993975838007326) (lf 1153040263003439142) (lf 119309428007061)) (node (lf 31339772813337) (lf 6641539521041959993372) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 7896161336625625464904) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719085) (lf 8559919828922833928200) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13355835527) (lf 3244337) (lf 7305649320498383061004) (lf 13355835527)) (node (lf 127005875364007) (lf 963886874261880899) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819226783) (lf 6715425577628246376478) (lf 12819226783) (lf 12819226783)) (node (lf 778319) (lf 747682759824424974) (lf 778319) (lf 778319))) (node (node (lf 43432789794823) (lf 3490145) (lf 7969885233938512265236) (lf 43432789794823)) (node (lf 846771849111306380) (lf 864785690750451728) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906183) (lf 138549740404776) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449944167) (lf 13288824902) (lf 7449944167) (lf 7449944167))) (node (node (lf 47830836371463) (lf 548880) (lf 135253218738246) (lf 47830836371463)) (node (lf 134702591025331) (lf 6641602569237720039448) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307530437) (lf 7379562419573154644020) (lf 119311307530437) (lf 119311307530437)) (node (lf 909417) (lf 1130533261996294212) (lf 909417) (lf 909417))) (node (node (lf 10478164980977407000588) (lf 819749693805658147) (lf 8781623057767711047736) (lf 10478164980977407000588)) (node (lf 106115288703129) (lf 7084324429206577840156) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441764553) (lf 123159664394326) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304157438144) (lf 82472499068936) (lf 141304157438144) (lf 141304157438144))))) (node (node (node (node (lf 1335435) (lf 3227913) (lf 1153011673687425032) (lf 1335435)) (node (lf 999903581552459918) (lf 13087653934) (lf 8781713136357328388164) (lf 999903581552459918)) (node (lf 1564827) (lf 7822239228152575868956) (lf 1564827) (lf 1564827)) (node (lf 778315) (lf 1130512367248523272) (lf 778315) (lf 778315))) (node (node (lf 110512261111943) (lf 3547567) (lf 130851414065166) (lf 110512261111943)) (node (lf 31338833158153) (lf 774702701744422928) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 123155906297886) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942040) (lf 1130494775867523092) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 14161191059) (lf 3277175) (lf 8707836062781040951318) (lf 14161191059)) (node (lf 1071961176664260750) (lf 1135006070465789968) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1941707) (lf 8265006130714777223212) (lf 1941707) (lf 1941707)) (node (lf 9076870068535266164902) (lf 882795697320525860) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7895918115861830975622) (lf 756694358065217564) (lf 6789149506826970382372) (lf 7895918115861830975622)) (node (lf 65424767508503) (lf 8264961083723387158552) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254343) (lf 105565330604086) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461493) (lf 1044953871208480856) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 9463472261) (lf 3277077) (lf 1153030365385375752) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 12215148598) (lf 1153051260267364422) (lf 88255274414891845003001860)) (node (lf 8389107765) (lf 9298113862040845713436) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 1130484879725854732) (lf 2056395) (lf 2056395))) (node (node (lf 11476770955) (lf 3408207) (lf 8560262105793049591822) (lf 11476770955)) (node (lf 128105521160329) (lf 864776894657298448) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023060679) (lf 7822203205952626606120) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 747682760361295894) (lf 1925315) (lf 1925315))) (node (node (lf 99516339626131) (lf 3506559) (lf 108862791794726) (lf 99516339626131)) (node (lf 4362444817) (lf 14362001424) (lf 4362444817) (lf 4362444817)) (node (lf 61028197556239) (lf 138550008840236) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943819) (lf 1044926383417786406) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330573011789929414664) (lf 810734798842003486) (lf 8781623046772594769956) (lf 10330573011789929414664)) (node (lf 135801968418983) (lf 1134990677303214104) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415255) (lf 12885540928) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805928259766) (lf 140754334580840) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1543626759) (lf 3178789) (lf 1153052355618258952) (lf 1543626759)) (node (lf 88858040197222780681601030) (lf 963880284506996808) (lf 9003074085033454960744) (lf 88858040197222780681601030)) (node (lf 4362592287) (lf 774706002561171486) (lf 4362592287) (lf 4362592287)) (node (lf 14832803997) (lf 1130534357749841932) (lf 14832803997) (lf 14832803997))) (node (node (lf 10537246853) (lf 3342681) (lf 130851816718356) (lf 10537246853)) (node (lf 3020251173) (lf 810740295393411088) (lf 3020251173) (lf 3020251173)) (node (lf 48933166948361) (lf 8265006128515753967656) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 1107970730551590934) (lf 6778560549) (lf 6778560549))) (node (node (lf 7822230218758660702340) (lf 100059182293008) (lf 118760409858116) (lf 7822230218758660702340)) (node (lf 8929043885775664726162) (lf 7084261376612771282968) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 11677581358) (lf 14430134419) (lf 14430134419)) (node (lf 909391) (lf 1130533261190987832) (lf 909391) (lf 909391))) (node (node (lf 972878684850667668) (lf 878297596123529256) (lf 9003083055948826001446) (lf 972878684850667668)) (node (lf 35737953542169) (lf 7822131141761518780444) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106603545) (lf 138551887888456) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445872513899808129212) (lf 6051171642093026263048) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 7305658333200028598407) (lf 3506485) (lf 8707754992490189996044) (lf 7305658333200028598407)) (node (lf 8486322021408760414342) (lf 14228676692) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 141300197728441) (lf 9297969747952281223198) (lf 141300197728441) (lf 141300197728441)) (node (lf 15101321375) (lf 1130511268139532302) (lf 15101321375) (lf 15101321375))) (node (node (lf 96217938911371) (lf 3228003) (lf 8707908119275567382548) (lf 96217938911371)) (node (lf 8707709974640019669132) (lf 1008900880973791248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638012101) (lf 8264925065921484406828) (lf 15638012101) (lf 15638012101)) (node (lf 7986864231) (lf 16846094424) (lf 7986864231) (lf 7986864231))) (node (node (lf 87421443301523) (lf 138551552344080) (lf 130856380121176) (lf 87421443301523)) (node (lf 134702859493557) (lf 7822194189957278826520) (lf 134702859493557) (lf 134702859493557)) (node (lf 117112149942421) (lf 105565196386356) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662547) (lf 1130537660042870852) (lf 16443662547) (lf 16443662547))) (node (node (lf 846763051944411276) (lf 107213927071788) (lf 1153055657374416952) (lf 846763051944411276)) (node (lf 864792845495992472) (lf 94568469331996) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441666201) (lf 698136016694919176) (lf 119311441666201) (lf 119311441666201)) (node (lf 3219847) (lf 101164197019656) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 129751499767816) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 11543273516) (lf 9076689904751377694788) (lf 1302559)) (node (lf 499739) (lf 7822203199355556839452) (lf 499739) (lf 499739)) (node (lf 1008925627905638600) (lf 10402988040) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 40133852274697) (lf 3277113) (lf 1153049057351761932) (lf 40133852274697)) (node (lf 22542605918217) (lf 14362894422) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441922744) (lf 7822284265248361283614) (lf 140750441922744) (lf 140750441922744)) (node (lf 1585320401457348696) (lf 1130531059349127182) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 95668115988618) (lf 3260777) (lf 108861718052886) (lf 95668115988618)) (node (lf 7449468943) (lf 900815587817930768) (lf 7449468943) (lf 7449468943)) (node (lf 15638143177) (lf 7822230229749414133804) (lf 15638143177) (lf 15638143177)) (node (lf 6912794663) (lf 16846274670) (lf 6912794663) (lf 6912794663))) (node (node (lf 118208171548823) (lf 810737553325326360) (lf 134155988795496) (lf 118208171548823)) (node (lf 134702859460757) (lf 7084333434206809341976) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771093) (lf 1135006070466002996) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 972886381565771846) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1089541) (lf 3195149) (lf 1153022668803866632) (lf 1089541)) (node (lf 352291) (lf 954870335466537012) (lf 8560262136579375169606) (lf 352291)) (node (lf 1400987) (lf 7822284264148849655836) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 1130533257969762312) (lf 1810643) (lf 1810643))) (node (node (lf 756688309476966532) (lf 3293509) (lf 8781388847497343172622) (lf 756688309476966532)) (node (lf 7046766601) (lf 900803493189845008) (lf 7046766601) (lf 7046766601)) (node (lf 11953940565910645915652) (lf 7379472340983537303592) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 106994141370981130044981282) (lf 1130512368053829652) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 15944596496403) (lf 3375485) (lf 101166076067876) (lf 15944596496403)) (node (lf 3154485265) (lf 1135007169977434128) (lf 3154485265) (lf 3154485265)) (node (lf 1941701) (lf 109962706092076) (lf 1941701) (lf 1941701)) (node (lf 128108608430249) (lf 1062939682415673380) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1253401) (lf 954852741669879836) (lf 8560118002699601379364) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 7822284261949826400280) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 1008906378532208694) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1103514964915290292) (lf 1130537661385048152) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074117765) (lf 3375389) (lf 1153040260990173192) (lf 11074117765)) (node (lf 99517145063557) (lf 105558351282211) (lf 8781695132953935151192) (lf 99517145063557)) (node (lf 12953559213) (lf 6346436652957855711262) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 738675560435449868) (lf 8389402717) (lf 8389402717))) (node (node (lf 1155085) (lf 3424597) (lf 9003083042754686468110) (lf 1155085)) (node (lf 1044936279962468488) (lf 756691601501437968) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1035937878814244998) (lf 7379508369780556333096) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8929278100447367282850) (lf 891797948437413910) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117108525703317) (lf 107212584452112) (lf 134151559610406) (lf 117108525703317)) (node (lf 335889) (lf 6641530511643681980440) (lf 335889) (lf 335889)) (node (lf 12322920488879339945998) (lf 819750794927980590) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389501029) (lf 1098969578946330662) (lf 8389501029) (lf 8389501029))) (node (node (lf 101715094462613) (lf 86866653634590) (lf 1153051257985663012) (lf 101715094462613)) (node (lf 9076653869361651925142) (lf 117657945423896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 9298113881832055013440) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072827) (lf 1108016360619688046) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4765048839) (lf 3326245) (lf 101164465455116) (lf 4765048839)) (node (lf 100617059377319) (lf 116553870327875) (lf 1153052362329145452) (lf 100617059377319)) (node (lf 516143) (lf 6641611579735509680158) (lf 516143) (lf 516143)) (node (lf 6510338135) (lf 140754333827084) (lf 6510338135) (lf 6510338135))) (node (node (lf 17043571204107) (lf 3490139) (lf 7969732111551181389844) (lf 17043571204107)) (node (lf 7315234829) (lf 954855485616750608) (lf 7315234829) (lf 7315234829)) (node (lf 13490512069) (lf 9298059825442386935848) (lf 13490512069) (lf 13490512069)) (node (lf 16443613413) (lf 16845684774) (lf 16443613413) (lf 16443613413))) (node (node (lf 30238247673875) (lf 109955995164688) (lf 135253084520516) (lf 30238247673875)) (node (lf 64325255864341) (lf 6641584554839210524696) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 123156980039726) (lf 64327403610133) (lf 64327403610133)) (node (lf 131407344877742) (lf 140754334187576) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 253979) (lf 13087604776) (lf 8707746009480191049784) (lf 253979)) (node (lf 106115288719541) (lf 7084306414808068325404) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287332377) (lf 1135024762163740750) (lf 53332287332377) (lf 53332287332377)) (node (lf 1720439936224313406) (lf 1152999579059339272) (lf 1720439936224313406) (lf 1720439936224313406))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 17180983304) (lf 1335429)) (node (lf 10551960982613777399822) (lf 1135001672419401772) (lf 9076770969544670511172) (lf 10551960982613777399822)) (node (lf 1564861) (lf 6715425576528734748700) (lf 1564861) (lf 1564861)) (node (lf 1008925627905540248) (lf 747682759421771784) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 79791760533807327459983364) (lf 3506491) (lf 91268994875406) (lf 79791760533807327459983364)) (node (lf 7046766631) (lf 1135030264486920288) (lf 7046766631) (lf 7046766631)) (node (lf 581699) (lf 109961766567966) (lf 581699) (lf 581699)) (node (lf 193520556802136) (lf 140754333843470) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 1140973581) (lf 3178869) (lf 17181098006) (lf 1140973581)) (node (lf 131403384971407) (lf 1008901980485435408) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262138234951729288) (lf 7084369473998944649260) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 16510050422) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615985488019) (lf 954852741401444376) (lf 135255768875116) (lf 100615985488019)) (node (lf 9002857885867424759956) (lf 7084360455804573614104) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 117659824472116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329300533) (lf 1130533262130511942) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 4630585349) (lf 3211535) (lf 8707745983091911983112) (lf 4630585349)) (node (lf 1400995) (lf 1135006073083625524) (lf 1153040265150922822) (lf 1400995)) (node (lf 1548349) (lf 109961632350236) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 1130537656016338952) (lf 1827027) (lf 1827027))) (node (node (lf 900812294652502150) (lf 3227975) (lf 7969876223440722624526) (lf 900812294652502150)) (node (lf 128104447402149) (lf 10200743952) (lf 128104447402149) (lf 128104447402149)) (node (lf 14295801989) (lf 94569274638376) (lf 14295801989) (lf 14295801989)) (node (lf 1876163) (lf 1071941933398343700) (lf 1876163) (lf 1876163))) (node (node (lf 46732801155093) (lf 3506557) (lf 127554355527716) (lf 46732801155093)) (node (lf 385065) (lf 963880277192015888) (lf 385065) (lf 385065)) (node (lf 1941645) (lf 1135001672419491884) (lf 1941645) (lf 1941645)) (node (lf 1049465172316979368) (lf 1130504672680280102) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 31337759301641) (lf 10940022812) (lf 7969885242734605287460) (lf 31337759301641)) (node (lf 101717107957927) (lf 9298023787849274884120) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 117659958689846) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986896983) (lf 1130533264412213352) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 13221798021) (lf 3522845) (lf 9076842994153359736840) (lf 13221798021)) (node (lf 6641602578041397330052) (lf 1008913531800387648) (lf 8781713147352444665944) (lf 6641602578041397330052)) (node (lf 12685058205) (lf 756691604051656734) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 891797947766325260) (lf 8389369885) (lf 8389369885))) (node (node (lf 80999653353768227677749252) (lf 3424599) (lf 82473304375316) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 864777994168942608) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 7084369471799921393704) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 1044920335768289302) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516339626117) (lf 94560953065488) (lf 108863999754296) (lf 99516339626117)) (node (lf 3691421747) (lf 7822122132363240767512) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 105564793733166) (lf 1728595) (lf 1728595)) (node (lf 16980484325) (lf 140748629696550) (lf 16980484325) (lf 16980484325))) (node (node (lf 119309428007063) (lf 10940039198) (lf 1153022670817132582) (lf 119309428007063)) (node (lf 1515577) (lf 6198817663272125448220) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 9298167925027583557696) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436585662906428) (lf 140754334695542) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 13355786375) (lf 3260711) (lf 134149814779916) (lf 13355786375)) (node (lf 127005875314855) (lf 639043) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575583) (lf 7822203200455068467230) (lf 12953575583) (lf 12953575583)) (node (lf 6376054863) (lf 10403037198) (lf 6376054863) (lf 6376054863))) (node (node (lf 43433863553039) (lf 3408225) (lf 7305739396888977145876) (lf 43433863553039)) (node (lf 103915460010125) (lf 783720896249823248) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270279) (lf 9298113868637915480104) (lf 14564270279) (lf 14564270279)) (node (lf 16443547813) (lf 13154607172) (lf 16443547813) (lf 16443547813))) (node (node (lf 30238650327059) (lf 116561319460880) (lf 129755660517446) (lf 30238650327059)) (node (lf 93091568025198314593222676) (lf 8264898033328603856920) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 7896026217641687826484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 131407344877742) (lf 1130522266879852612) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1269899) (lf 810742501865848876) (lf 9076689898154307928120) (lf 1269899)) (node (lf 106115288719513) (lf 6420241642551826022428) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691792317210438565912) (lf 9298122900026426048596) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 141304157438144) (lf 7305577260705321746440) (lf 141304157438144) (lf 141304157438144))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 8707601867903835865096) (lf 1335431)) (node (lf 855771350710796430) (lf 954858784151855150) (lf 9003056050843736145988) (lf 855771350710796430)) (node (lf 2056381) (lf 98966515908636) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 882790748243132424) (lf 761931) (lf 761931))) (node (node (lf 79791760605869320014209028) (lf 3408193) (lf 118756785979406) (lf 79791760605869320014209028)) (node (lf 3825541157) (lf 702645106632753168) (lf 3825541157) (lf 3825541157)) (node (lf 1630403) (lf 1134993975838097438) (lf 1630403) (lf 1630403)) (node (lf 15101305049) (lf 10403086356) (lf 15101305049) (lf 15101305049))) (node (node (lf 1543675923) (lf 3342709) (lf 8560181045397803286550) (lf 1543675923)) (node (lf 855780147877691534) (lf 98961281417232) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1925323) (lf 9297978762848117375020) (lf 1925323) (lf 1925323)) (node (lf 16577781959) (lf 2097403) (lf 16577781959) (lf 16577781959))) (node (node (lf 118208171532423) (lf 13087473688) (lf 135256305746036) (lf 118208171532423)) (node (lf 1499191) (lf 9297969744653746339864) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 864791189248278582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576181) (lf 1107994370387132486) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2483200005) (lf 3522833) (lf 8707754990291166740488) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 954863182198366262) (lf 1153049061244076102) (lf 88253503491431971867082756)) (node (lf 8389140541) (lf 1134992876326469660) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 140754333794312) (lf 1728715) (lf 1728715))) (node (node (lf 5033287691) (lf 3457353) (lf 7969885230639977381902) (lf 5033287691)) (node (lf 101716168319113) (lf 783712100156669968) (lf 101716168319113) (lf 101716168319113)) (node (lf 56630151012359) (lf 7084333443002902364200) (lf 56630151012359) (lf 56630151012359)) (node (lf 1892547) (lf 10403102742) (lf 1892547) (lf 1892547))) (node (node (lf 86321931657363) (lf 3408255) (lf 17181212708) (lf 86321931657363)) (node (lf 4362444841) (lf 138546787237904) (lf 4362444841) (lf 4362444841)) (node (lf 1062970471896088716) (lf 117659287601196) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7449976939) (lf 1130512369261789222) (lf 7449976939) (lf 7449976939))) (node (node (lf 48929945329673) (lf 1135014318951071772) (lf 1153030367264423972) (lf 48929945329673)) (node (lf 101717107859607) (lf 954846689524039704) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 109964048269376) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805995245751) (lf 1108013062084804712) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1543577607) (lf 3473695) (lf 1153051256106614792) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 1135012667535679552) (lf 1153055659521900632) (lf 8412526040113556504708)) (node (lf 16980091037) (lf 6641602572536254922782) (lf 16980091037) (lf 16980091037)) (node (lf 15101304989) (lf 1130531059214909452) (lf 15101304989) (lf 15101304989))) (node (node (lf 10537246859) (lf 3178841) (lf 108861583835156) (lf 10537246859)) (node (lf 15772016811) (lf 1134993975837704208) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964745) (lf 8264961092519480180776) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 1130534358420930582) (lf 7315693605) (lf 7315693605))) (node (node (lf 6641530511650192507012) (lf 107214061027344) (lf 135252279214136) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 6198817661073102192664) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 954858784151945262) (lf 16309199059) (lf 16309199059)) (node (lf 1135037413930598572) (lf 1130522266074546232) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 119309428007049) (lf 774711505823563816) (lf 8707908129171172032550) (lf 119309428007049)) (node (lf 35737953558569) (lf 6715326497336932417564) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777753) (lf 116561655005256) (lf 1777753) (lf 1777753)) (node (lf 141304224719037) (lf 8707493781512778776584) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11208417415) (lf 3375413) (lf 7969732107153134878732) (lf 11208417415)) (node (lf 6715398561535624495238) (lf 1008922877850550356) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1581121) (lf 7084360459103108497438) (lf 1581121) (lf 1581121)) (node (lf 6375989279) (lf 1130494775464869902) (lf 6375989279) (lf 6375989279))) (node (node (lf 43433863667727) (lf 3514795) (lf 8707836061681529323540) (lf 43433863667727)) (node (lf 1062952877763674276) (lf 900814488306286608) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119310502125705) (lf 6641611587432091074604) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986815079) (lf 16845946950) (lf 7986815079) (lf 7986815079))) (node (node (lf 47832447049751) (lf 1597456) (lf 17181491270) (lf 47832447049751)) (node (lf 134702322573461) (lf 6715389545532692463640) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771155) (lf 864790089736650804) (lf 134704738771155) (lf 134704738771155)) (node (lf 893033) (lf 1071964473856475204) (lf 893033) (lf 893033))) (node (node (lf 10478164998020038606868) (lf 864785697394393132) (lf 9076770962947600744504) (lf 10478164998020038606868)) (node (lf 101716973658265) (lf 774704903049543708) (lf 101716973658265) (lf 101716973658265)) (node (lf 119311441764505) (lf 138552827412566) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162371) (lf 8707538817509052563464) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597579) (lf 3293449) (lf 7969741112153366380552) (lf 1597579)) (node (lf 8191210140077751713934) (lf 1135002771931029550) (lf 9003074065242245660740) (lf 8191210140077751713934)) (node (lf 2056383) (lf 7896026204447548293148) (lf 2056383) (lf 2056383)) (node (lf 680011) (lf 972862740790706184) (lf 680011) (lf 680011))) (node (node (lf 92919001325701) (lf 3178821) (lf 134149948997646) (lf 92919001325701)) (node (lf 57728185999397) (lf 783709901133381648) (lf 57728185999397) (lf 57728185999397)) (node (lf 11953940565910847266882) (lf 138549069316126) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 843877) (lf 1130504671472320532) (lf 843877) (lf 843877))) (node (node (lf 12013723795) (lf 3342711) (lf 1153040261929697302) (lf 12013723795)) (node (lf 1071961176664227982) (lf 864791188308672528) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1663117) (lf 105564659515436) (lf 1663117) (lf 1663117)) (node (lf 1908841) (lf 891802896575283236) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551489900690) (lf 878294296783290396) (lf 7969741127546529169444) (lf 7896026205551489900690)) (node (lf 30239992635415) (lf 100065759117336) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 9298023804341949300790) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664330421) (lf 1130531064315183192) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 10000343173) (lf 3211543) (lf 8560262102494514708488) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 12214362166) (lf 9076870049835984470086) (lf 88255274414894044026257412)) (node (lf 4094009373) (lf 117658213859356) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 698140415009931276) (lf 1663131) (lf 1663131))) (node (node (lf 13624254603) (lf 3457359) (lf 8707836058382994440206) (lf 13624254603)) (node (lf 828755251310133384) (lf 85767141687312) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 118210990497927) (lf 7895990182247599030312) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 1130494776001740822) (lf 1925283) (lf 1925283))) (node (node (lf 117108525670547) (lf 3539327) (lf 118758396592166) (lf 117108525670547)) (node (lf 532525) (lf 15033171984) (lf 532525) (lf 532525)) (node (lf 61028197523471) (lf 810743595673223214) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943787) (lf 1130531060959739942) (lf 16040943787) (lf 16040943787))) (node (node (lf 10330573028832560988180) (lf 819744752982736926) (lf 1153040262869221412) (lf 10330573028832560988180)) (node (lf 135802505322663) (lf 7896161310237346398232) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 1135012667535769664) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805928128694) (lf 1130534364192292972) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 2617368583) (lf 3195173) (lf 1153055654153191432) (lf 2617368583)) (node (lf 88859811120685952419553314) (lf 13423108168) (lf 1153051262549065832) (lf 88859811120685952419553314)) (node (lf 532543) (lf 7822194193255813709854) (lf 532543) (lf 532543)) (node (lf 2072797) (lf 1098963530625744908) (lf 2072797) (lf 2072797))) (node (node (lf 11610988677) (lf 3359067) (lf 134150351650836) (lf 11610988677)) (node (lf 3020251149) (lf 819747494782369808) (lf 3020251149) (lf 3020251149)) (node (lf 57729259970569) (lf 105564391079976) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 1130538756467507222) (lf 15906709733) (lf 15906709733))) (node (node (lf 7822230220957683957892) (lf 100066497314832) (lf 127556503011396) (lf 7822230220957683957892)) (node (lf 1482805) (lf 711652309242986520) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 7896161322331974303790) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 909359) (lf 1071957876786708536) (lf 909359) (lf 909359))) (node (node (lf 7969822186296669536392) (lf 878307491728326696) (lf 1153052357631524902) (lf 7969822186296669536392)) (node (lf 31339638497305) (lf 86871887822876) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287348809) (lf 963886874261880910) (lf 53332287348809) (lf 53332287348809)) (node (lf 9335178535360133824700) (lf 6124958618387998687240) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1122313) (lf 3359031) (lf 1153030365653811212) (lf 1122313)) (node (lf 8486322024707295297670) (lf 1135023662652096579) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115624304824) (lf 7084369466302363254814) (lf 106115624304824) (lf 106115624304824)) (node (lf 14967038111) (lf 891797947900542990) (lf 14967038111) (lf 14967038111))) (node (node (lf 96217938911367) (lf 3260771) (lf 9003056024455457079316) (lf 96217938911367)) (node (lf 1062952877763625100) (lf 11543085072) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13490495625) (lf 95669054717996) (lf 13490495625) (lf 13490495625)) (node (lf 7449927751) (lf 15570526312) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615582834835) (lf 734172511369134104) (lf 134154915053656) (lf 100615582834835)) (node (lf 101716973625493) (lf 8264916047727113371672) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007239381) (lf 9298023803242437673012) (lf 134705007239381) (lf 134705007239381)) (node (lf 16443662515) (lf 1107993270875504708) (lf 16443662515) (lf 16443662515))) (node (node (lf 990878240020267148) (lf 954857684640227372) (lf 1153056756886061112) (lf 990878240020267148)) (node (lf 833265998702641304) (lf 9297933718055750565916) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709622493385) (lf 1130481580922486792) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227907) (lf 107761266884616) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 1106053) (lf 3326211) (lf 130851011411976) (lf 1106053)) (node (lf 10551816850382935736334) (lf 13087637548) (lf 1153030369411907652) (lf 10551816850382935736334)) (node (lf 516147) (lf 7895990175650529263644) (lf 516147) (lf 516147)) (node (lf 8265118743802991411352) (lf 16845438984) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 40134926016521) (lf 3359035) (lf 1153056753933271052) (lf 40134926016521)) (node (lf 57727112241189) (lf 1135024762163740739) (lf 57727112241189) (lf 57727112241189)) (node (lf 140750441906360) (lf 8265006123018195828766) (lf 140750441906360) (lf 140750441906360)) (node (lf 1585320401457348696) (lf 1071941932995690510) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 95668115988614) (lf 3309929) (lf 118757322850326) (lf 95668115988614)) (node (lf 61026049777679) (lf 95662746484752) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564270217) (lf 7896017206044386557996) (lf 14564270217) (lf 14564270217)) (node (lf 16040927463) (lf 16375513115) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615582834823) (lf 864774695835664408) (lf 135255500439656) (lf 100615582834823)) (node (lf 134702322458773) (lf 783709903281045528) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 8265096207105371308084) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 1130522267014070342) (lf 2007157) (lf 2007157)))) (node (node (node (lf 872488965) (lf 3244301) (lf 7305793433487435923464) (lf 872488965)) (node (lf 417827) (lf 1008913530995081268) (lf 8707836089169320017990) (lf 417827)) (node (lf 2056363) (lf 8265006121918684200988) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 1071941932593037320) (lf 1810635) (lf 1810635))) (node (node (lf 900803497552822404) (lf 3342661) (lf 8560036925811680657422) (lf 900803497552822404)) (node (lf 57728185999369) (lf 83568118398992) (lf 57728185999369) (lf 57728185999369)) (node (lf 14295834821) (lf 774711500119310376) (lf 14295834821) (lf 14295834821)) (node (lf 1892581) (lf 1130522263658627092) (lf 1892581) (lf 1892581))) (node (node (lf 29139004465171) (lf 3391869) (lf 107763145932836) (lf 29139004465171)) (node (lf 385069) (lf 105558351282192) (lf 385069) (lf 385069)) (node (lf 1613965) (lf 954857684640317484) (lf 1613965) (lf 1613965)) (node (lf 128108474212521) (lf 1071946881670430756) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13745439023113) (lf 954870333855924252) (lf 1153022670682914852) (lf 13745439023113)) (node (lf 93696104703966975552176150) (lf 7896071238244798824472) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103366625961301253300994070) (lf 12214452278) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9298262528114529304756) (lf 1130538760896692312) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 13221601413) (lf 3391773) (lf 8707908112678497615880) (lf 13221601413)) (node (lf 125906229469349) (lf 954868679756505152) (lf 9003056061838852423768) (lf 125906229469349)) (node (lf 12953559197) (lf 6420223629252828135454) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 747682759690207244) (lf 6510321693) (lf 6510321693))) (node (node (lf 15944059559947) (lf 3473749) (lf 9076870019049658892302) (lf 15944059559947)) (node (lf 1044936279962452104) (lf 774706000279355408) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8486466154191170060422) (lf 7822230227550390878248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 1130512368188047382) (lf 1876069) (lf 1876069))) (node (node (lf 99516071190661) (lf 86865915133968) (lf 135251071254566) (lf 99516071190661)) (node (lf 532497) (lf 6715317487938654404632) (lf 532497) (lf 532497)) (node (lf 12322920488879339913230) (lf 7896026214343152943150) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8389500973) (lf 1130537658029604902) (lf 8389500973) (lf 8389500973))) (node (node (lf 119307280507029) (lf 107212987547678) (lf 9076897052742051069988) (lf 119307280507029)) (node (lf 9076626847213796245654) (lf 123155503644696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 8265105220901695832128) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 1130538762373087342) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 118756651761676) (lf 9597689991)) (node (lf 96218610196615) (lf 116561319460942) (lf 1153055660864077932) (lf 96218610196615)) (node (lf 516127) (lf 6715398556030482104350) (lf 516127) (lf 516127)) (node (lf 6510338127) (lf 698139315632504846) (lf 6510338127) (lf 6510338127))) (node (node (lf 43431850270727) (lf 3539291) (lf 8560027921910960783380) (lf 43431850270727)) (node (lf 59926403915789) (lf 963862685005709328) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 954855485617061928) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676933) (lf 12349300792) (lf 15906676933) (lf 15906676933))) (node (node (lf 30238650343447) (lf 109964249595920) (lf 17181474884) (lf 30238650343447)) (node (lf 64324987297813) (lf 7084306412609045069848) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 138550143057966) (lf 64327135043605) (lf 64327135043605)) (node (lf 131407344877742) (lf 891820488761327684) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1286299) (lf 1135014319756378152) (lf 7969885253729721565240) (lf 1286299)) (node (lf 101717107974313) (lf 7379454319987958022172) (lf 101717107974313) (lf 101717107974313)) (node (lf 48933972287513) (lf 15033172046) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304224555201) (lf 81372987424776) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 6125057697579801018376) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 1135014320024813612) (lf 1153040265016705092) (lf 86441664369572064459407374)) (node (lf 1548467) (lf 7084360458003596869660) (lf 1548467) (lf 1548467)) (node (lf 1008925627771322520) (lf 1130494775062216712) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 79791760605864921497911300) (lf 3522875) (lf 101164599672846) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 16912769148) (lf 31338833174537) (lf 31338833174537)) (node (lf 614467) (lf 9298059819944828796958) (lf 614467) (lf 614467)) (node (lf 15101321433) (lf 698140415546802196) (lf 15101321433) (lf 15101321433))) (node (node (lf 1140973577) (lf 3195253) (lf 7305739397988488773654) (lf 1140973577)) (node (lf 105015105872015) (lf 11677319184) (lf 105015105872015) (lf 105015105872015)) (node (lf 1663051) (lf 819749695416352812) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 16846340214) (lf 16577847527) (lf 16577847527))) (node (node (lf 118208171532435) (lf 1008913529116033048) (lf 17181802604) (lf 118208171532435)) (node (lf 9002839869819446395028) (lf 810731501045317656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 123157382692916) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329169461) (lf 1071965573368102982) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1409392645) (lf 3244303) (lf 1153029265873731592) (lf 1409392645)) (node (lf 1466531) (lf 864791188308672547) (lf 8707908146763358076998) (lf 1466531)) (node (lf 4362575925) (lf 954848888547295260) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 1107970729612066824) (lf 1827019) (lf 1827019))) (node (node (lf 900812294652502148) (lf 3260743) (lf 8560172033800502018062) (lf 900812294652502148)) (node (lf 101716168335497) (lf 1134990677302771728) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670170696942895236) (lf 9297933724652820332584) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 1130534358286712852) (lf 1876131) (lf 1876131))) (node (node (lf 29139004465157) (lf 3539325) (lf 129753378816036) (lf 29139004465157)) (node (lf 4362461201) (lf 13422362640) (lf 4362461201) (lf 4362461201)) (node (lf 15906611397) (lf 7896161321232462676012) (lf 15906611397) (lf 15906611397)) (node (lf 1049465172316979368) (lf 882796796832153638) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 48929945346057) (lf 10469531676) (lf 8560181053094384680996) (lf 48929945346057)) (node (lf 101717107957911) (lf 7822320290746845429784) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415315) (lf 9298122883533751631926) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986798679) (lf 1071984265065775208) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 7231862348606289805445) (lf 3359007) (lf 1153049057083326472) (lf 7231862348606289805445)) (node (lf 8412526040113757855906) (lf 12886237248) (lf 9003074076237361938520) (lf 8412526040113757855906)) (node (lf 16980091061) (lf 7822176178857304195102) (lf 16980091061) (lf 16980091061)) (node (lf 15101305045) (lf 1130512367516958732) (lf 15101305045) (lf 15101305045))) (node (node (lf 9887580933094851559428) (lf 3473751) (lf 8707538824106122330132) (lf 9887580933094851559428)) (node (lf 11611234443) (lf 900806791724777488) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 819747496393097256) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 1130531059885998102) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108525670533) (lf 94568939094032) (lf 118759604551736) (lf 117108525670533)) (node (lf 12282405043) (lf 8264843990133075312664) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 9298023799943902789678) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590573) (lf 140754334040102) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 101715094446217) (lf 10603749406) (lf 7969885243834116915238) (lf 101715094446217)) (node (lf 35737953558581) (lf 6346391615862070296604) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 138551351017536) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436585126035516) (lf 76974940848136) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 10134610055) (lf 3309863) (lf 135249326424076) (lf 10134610055)) (node (lf 127004935774343) (lf 1597518) (lf 127004935774343) (lf 127004935774343)) (node (lf 12819292335) (lf 8264925058224903012382) (lf 12819292335) (lf 12819292335)) (node (lf 778327) (lf 16845488142) (lf 778327) (lf 778327))) (node (node (lf 25840603750411) (lf 3440993) (lf 7969822183543728963604) (lf 25840603750411)) (node (lf 130304812884133) (lf 810742494416699408) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012103) (lf 117659019165736) (lf 15638012103) (lf 15638012103)) (node (lf 15369543845) (lf 16845930564) (lf 15369543845) (lf 15369543845))) (node (node (lf 47830836371475) (lf 123158389325840) (lf 130855172161606) (lf 47830836371475)) (node (lf 101716973740197) (lf 92369177608216) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974708232082422267924) (lf 100067638165556) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7449976937) (lf 1044942876092203076) (lf 7449976937) (lf 7449976937))) (node (node (lf 1286173) (lf 810742495423397932) (lf 8560262128882793775160) (lf 1286173)) (node (lf 101717107875993) (lf 6641602571436743295004) (lf 101717107875993) (lf 101717107875993)) (node (lf 12691760790363645214744) (lf 123159530176596) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304157438144) (lf 8707529810309797806088) (lf 141304157438144) (lf 141304157438144))))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 8781388844198808289288) (lf 1597575)) (node (lf 999886538786652302) (lf 11678277678) (lf 9076843027138708570180) (lf 999886538786652302)) (node (lf 1564851) (lf 9297969746852769595420) (lf 1564851) (lf 1564851)) (node (lf 761883) (lf 1130511267736879112) (lf 761883) (lf 761883))) (node (node (lf 92919001325703) (lf 3506497) (lf 127552879132686) (lf 92919001325703)) (node (lf 2751766537) (lf 711652306021711888) (lf 2751766537) (lf 2751766537)) (node (lf 1663171) (lf 116558836432926) (lf 1663171) (lf 1663171)) (node (lf 17248821469) (lf 16845537300) (lf 17248821469) (lf 17248821469))) (node (node (lf 10134659219) (lf 3162487) (lf 1153030366324899862) (lf 10134659219)) (node (lf 1071961176664260774) (lf 954862082686615568) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1663115) (lf 864785691690139692) (lf 1663115) (lf 1663115)) (node (lf 16577781927) (lf 747687708499165220) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782210711) (lf 1134990677303123992) (lf 17181868148) (lf 118209782210711)) (node (lf 31339772698647) (lf 7084369463003828371480) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834291348) (lf 7822284278442500816950) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 134706483601589) (lf 1130538759688732742) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630683653) (lf 3178773) (lf 9002902895471056437256) (lf 4630683653)) (node (lf 88255274414894044227608610) (lf 963877534855512118) (lf 8781713137456840015942) (lf 88255274414894044227608610)) (node (lf 4094074925) (lf 8265096193911231774748) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 698136016963354636) (lf 2056403) (lf 2056403))) (node (node (lf 80396297311661228071944203) (lf 3244363) (lf 8560181040999756775438) (lf 80396297311661228071944203)) (node (lf 128105521160357) (lf 810733698323546128) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217785703672605851654) (lf 7379481348182792060968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 16845553686) (lf 1892515) (lf 1892515))) (node (node (lf 99516071190675) (lf 3441023) (lf 101166210285606) (lf 99516071190675)) (node (lf 3020234769) (lf 14227767312) (lf 3020234769) (lf 3020234769)) (node (lf 61028197556295) (lf 9298122878036193493036) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040960235) (lf 972868789379727398) (lf 16040960235) (lf 16040960235))) (node (node (lf 48932092846101) (lf 756691603313459230) (lf 8560262117887677497380) (lf 48932092846101)) (node (lf 135802102669479) (lf 1008889885857792024) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 954868679756595264) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805189939383) (lf 1130538761970434152) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 9003083039456151584776) (lf 2617319431)) (node (lf 1368103) (lf 109956397858883) (lf 1153056759033544792) (lf 1368103)) (node (lf 1564735) (lf 7084324430306089467934) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 1062934733606715404) (lf 1810645) (lf 1810645))) (node (node (lf 11610988683) (lf 3211609) (lf 118757188632596) (lf 11610988683)) (node (lf 8633859947400709554314) (lf 774711497837576208) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 100066832859176) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 1098963531296833558) (lf 7852564549) (lf 7852564549))) (node (node (lf 7822122132367603810436) (lf 98960543219728) (lf 17181376568) (lf 7822122132367603810436)) (node (lf 16308953267) (lf 6346391613663047041048) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 963865983540903982) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 1044936279022436408) (lf 1957999) (lf 1957999))) (node (node (lf 828746454143238280) (lf 878296496611885096) (lf 1153049059096592422) (lf 828746454143238280)) (node (lf 35737953558553) (lf 7084261378811794538524) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348821) (lf 117661166649416) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445872513900345131228) (lf 5460875831733246869512) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355901063) (lf 3391797) (lf 9002749775282748817420) (lf 13355901063)) (node (lf 8486322024707362447522) (lf 14228414548) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1441187619047702584) (lf 810734799580200990) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778271) (lf 828747553117241358) (lf 778271) (lf 778271))) (node (node (lf 81604190059559036492267526) (lf 3539297) (lf 8781623037976501747732) (lf 81604190059559036492267526)) (node (lf 1062944631225090188) (lf 94563234840592) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595147913) (lf 7084333445201925619756) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274567) (lf 14496235547) (lf 7047274567) (lf 7047274567))) (node (node (lf 84023517546404981246148614) (lf 138549404860432) (lf 127557845188696) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 7084324427007554584600) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530389) (lf 7822284277342989189172) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986913395) (lf 1130534361507938372) (lf 7986913395) (lf 7986913395))) (node (node (lf 10478164998020038606860) (lf 900814488306475052) (lf 1153049060304551992) (lf 10478164998020038606860)) (node (lf 106115288604825) (lf 7822194192156302082076) (lf 106115288604825) (lf 106115288604825)) (node (lf 123709622509769) (lf 138553498501216) (lf 123709622509769) (lf 123709622509769)) (node (lf 3187075) (lf 90169080578056) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335443) (lf 3326217) (lf 8707610875103090622472) (lf 1335443)) (node (lf 1335331) (lf 864790088998453300) (lf 1153051260133146692) (lf 1335331)) (node (lf 1466539) (lf 100066027552796) (lf 1466539) (lf 1466539)) (node (lf 614427) (lf 1130522262853320712) (lf 614427) (lf 614427))) (node (node (lf 110511187370117) (lf 3195205) (lf 135249460641806) (lf 110511187370117)) (node (lf 57727112224777) (lf 810731499300257808) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953868501719538221060) (lf 6420241649148895789096) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 827427) (lf 882790749048438804) (lf 827427) (lf 827427))) (node (node (lf 14161207443) (lf 3449251) (lf 8707908120375079010326) (lf 14161207443)) (node (lf 8781505959233624260750) (lf 100060793061392) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906463941) (lf 9298023798844391161900) (lf 15906463941) (lf 15906463941)) (node (lf 57731139051561) (lf 1130512369127571492) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7896026202252887867526) (lf 878296495806578716) (lf 8560036937906308562980) (lf 7896026202252887867526)) (node (lf 65424633258007) (lf 9297978751853001097240) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426915254295) (lf 109963377180726) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041812513980628) (lf 1130533263338471512) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 11074084997) (lf 3277079) (lf 8707836055084459556872) (lf 11074084997)) (node (lf 99517413531813) (lf 13087719478) (lf 1153052359779008582) (lf 99517413531813)) (node (lf 8389107757) (lf 9298122869240100470812) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 1130485979237498892) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11476787339) (lf 3277139) (lf 8781623034677966864398) (lf 11476787339)) (node (lf 1044936279962468516) (lf 954848888546885648) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127008023044231) (lf 8264925063722461151272) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990851) (lf 1130504671606538262) (lf 1990851) (lf 1990851))) (node (node (lf 117110136283283) (lf 116561319460899) (lf 127554489745446) (lf 117110136283283)) (node (lf 368657) (lf 16912449552) (lf 368657) (lf 368657)) (node (lf 12322920488879339946054) (lf 7822230230848925761582) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9224444023324234301610) (lf 1130533259983028262) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10330573028832560988168) (lf 819741998096760862) (lf 8707908128071660404772) (lf 10330573028832560988168)) (node (lf 135801968320663) (lf 8265096191712208519192) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 7896161332227578953792) (lf 118211661586583) (lf 118211661586583)) (node (lf 1112522164304265398) (lf 1130537662727225452) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764852231) (lf 3227941) (lf 1153056753664835592) (lf 4764852231)) (node (lf 88859811084653856798556166) (lf 13422362691) (lf 1153052362060709992) (lf 88859811084653856798556166)) (node (lf 4228309023) (lf 7895981169550786134046) (lf 4228309023) (lf 4228309023)) (node (lf 1810589) (lf 1130537656284774412) (lf 1810589) (lf 1810589))) (node (node (lf 11611119757) (lf 3391835) (lf 135249863294996) (lf 11611119757)) (node (lf 4094009381) (lf 864783491727163408) (lf 4094009381) (lf 4094009381)) (node (lf 57730333745161) (lf 7822320299542938452008) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 11007123492) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822230220957885309060) (lf 105564055535632) (lf 129755526299716) (lf 7822230220957885309060)) (node (lf 31339638579221) (lf 86871619387416) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 116559910174766) (lf 1744981) (lf 1744981)) (node (lf 7449731119) (lf 1130534360702631992) (lf 7449731119) (lf 7449731119))) (node (node (lf 972878684850667656) (lf 900827139132686376) (lf 7305793459875714990136) (lf 972878684850667656)) (node (lf 35737953443865) (lf 6346436651858344083484) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287348761) (lf 14227767374) (lf 53332287348761) (lf 53332287348761)) (node (lf 210014640652382) (lf 8559928836122088685576) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 40133852209159) (lf 3424567) (lf 8707836057283482812428) (lf 40133852209159)) (node (lf 1384489) (lf 1135023667417153620) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 100066161770526) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123160269340830) (lf 1130512367651176462) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 783713206178758790) (lf 3342691) (lf 1153052356423565332) (lf 783713206178758790)) (node (lf 1433647) (lf 1135001672419213328) (lf 1433647) (lf 1433647)) (node (lf 128107668906181) (lf 6715425585324827770924) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 16846225512) (lf 7449927719) (lf 7449927719))) (node (node (lf 118207768879251) (lf 878287699444989976) (lf 135254426697816) (lf 118207768879251)) (node (lf 134702591025317) (lf 94568200896536) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237781) (lf 109963242962996) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880275) (lf 1130538759554515012) (lf 16577880275) (lf 16577880275))) (node (node (lf 990895282651873428) (lf 954870334929666092) (lf 7969885260326791331908) (lf 990895282651873428)) (node (lf 864792845495894168) (lf 6715398554930970476572) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 123709622493337) (lf 698139315229851656) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260675) (lf 108860778528776) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p37137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c9d5c8a91242205a9d4c013003204029d3c2cd06294e962b4892b118b247c46245018926140402084aea7471b143e3877f0c7d4e86383872a924f088497f823c9017249c40588ed0d0d128624584a0a73f216c9cec92111514e6e9cd913f050244b29cdc299051a448a9ccc22104714e5e03480a6a72b0c543b353938e0e1ca29c6c7c727190dce1b9842aa723209c42f538f8ece0b34215538d8ef618fa9c5c3610d9e00d411d53898d9a1364391538787c2219c4908880a70b1e743ec5383822e055a9c0c1850cfa0872953c471254d4dfe0f2845f02ce082a9bec1e508c603d4106537b8f321e4c362537991e623d444b421983d208623edc1e30d0e15940fa44878cba1f6a0afc7c50fb21f6c3bc86e50d8905660ac800b02bd1216114803f0dda0dfc15a8252815f121c2068484815b02bc00380ac8ff7156c01080130b9a172c38a84c48ff300143fd87f8899301dc26453778d124dd63f19373a52e23aa9b8c8ef1087247c42144c9892a171c38a84c8a6df1b8c156872ca6db08ac1da82b104f54d1e24a9346a6d71614304536989de1cc22c3c5790b0e18fa9b3c70d04f54d9605f830901fd4d8e1ab842aa6c30d3c1e1535f8096056a9aed34d11054d6e4908900a6b3045c0cf488592122212261c49509854d5e272933ea6ab124c114804d00454d4e2a9863e922713a49a44839924620e2402c80512254d467448e870c7d4d3e47488a4a69b248c42e44c38b7213b4261534b89de4d26385933ea68f16e427684c6975f158c5d75345823210aa9a1c049070e056a432c5b70f7d20264048864818707b406148d992122362468c0c10201213e468884ea6831254261533f892a131299ec7110e320c5a999c49526654cee120802290272164344881311ed4ca6994884ea6731d5c18d53378a824a564078854917b4a5445e53358e6e1d8a999c71909894cc638b827aa65f08ac13e532d822e066293cc65524f14cae22881fe917322e4994c93311d54c9e0a7813d00454c9609c814900454c8e35c87a0a6430b3418d41ff8cb607fa98fc6570b1d4c7624a84c8a6374c143445319892a1c64264530383ce4c0a41dc22b0e3209f2400c80110754c5e45088279232209a98ac449090520ee41d8132a603079c9805313926622e2988c13311464c3e484883aa61b1f143ed530b9246227a984c71904f5232649988c8a60f211c476480f901e22f2982d27f11d923464998924919b23d4468480d901a233297bc1e725ed4c0e32f9301888e080297fc8a511d2218a97ec44525a1235e2f7889f1246235a93dc65f24f521e643c891f10914bde33092f6a5830b3496052fb913e248c48152f983d207b408052f788aa080297ac879123e24aa979c70f0ec524c6498893310e94bc61668316a5df1c2439452ed859a1d4412182f48e671a9c3dd47318e621a9c39952eb8d661ae43b152e98d4e1aa43b152e7902224b2972c0c50e824b42971c70f0f754aee21e92baa5c34a5c49252df8ce61d6c3ef52dd888a11f296dc3f708f94b661f9928aa5af0f2c20f831ea5ab036c10052d3845a08bc21552d1859a0be2967c5170c7d4b362088316a5971f1422987530fb94b2603380a900120402963d2b308ed4b1644a88479252211a961c44b059a08fc960852d05e94b0611f844b05e54afe08f821890ef24a443b4967892e126431f496392ce258c01152bd82461e1c2c852bb8c9a1d1c3e752b9869e4ade166844b08554ad60f1864d03e94ace93f8894a56311340a19272a55f08040fe844d02b54ab61f781dea55719343e652a982960782953c1e903060862952c6df0e514a8637584aea537216c3b5c92110cd1da63b486b10ed523e6075929a820f426c082c1050022041a44cc81311311fde3fb88f90d494a564858938a50f367c1e78d7ea50b045c011528183d2086a40ac549165e3744349881501c603ac64681e9254120562a48dd10ce62052418c5530b2120562a48dd1165e4a0494d8c8d250e1a4c4188815250949fe4948926902b37445979281253632340f4821b043201bc32887e71bb61d6c93f88151aa6040c23280b9017e1f8c94787410e8e349422282f8902b1d6c40a87e3252a11846718d9f0106060c5d84815926224e49478815101e1d043a38845117a34942a2927b059a111430f8c2d05f203140fb4831965e374441881e903da381464680eb1cda4a8e033810090632cbc41880e301d63234950d287043520c6418929b19194a7e449929d9266213a94dc67503ca1d6c23387e3041a4a6649d885791ea215a418cb2f250e0d1c6da87e71bb620c41998d52a52f24cc4984831965e20c41a28ce2906319cc3ad929512624a3c40a87410e8e20c46928113059a111406282f8a52b1f8c3ef84610f56367c1f58265252711f4948c40f07854a3e4988939102a203c49288bd0f9e18542a2528d87e24a2e221847ca513112c17a528788da4a163f587e725070d1c6da52818ca24a0c692927b185a11042199280a50710fc21892819bb61f9c6da527f8ca21934616927b24fb0cfc692527b83ce037c93cc4510401212e333866b19252046408884aa4ef199c34452758d721aa422a866124e607fc3ee81430f4907fe0f3814503fd49ce0f381fea4e3078c323843303e949be0f2866b08b6082a346c0a303c11a2e34686110d1549b639f84250c7d) (ReplayFast.packedGroup 6 0x1f143ec47d78f8a1f5a263c495098d0d6e117835a8abb12642ae424d8452093210bc1e9042d08760f4821c842b07a410a47dd8f8a1f72955c44125554cc603a9330a6db01d49b6483b80f220ea965c65d259552ae20f8419078550962a985c8a83305ec01142fd89b25092130c6f904464ec413042f785ee104417e541380c2088ca559413283150ce26c9432a9b71c5499f54d9806e50ca9dbc06d26b71c4499f52b989ea12542db83c890cf1bdc433935b27f50c2e23792b884f70abc035822b276e1c4c185831104f5535e1ae815aa9ab01ac157946490e322444385479852251e2454c6250b91219e111848d10ce22a413084b9072a16640cf427b84f60eb61d6842a90831ddc2d183a31081534e38787b8a9a303040815425806e4e2497d9432923b0a44a12484182ee1ecc48e8840a99f0a4404993b1a7621c8aa66c0a529970024081533184560efc99854c98d9a4feaa63c22b076e1c5c13b53fd8cbe4ff2a32c22b28c9502e38a940aa98b23b4461c9291185530e1ae8132a867122c3669432a96f1234a5b531980f24c629fbc11b0c7d16262c493f6a983088c183825e8947122c25154bf8d961c8aa5ec22304c151e611186f928f151361119495060e5132a5dc10b011d5176372945ca61308ac98454b9805206d404854b78b3a12e2a1ec22328794c261da9308a96b1be4a2840bd817a18faa59c073263952c6088808ea95f1b2c9fd54658e2e5192a56c89f012152ae08a81ab02ed52760e7949ca9534ee4045546d8b8651b2a0fc077283d15de2bb863ea82f0184a0b54a78cae1642a52c70b098b125403684c4a6ef19a49bb54a38dae159c3c8482b924220aaa0ac059034e0454a0a54a180320422a0ac3a30b465054a2a549f83a2527601e80aaa8a71b84a29491590e21e444488914a8a7160ca2948879266221c205549b836a15942f7549988960e42a28c22305165142a4bc7790f71521e2ce9486a92b1bf429e84b6a90f12341478705290e524e1cb9454a9230744a47c03d014d2356454892111aa17baa46c4950e1613dc262548b84564c22a44c7b3123a21c29b3c1c30155165e11593668b27164c3128596a8ef0194a3b48db822a158c0bb85ef1082224446d44af892612baa43c531097122b607c882f1159521632d81fca9071b7ca40c7090e5551fe2088314a8fb11a41e0840f08f951ee38682b3279f140c9e7469f8d3e1a74a3cc39704c10dc61bc8371085551dea2585310127088c049547587020562a39c11502ed507e385849509e6507aa38c6b50d6e008a1d7c3af085551be17f8102a88712341d1942d28aa14c6a2188b08a4314c4290863ea8db16f431f546b8316077aa34c05928950eee1dd83bd08552476448891c914b08ac13d4805900a229248bc921122d519e38584e9279f1b8439740958446015c049c703279d00060498001012951961db827aa8c7122c01684a2a8c307149ac545f8e0e1d9aa29c49328a551763bc87d30f3d516e4238850a7670b54215489fa766227aa2cc02d2875515e111870307460982a29c04b28a55156111870504c14db6386936ca8a713fc25754518602097aa27c2ff02115136458944304bd512e24687010b3612e2a24c9070e4550961cb8365270e5092a23c58302ad511698588aaa88723a443754418d921c8a2dac70f0f861ae43b645b18b6a16c431f543fa73a2402a1ec30304bd50ee24586d70ac2128a2e8c75b1665173e2e7862d0ba14cce03c9332a87317d4a1bc5530b9950d63bc86eb0d8950ce2b184a2a8631bac2c08500a543124c950542f87465092a16c7010b4612e2a15d3fb00b2241ca14c091103b23a440e43c98e2a01b426343c7878e105c1e454278dbe1cba9c5c221271550961119418a84703dca10c86b105f2464417541f8b72131aa0ec0070335506e111828f04be4ee404854198df2018413044c1892a1302a0bc223022a06a41cb8261282b05dca09c86d107f242441f54118576142c056439380e613121c7c393081e0e3a984c0792611503e0c2867d0b9950360a2865b0b21502e2db84c0834313ec3708728833b0684009819ca8130f64a005407a80e5024896829b22a1502614f82a72249501e8018ffb053a3fdaa02d197226a0d9c870540384520114126540197260f7c6bd53ff822e05523d4c78f18711e8e3d486ab0f454ff600c80d5255d4fee37b8722a7f31bbc12a53f78af618fa9fac0b901c14fce3bc87a0a7e31de437587a08437104c206867b04354fbe23783c0a7db1b0401153eb822e066a9f4c6a70d521d9211cc22100620b9c11c53e7822e056a9f2c0b902054f8e3e287ec8f834b4c215878106b51ef63de86b30f814f8619f8d38a57f07a495f863ea7bb04f49ee427d84561c5c13e53df88d64c82447c40b1136223a48fc3a510ff24dc48f887ea7bb196c93953db8f761ee41df85caa7b30ee42e5420183ce08029ebc5550f09243e491890ea7ab02e408053d3845a0b3c01153af80b24eba9e8d28d07ee05529e7c39904c14f36235847ca7970bfc3b353c9802a1b129e3c705096f123425b53c5891a019425c53c380ae019481b4911921224429e0c34f08554efe209842505e54ef60258156a77708ac38986c4a7731dac40b53b7855e1c4c0358278a76b023c42ec85d2767248c40c4873923221ca9d8c76b12014ebe24684b7275b)) (q (ReplayFast.packedGroup 6 0x4ed4acb55c1a70a0c4c0cb8108ab7f06e4adec111000156ee039935aaad31c1cab454ad805a06e4a56943aa9e3159ca7854ef8b320e54a7755b9a61656de0169584ab6b203c45b457f80e215faad9c6f90e4556c637c9388ab5f111c23e55ad8052136ca9855ab89ce12ba11ac3610469562e377958aab530a5c36c83670116569e42e823aab030124ac054d78db6535aad2c67d2501568e2658728ab431df41ad559f80ea0ed4452559d80921bb41c38252ab37232c2d255998b8a4c72acbc6cf2aad565623492d8ab27225423b5591805a0242ac7c6b90d521e92a5dc02700a652eaac6c11706fa056aac5c04d095d16ce2d985ad0c7d562628c863ea8932074a24558783720002ac2c6cd0941560e026952c8b17012c2c5552d855a54b2a1ec6ff2879560615b86e32aff0df4129557d80f2244aabdc6ff11f955de1b19576aaf301dc9a455658e165592abbc6d9047555d636d84a0aae7145439f5571869e0f129aed35d07c155be987886c8e5f1b8427f872eaadb023c9dc825eaad709fc39855698dc61cbaab3c5050e615596277839289e71c2c279872eaac71c34397556180ea54b2aafc71904f154be1bb952eaabb01ac055555b8fea208c068539783964e5aaacc067017251baaabc03105c24e62aaac39719ad554e01b83610475554603083972979553e46288beaa9b1bb41295521aa42240aaa5c34f08de0f12aa4c6230b99551e353933eaa8b1a9c128554388964b42aa0c14b106154fe0bf8120aa7b01a40e480aaaa770ae401f806b2a5954e63718250aa6f11ac946553580721b6ca9883612a67229c404823aaa63158c25143e386c24e2c9ae83e2aa5f0bb4126552d8e1a1b8c596c8a504f2094c1858250959f1bbc1294aa5965a2a940b48aceaa57106417c5529808213f405455278dde0942a92d4b70b3a2352a91c06903920292a90d34d04755236036948c99a70f341e3839719a5547e0a1951d889a197c939551b92064c2c25054d78072128c11d855f29ad546637c829304bd52e602b8293297153d63b5946f28aa0064a7a546f8e0a01943b5946f04bd545e59d8b3d0bae2cda9c2c3130e264cba2bfc313270915de2bf8576a96f018ca5b551587da11f2456c687111223b202fc05f292a0c144565513869e0e22a88c5df1675543e49a87e28e7b0b5436242d78b3e1eca05dc73d01760b5aa86c46d09054c5e36980b300660b9406893170941542e2c6815aaa134ba49d055078e0e541636e872aaa07197ca7255018ca61f5aa3cc06128f153fe1c0858ca9fb1c4498e54fb8c9e163aa7cc6cd0e4553de48093faa9eb0e540cf54f3827e0482a78c6d7094553bea5e8531097153b60b584b8a9d70c0412f54e9856602aa3fec7fd01f14f6e18093daa9cf1c2439754e5888e49caa71c46d042953862388214a203440489454d986a20482a67cd5702ea35128d2c2b300d602a28cfc709292d466e8cf91a5051a466aa5ac65f03f91ff641787fca95f19ec10b5101a2561674880458b8b164a82a49c06d26814abe03692ae9e3f145c0614f1d9e3a3c7c31f52d788de4b5aa43cc7f07a231e2a28c05d06021be412f544d8a625152a21c6dd0e5122ce45993c6a86b4ba49c9542da5d6534aa15c67b250150863839334a8370e543e154098caa07f29edc0f92842097a459c8b310e2097a8cfc2a30512467a9c2c71304f14b569878004898f1c6426352af8e16131a3edc6470fb5236e0d588daa4eb1c5c9ed526d80ae506a499c4d7285524a60f392ae92471be4a6749218dfa513248dc065290d24663e4926c92171f2493a490989a652ba47fc053296923f602b94508d3f018434f48fb892650d247ac065288523ce246942c91d30194a4948e788ea5022472c7c5270907d60f181f4840f0794103420d83ca0832471c65f25a908de1108236847b088411e4235844208d211dc221047507de0f181f683e3078c0f841f383c607ca24ec48b0939127e245849e894b122c252420f83ca083a105c1e5041508260f2820884c7088c131425b8446096a25cc48d0971097e111825e84bb088c12e489b89b2536242cc89b10b1213644d884c906b226c41a488b91ea222a448c8f511e5201e4488806903f224440f480391d2200a458c8e9116120a64748828816f242c05b48b5921622d2419c90b1065222649488888fff24a43ff488d9266223243ec93310f91546484855091c3242448d45139232144a412c92310491fd649087f48d4b23fc35248df91fa1a9246ec8fb0d4918864738620917f238431048b791c61882446c8dd0c41222e47286209113237c3104551917e1542289c8b70a25102e446840a9043222c20547ff9112102a05bc821016d00163ff80048ffb1ff400247f58fea0012401c8030009201e4038004a90b079ca4254df8e221302a4ac05f292950460ea9410a8ab0194a2a43c9892a0f22a34c4d528d10e4e24a8392a7f308a49fc53d78f8e4f5a11cc6d504714f1e03293c6a70307a49c044878f8a121a9bec67526f94e2e14e938aa9bb11ac96e44c380ee130a9a3c077268d4dbe386936ea6cb01c49b2527983ce49e2090c1eb02411e163e3878485af08b416b4279845609e213bc22b04ed07ee0f381fa83fb079c0fe420383ce080a12ac22904a9094e1148252849f08a412742518452094213ac22b04e91cfe3e4873e8fb3) (q (ReplayFast.packedGroup 6 0x1734a5b931d1c315b9eb7386f50df238bc706946505523824acb8863269e5b8ab73c0330d9a07ac0f3872305fa240c6ff930b269a128ca1d921d0abe38ac70483812d6701240ae55bf8d9a07ac0f382a32b7e1c8c17e8903120e4c2c9a6881d2d6637e46ff8033243a128ca1d8e090abe38ac024838702b956fe15186f10de65b9c40c93352b7d5b9e98596e2adcb125401156b3805a06e4ade96b2ab7f389cadf8e58adc71bcc37886cd2dc64cd471356e3805a1282b70c73727755b7e24984950a1953fe0f581e70c5618e40ab94ff02a95b760d795bcadb71bd439153ed83d607b435f93ecadaf016414d96d6adb30a3cb6bc1b9012151c60f581ed28e15b560f5841b084207a40cd81a3039a0f0aab1c6e109fe558ab68c85d01155b36b688238819b033478056bb89da4d6ab5ac055034e022a792c0b3021a0342066cf25019a5ad470241259de6133c77e40cd9c825aec79296cd2daa03343ba92f91d05033602c848d02220b9401280b30eea5b5c7b7804d00963c8c7548221052e08e442d885f10c61fd4413881d019a049404556d78222134498b56d5adaa1dd47c456d58c7a18ac388933f09ca14d2b69c7751df95b46431881d2b795b3e38381a0ad9b5aec383863d0c56068429a56c783da07a41898108ad6b18f431596b4ad8b19acb3f56bb8ee23c0aa39c055034e51cab5ac0410a693c96b6296ba9caf3c94b5a8e56ad775aec209842505f218f40f5841b0c5607b429a8493004608ac18b96c92d965adc79296c71cad3c9617082e51e495b2eb65830506023d02b65c63d0c6618ac31c8e7306064d42b64c1ed03d20422b62c63d03d618ac0f696c4ad8f391c71b8e4506020b8cb5b56c383d607b4b6156c5a6aa14d2b5dc63d0c565aec29a56c384a208a43568022ad83116c23b56bfad7e0a0414b8e0cad7f3c5c1458e08ad7b5af414c828d1e2d5af679182811e755aee0f681eb0926008c35e86b708364be4b568766ad73016437b86cd2892023ab5bc1eb03da27ac4f48022ad6b0b8c72256b383da07a40fc81011c6d512e0b4820891cb196422788e491ab166c46a944aad630dfc12756af84ca0fbc16256ad845a08ac18a56ab8cb6030405c863f082a0802b54c6472bf55a9e97b8043237d06560c7819500455a9633481e30c8e2222b51c3872cdd5a86169831a8f371e543cd86c4ad3f11c433e819704315a7635986a70f495a6e323967aad3311c40c18214ad2f19f40c28216919f203c46756958cfa061410c569388e2064c10a56918c8e59ec9838686ad1f199cb46c6472cf65a2e9838688ad1303ac1069687a6521a2a41ac83511ed5a16375858b095e5a0e06d8202ad0318d431785ccacff0834b3ed3290d0d59ee21e80c903ed09ae13583c6acf311543ec566d8a9e176c2b6420f88ce083ab1fc6612c7d46fe330966ca34340548df8293234159be3768254863b1984b374319863a106418c5485828a5212b28c44d2ca159de13283c6ac4b58943e74dd58ac23752b3ac46f04ca52aea558316ace71b8c12a56718caa4ac2b37c1432cdb1154939566b88aa4bdc2968486ac97194cb25566988d60c5ab33c71704ed59962ad8120acc711ac96d5661888e5452947c67708ce03ac947565f88921f9c42a565d879a11f2b2dc4492619596622487e70905595e22183f3090158e60388274925758e449556558eba594e23386770fc54a3e3ad928f2c3d59460a181faac9f1ba4128561182465842b26c46b25b1592e3f3930cac93099c13883fcac8f046cb22c77f0ab957261da807526591e063c095c8ac87110caf6420fa532083a99cc0e32671579632795e4ac831bb437487dcac7f1154986563da52e587aaffc51d2bfd58ee22a81fea5eb1e3c97a5639918a15b2b1bc27127dd58d622e87e0ac3f19ccb0f551588d25452b19c43b0f1e1f32b18c8cd0b5158be1f5847cac5b19d4233961eac571c3439456298eba1f8ab13c6e7095d5896445892c874b0e9443fc87f0fc14bd621d92f50f99588e038831aac43155c090561f8eb61f8ab0ec2f32c371ba4129561987ee025c0ef5617847e585c3e982f4ac2f08fc1c55615888a57b2b09c5530b9558463c3838cac1f19e42fc869aac1b052c1c6560b80e2008ab04c3810f454a5694a8544ac0f19ec953560588ce1f84b01d2990419580638a84c0abff4e343d255fd8ec21f8aafdc12903e94bd697a836aabf31f8c45e8544abef048c0fa55f588fa106417a55f382a249caaf8c88b127557be4628568abdb11ac24145758aea18faaf5c65529c957a63d887e0abcb19e4af255e787ee02baaf2c5f10d35578e383872c919b233449d55e18e2a1312aefc46907ca4a2aaeec0490499576e0b087ab078957661328314abaf0fac39855d5901e1502ae9c6e3049d574632a9300ab9f195410053ab80ee4d0242ac46907da1202419c83310a94abe02b84d50e0a02449d584b8a43b1b6caab4821954e2a7407a8a96896f00fc12843a1852a555a1cec4f7255d0b7eabb836326b90b6e36f86e1243907e6029810f011505c6021815d03ce07e431f40b78442123440c8817269a1dac9ce939928aa12dc25c82df05b60e841ce817110421fe428880b6a50b01bc94255cd8e0a097aae5d55702224ed2000c81d0001572608c835aab8f01c49c255c58b0a4d0aa50c06f2942068aae1c02b0222) (ReplayFast.packedGroup 6 0x3c8a67accf51c91386676f82951dcd35766ae8e409c2b18f4319862b0c7239341708f1c9bff3a0c1808f3a9bf71cdca2f4df983d607b42498041004535761708ede99eb0b8478d49dda5b2277265dc1eb03da27544eb8022996f5b4411a4cb18dba4e4a5f0c70d0e55276e04793b92879042602b94a92879013e02781091df90e860f581e700920df40e9815484f30a847ab41099d460334212841308361b741d082f3021237e471382792b7e386439582ad062e568c02f96c91bf509e671381ed03d64d54212841b0e1a1c2c38494711c1a0c5c12080490606559c6ff8e2f1c323854319862b0c7238742e4858f0ac6166c6ae4109882610941d082f3019a1b74751841b02120c6cacb82790a0a51d49b7872d2d961c2c65b828b2b8d09e6acb81091cc21094751841b063607b40f5841307420bcc9aa944f0c7a18cc315863904f21bc4386870b2d96571cae0828b19ea32e43ad935084f3565c0848e61084a3a8c20d831b03da07ac20983a105e64d54a278229019a1b740f3862b0c7256fcae082792d96276c01182490092163cae3828b00ae2f84658808f1976205c098876b1d5a55ec73355c79c8e3d04799805f1ce5276eb6589db14260a2c7a08f330a7a39caae0cea302123984212841b063607b40f5841307420bcc1148241055a008cb658954ab7f08a40f581ed092a13bc01182410e59565e265873128eb104c21283a105e63a8c084936f2d96398420d831b045207ac0f6824112aa008aa27c027005a3922084c413084a0e8417980cd0dba3a8c0844d3f8e1a34fa084c1ed084a106c0f48109289e0c5a9edc56311a94e4677684d11de54c8e209841b08f90e8675180cd0a4a0e84212841b25f20c6c73093231c2338449c2c331064e2bca708ce1115d94c8e730842508360c6c2098b0f2d961c3413c82b108f93d7699187549c230cf45814d3f85621caa67ac05311fa21bc40e934b270a023a1d0cea31c4e37e406686dd084a07ac20d81ed1a7e1d5435d86bd0d62008c67a83a11c1a0c5c37f96c91bf602cc086805d1eba4f6c13f82892d7e5ac47084f5d8a7a4d2c70c43a19d46033436e8df91a7e1d543588e15084a106c1d092f906350e8601982792d920ab41588dfb1c123844059810d05c21b6c1d08e2ba722034267ace27084a106c7ae92f91bf60c6c1828e2b0826108413c82ad05623824708838b05c20d8c67a4f5d9c2a38ac36b8e27084a106c706831706065b246fd810d00ba3d747068e092d7e555c94d943c9ebb38ac70a862b0c7201246ff85950ace2c2269fce151c4e1b74212841b0c5618e47ae944f1c1a0c5c1818d3f056e5ac4ac08e2b1bfe16542b38cf9067232ea69fc6dd289e38341818e330fa638441148e150c5618e471594752b2e01241228dff0b2a159c1b28d3eab2f07ac0f680232d6e0cfc4aa547588261084ae996c300920e32a27c70d10e53d7671386dd1c123d7470486f10e1a1c2c70696bf1c320c0c032921d275b4a6c12f4f5da75a3d7490e53ad8db600cc431934f2b4612829c2d38509aa13447b553859ece136c7c253098056009c7224fc5852e48727c0c0492d453a8e0278ea31df93de602c93ad28d13d7613f872a9e931c1c3b14ea3a8420332439c2ad0e55013e066804f1ca21494265935b1cba137c26e84d710e5397670c84cf1c29013e0278e518ee63c0a1a4c7731f1d013e0278ea3069238147288111004e03341528e5d2d764cd43898f3300ae4be40478e7d102e1dac47f4e5d809e3a8c1a481ed03d64d5438e8f851cba4d6a7a2c7110ec521ce7b596bb1ecd0d2606687371c0a013c7518e510222009c0f681eb26aa1ba41528059011e206440d881d104a21cc4838f451ed64fec3658f791f0207b40f486990fa61d543f982d908ea3c941a4944f1cf13d16702804f1d46394408882a5004e5ae2728c1ed03d64d547288e490ee6396401696bb1e923d147264ea39c0a013c06687731d4639447228e5900565aec7268f491e8a14947244f4580b20a940478f2190324c2cac24ea38ee63814152804f1d463d1402c95c31dbd3a8e75196bb1e053a8e7518f209e934be47304f45854a1c7431e86330c5618e478e95c30ee6015c02980551f1e3ccc73e8ec50afe4e141da82c69d470a94ae1877300ae014c7d08f372d8e3a02730c10f022238da02fc0b3021a14f402f4e3d8532565a027c04f1c7a3bb272ec0cd0a1a1c4499a4e3d8a4a0332027c04f019938e671c87130e1e3d2271ccfc50e2e3d02700c0590971013e70082a5009e206440e930b120e5b8c9c4404f9c020a94adf86cd009e4c2c481877327125b6c9fd86f10df238e471e8e4d1f1e3e5479994bb076e571c73e4e3d8baa18cc31c81ed263a38f47a485cd1f8a3984ae094bb1d1538f626493351cb25b747694e39a66a3d72027c2a5005a1b3424d889b094650ec2af8ee71c720444ade808f034a013c02b81e71e8a51d474c404f9c72044404780592b7a06bc0d281eb03da08ac98482a91c7a3a8c02796e49c7b079c0f496e69c73079c71c8e5d070205640d281c50122015471e530983ce07a408895bd011e06940d7805926125b9eae4815907023b5a984cea326123a3a700d5bf1bf2384401996e704fe0a641468e091c1a380444d943b1bfe56747154e01a8ca38bc37a85d50c6618e444e939d0ee6389c389959f1c02)))) (q (q (ReplayFast.packedGroup 6 0x23fe73894951e4d0e8603e804f00f20e84160841b00e6109418a805101f23c0427b852511fe3cec78b8e4714863cba47fc04f00a223fc7d78f271cb23dd4521c4dd2b8523fe98493bf009e0144066943d10de20740478e45060e327c67a84dd1c390e8620d804f00e6109403c831500ee0144066807d1e02290c16284f701f20e8447f8e870ee63a0a47fce19102e1dac6ff88ff2af63eba6ffcf3b0ee63d021d0c0f91e021494a278e451bfe13747518f2f1d820e8447f8e9f10de2074b5a4dff9c8a513c7298ecd1e7637fc7b780b309b6389a722ce8309ba39e2713c16d1f36205c1d096b51d513866a5d8e409487013c20d8073084a01e418a80cd01f2290cb658ad8994b4c6c3e74a438836013c039842500f20c5478084f78e6e09e6388876681f33c0413f8a4309ee38bc65288db009e01e413f8a4309ee329446d804f04f238bc0388075084a18cc20d8639054a3e247668e831c4e03e470c831b1f5e174c7da830528bd389e7c4853d1f5e368e3899334994b0a9414b8f2289ef13dc70240f98e6e290c13f84210c7238bc13c82a5052e3e247418f2300b2043c37488db009e394c00b8007004e02cc9dd825304a20dfc16c8785298e0bfc07c8ca5105909e615282789487389c3868da304fe1b7446d804f000e094c27b8e0514860dfca9c8e450e624b2c2a487e89c8b13dc7028e270e1a3caa521c28b1485389e13f950491b7011446d4da389ee5afc13f8da29c33109420d94c72c465192704c04b1c8935567048d551c41201640294a29c13382479d82851e453826149829f1e2d355670682871c11246e0c581da91b71ba4178825089ef236c771806b09ee09fc0278e271c31236e27b82891dcd13de13f86330c7213dc0d281cf03aa072448d8d55045651946fc85cd1b46236c263894b1d6a3bcc77c8e951dda3c3403193da91b708ac6fc81c903aa073c0f581ed0996027ca388023114a12541ca8eb51de63a540318eed1df2167446d4da38dba2f826aac91b09ee09fc7288d55013e51c4a824d55a8ea02a248dc4f70392075413f809900ce01ac0368e510c6618e42e584250836108436e950729ce0c7c1e5891b1dc6355473e8f951f1e3e1418383a30b3e351a6aacf0303d22ef47408e8b0b3a0e8c635cd470ec2368a5dec3070a7a533c635491b8c66109420d831f0c72172c7648e691d763b147698edb0b360c1c48d44f784fe109420d862b0c722ef427b806700d601b403483151d7639a4762828d05020c047668eb92a0e56042428ed31d323a3c76b85950a7a3b042b38d5489ef2ef413f81eb03d2013c01d80ab28e2389caaf8eb5033606641dc84f6aabf09fcb5e959f1d720a647664e2785e2389a27bc6330c7213dc28585c8977b2ef4a54c00728eb00ec027545f8b46355aa23c70f0ecd3a662818730977b14940b0827f0c6618ac31c80ad014a141c28484f100d6172ca7f858f1d320a347b78ea91f122ef47cd4e998c7218ac2c7863302c2172c79b8f331e5e3a645dec59d0ac606ac5de543385fe1dac12f44f3856e13ca9f6c28b060206b41cb81f92772096a9dad29b27314dbe01d80a8a6ab4ed49cc52d58dc613ca415c285011d1a8e1be859082db088c415876b04be096c07b86a302da1fd294fc6030bf213027b5d471267d3d9e33b820c9eaf3e3c7698f41024a3e827a6c64d08821f3a795c28b1e993c7694f84769e373bf426e84d71d5b14947b34ea389ba137c7b54e6780f2557a72ec5e102d23b22728cefd051a3b8a722c1eb03ce511a717c28b054a3cea6aec0cd15d132964128f2494870a8479549f987820a241cb8cb293bb4b54099499d8a4a0be24b1d2fb297d258672e8e208e5b1b74396491b8a7a355a42fc4d5123504960d7859d255d03360278e41021a044473680671c09013e0278e41021a2672027c0cd009e1494092885f014210940f5841303da2584011822905e635744a74961809e217c27880cd0a4a04940518509099609fc4a28e411dda3bf477986cd13ba09fc209841b05560ad4771847d1dce01944b083d704c1217e066804f0a4a0494212841310be0bcc12182410e9608a415c947127da1b1424a8963019a013c29281250826109442f82f3048251c4121822927da1d2c3628495056a0ae420d847d19760d1c521485f819a013c292812503d6106c0f6885f04521ba401f82b904aa008c24a8ca5251a32ec521833b13f1329624a852512c707ac0f68cbb12c5217e06685251dda0334292812504fe39040198edf05c2487442f88271e4a26724eecedf1dda276601c86db1c5e48724ced2f91cd9266e23e8e109297266c4a584cf09b23e124cdcf671ede134c7b5494b9d5a3e22092ce67084a104c092822904560bccb5e89d512960b8497c822b1c8e106cb568e37060227624a5c1e7133608a472280c9129104964ce8413084a013c4a5803f05e600f40128ea31cce27747208eed1d2a0b8471e8863269e50cc77c8507194a04949ad8e5093bb00fc76f499d809e252c01f8ea305323b7a4a5cea3009e07ac0f6802312960a8c14c828d014a1ab4a388edf1dc63b9c12983e91149252e356899d04a627744a54cbb824a3bb24eec04f083602941a389dc933b079c4ce842508260bcc65d8e410192252a756c4cd1f353a8e77e8e67809e398628487309c5f4bfc2504e27807e5b0a70ece5305c2) (q (ReplayFast.packedGroup 6 0x3ae274cc4611d3139762208e5c9eaf00e4aba4f4180ca573216dc6dd05b53cee32496329e6f136ca2c4f33806e53c2797c7112b313cae0e295c89e4f196caf94f23808a54ba78dc28d28a13c5e24a940a91e7018c4794f0388da50aa471c1e711c5393622381fe8a3f1ba428f437586ea3932773c04d2a4d3b6e224964a9daf1984b3c44c780f2131a769c04d27f13b36b16937324ed3b2623696949d8b19ec2ff869a9d8349cc10080b9264d3aee0a782029d73119c3f04eb588821934423927f03ea58449554ead8c9204ac22081f49d47113c0a5879d07193a7e13293ee9d3319bcaf44e958cbe5a12747c677253a4a5c105839b0fc13a2e33486869d0f23ac3434e838cca191c3434e81889a07fa4eec0b3005e277273ec67102d2082a73cc5df0d1539de335868926ee23ac3ab929d27be038c1064e738d0e39c69b987e09cdb11bcaec4e69862e0c6c05c960a9cbb19340fb4e598cbe0802243c753090d14be3d88dd68a3f01141788254880f147c297863e875300b436689330dee1b349fd802d12062404985939d0946176c70043a78752101c1d34e5380561b3c4994e4d82325682724c0572a31387637482ef04a13856985934d29ad368e28194a499eb00e436d84a2996301a408b81c3033d2c2e58582a50516429a585cfdd051a3f7a573cfdd05023f6a570c16902d631fa552c1eb03da33d24a5c7d30d321fa2439c36704750d261cb826081f30d2407c8e0487433bb477c84cd1de503e67808e1d074221cc07c8f010c6618e4036806b0136026403380690b96368c20d8425062a07a456c8a99158a2b9c0b48e14874303e443983a1009e033420d806b084a019c18a8b0b196201b4319863900d2172c78081e91296385457080971549385675d83011cd1252e292894a961701b4319863900d2172c0f48b0515b22c2c56480971cba2a72658c3a1009e01b4319863910e601a42e5841b00d610940338315019a03e47808cb12d96385415c8ad89c2b013c0368067083601ac2128315019a5b2c7248b0516162c1c2598e149c831b6c7204e478db600e472648739c8e21cc03684f529523daa728c1671d69266e05380a903aa0afa439c3491c0a266c4398f01084a106c292852d1b46013c0358067062a39440338e6c9ca301ac65d8ee306022c12459c0651165390601c8e40924301944904e4da9e20d9ca99499b8a0e391a439c34910e6142c70248739e021b74b158f010dba4e4c07c842508360c5c4398e4700ce5b2c1d0899b1c930334212841315da2b6415c82f293370334209841b05b21cc415d899a9c8f0d247024e2780721b6c9cc48739e02389c78086dd28e21ca21a4cf0110e60d2429293909b4714b4066434990e6132c78083490e16510a439cf0106921b74439870b1b4521ce4398ef29c8b1a7425048739e0221cc292852d289d21ce780852d10e523fe00b93c890e73c041a494211c8a016407c80cd011e205c9ce876b009e3c041a486dd1c92391c38680751c9a1a7437e8e592b9621cc47f4e4d80b2023c40b939d275e12e47268ed30b3a14147d04e4d8a7a39a4282859d1d01392602c80cd011e205c9ce876b009e01c40378e4909723934a1e8ebb0a0a167479b4e4d809e01c403784b10a0a3d5a724c6fd0e0a3d02722cf01069232c402c80f9019a023c40b876b0dba3914b158e478962571cb6595cc9c8b0164066808f102e1dac02780711e0650f47714e4189424bfc9cc4e399c3206cca14886291671c144594e27800e3876296804e975f06d45d74e198db6554a6ffcdff153e04ac55b4dff826204b454a4da389de1ca267ac229008a008a521c10f011d276e00392f891eb1b34a8d434986920e862968f008693013c1a4807111ea37fc07c804f069201c447a8f0107423c6c4ed8a43004e1dcc72c4a43809e014406680f9011e205c3b595190606013c02880f9019a023c40c8f010a4a56e47ba49db809e01440668e531e763ebc01389da91eb0e847808f1b06923c0439b804f00de01c41d08051019a03e447a8a431c9a3ccc7628027011e205c3b59519285e0bfca238f94948703e4066804f00a20e841a4807100de3c0439b88f51c8203e4013808f1032205c3b5939d1d6a3c0439b88f31486546417f94472b7214947be4a438eae3c0471c933491eb3e247298f3b1d9a009c38288f5011e3ed440b9433288d0d261d08a431f1239f407c8e4d1e0233d4a5d88170ed651447998da30691290e1d0804f00a2033407c8a4309ae1bdc70e8e19004e023c9d78817103a4e744838e451c4e1dcc7434e2780ea39a43ab8e269c8b013c03a8f010a7a389c6d18ed29c6f1c4c3b14e2780a223cc71382571c723c0429293351ee9389e07c94c89c33135c07c8f011c6e386440c930b0a4a513cac28e489c3b3c0470e8525289d387620d8425062a01f4027807b0dee135c02880cd01f23c0431e86330c5618e40f4808f102e1dac9ce84b90b323874739943d28aa4d441ca8737033a389ca238e8a9c4f023c40b876b1ef2024c74081cd1ced387626b804f00a2033407c808f102e1dac20d8425062a03e426b94510ed2571a521c04f00a2033407c8f011ca63a0c0138a43011e205c3b58e1d1d9a01d479d88fd8e0a23f270ece831ca6013c1d0807d02c201ec7808a4300be3ebc38993351e0133d626e8eac9487135c26885251edd) (ReplayFast.packedGroup 6 0x37ca68dcd1b299e5cfc1f8974caeff1174b0f577d800e055abbdc31b062e01c49ea5779803a003c07057778cee119c1055775889e1e7432c87dc9ecf119c7b3577388e6120abb8c4ad02a64c7a0fdc47303f536e632b85350c6a16526d2cda51b720f5c5db528b88e64a2a0fdc1fb01fa01a410a576faeba00fc1c44d1ba99e346abb6c6b30e555cfeb9f93cd88864f32bb5c29120455da616980d51e3d5d9e07197309a370d1c19f8d1aa5470c5c18c82d325455d962f985532ec7129c98f57618dca1d52b02d6050fc55d7e116822b062d580eb2984670cee580abaec3892e7a0942badc6e90ea95d663d887e4a7671f249d957578aa617ccbaac657094e1632ba9c6b10ea90e7e94b839f0eae594a1cfc45f03ca4a7494b8f67073e038c44382c906355d460c9818d00455d3e22f94a2873f118433b8eb9073e082aba6c345067e32aaba5c31b062a1c4c45253538cae4d4aba4d0031ff20a1c7fb5747800e040a0a6c65f089a0532ba2c7790e661e7aba1c5330b295d062ad863e90a7214ca73c84303794f26793844d03ce197ca8f88e31f6a539c9e4573fa99e35941928d38abb719dc233929d252e576ab9ec3890dda0e32b9dc4710785502e1a7940a98c3318467d552f87161ba4a975739857e0b1c035932eae1f19743ee4c6fae1e31bab9bc06f03315cd6386932eae67019c05257318cfa0872959d2b325555cbe23692808377212442181baae5b19f40cb821cae571c543dd57298e2e1eeab93c81112753186b738c60ae4b11b496c57238c6e18a42c756e3adc63fec89b829322a15c860b081bcae3f1fc4472571da58a11dab8cc64b2e31336e1a3834519b5585e33091bf07021f72a67d6172cf2533aafcc6732bf15c6e32584332e3304ac0fa571780ce01ac18a5701868e372ab1bc1872c6d585e22594cf2e020fc423e83f10896105c20c9617015d5c563e2844b28e20bd4315837f0fb95c061a28cf086df112c1b79700acdb04acb3657138d6a1aec3b1571188da1202b87c8f91ab15be60088274abf71eac0b095faa99f0d1cb7c94cf08d6372ab86c4412569533e1a38dcb2e1a0fc4a678cf0ae1b1fa40574c87990e23e46dc55f388ce19dcaf99652ae1745241cc9156ae131d6c8c95707a09e0a6480d563d88c258f2b5cc4672d715c16811828d209d5c0e1a783c0a197432c087905eadf30d1cb7c8dcaae030bac21556ff843201bc94041fb814a5bcc01e81faadfb249494b8e98adf718b410c56f988965bde3f48482adeb0c0c8c853e5a7ca0852b79c03b01495bc670982a31c455bbe3cf838aaddb00ec05356eb8e121eeab74c67108ce3a640ba95f2adcf118cb5e56e5adca0a6c1479122adcb3fe41418ff6adc75b8c148828f20055b8e89f82a71ff15b768bc917b0ede45daa66c0672999468e8e690230536468ab6cc069033d5ae6166831525e2038c3ab96b91ecd5b5e03588a4ad931f1c36256c7858e0afc035827cad8700f41c756bd8eba5064b5cd2992ca55ade2b287ccad6b19bc7d752b788e64adab58c0df05e5516632d9458ad5b001c13a5667acce20ec13a80750b9d5aae22c83d708ed0e9e0b587b1074d5a8e21a87cca7c74f8c78a56898f563ae2b42c7f1090d5a0e3f89156acf31fc42278486ac970fa448d5633889e585ab15c79d28e958a60b081d6abfb19ccafe53ad80c24eb2b11c06700de0762b08c1cd0431582e22d94a2ac0b512c49e55fb9d7257ce94c820aabb73ae4aed820aabd3189431a8534a673594c99c8f66abb34b9c72e55d38c824ac2a63c7c905a210aaa0cc677298d3a3e747944a83030604a0c55cd80ce02a2ae5c0df03f557260bd9620ab8f08fc15f55c383c2076c03480a8ab8317d42a9940cab7f19343e755b188c60832ad4c1eb06a24adaad1c64d0882568c0fa555381fa554a0a6c14d2d05510e07484632885568e97392aaab434a0405c94baab3f37cc2ed8deeab331e7c1c6559782760534011557b832a0862abac73705e9558628b94baaabf107c20884250e79554e07d8022aa63086495f819e8f0b0d4c3c24805900a3ccaa97c38b071a549e0248250aa370d44011551988964adc96983530d89541621f864d27f24b9c3e754f191b60e42a75c26701fa0c62a73c13b00451cf6969873d0855535e02293f4a99f0cac6b254c991fe1b1400e8102a98f03a4106420782ea081a3dfc6ab0d4e1efa17dc2fb072151c62259470a9770864940806f020552e600c819ea95301ac13a54a5889a3962a51c0eb0cea0832a3ac4a70c02164aa38c2f528cb0dbc215545f8f22244446f545982a2080a760c65b1d8151461689572a89f1164963544b913211daa21c671041950ce22880df05f150a622880df25a1502e238842a9e4f113479353fd82ea19c410553f98c9a59ea9f6d2bb0c9a4b9cb3d42fb883e0bea9edc143089a080a9e4c44d24e54efe16682f4a75f0a5cae55391806a56a21d4c4cf07512ebe26d8bae82130a2c084535180ae4fb299ac1e72d554c6e3339688a62f015cb6c530989aa5b5a853c2992b853f7e15695609f6b00249fe4faf88ca58a27d0c6cb2db521ce36c88729f3719c4a254f9580525ad27c7c10d262d3e2633b96049efb10e4afd4f79852256c27bac4df297108d601a82349edf00dca984f6b80ba53aa2a8c4910aa1144e2478512923b06a448e4eb98cee))) (q (ReplayFast.packedGroup 6 0x3aee32d845101b23aeaa67c4652d7a326a8e4d1c9299d55862309758a8331194a0c4c37825230daa67c0a12e99528e09590e0814309fc1a380a0a767036c0fe50cb90a2048c86553a38aa64c7a99cc71527454c86317956085970b2c21b87fe8fa310ec3e852b582460daa865c87706d5321e1e9836a98c3002400c815a814302848658c61190d49ae07197bca3fb11bc13284670cee3a7cafd83c298c331848e4d6152f91318605084472bda0cfc63050cb9b96421e223950c9b4b0aa417942418482292a6ccc6010d193646229842a9af35e8c4284c27af424ad2535c65714d614d25e4c6eb0f492e6e00d801501fd2a3600c8013020529ae253854a949b1d0417b487990f23df2525c0dd05e51e0e3c1855b06b50d2e22987532f0a4b2a050ccf127c25f241a580a11a36326c4d58d8f1a36292c64d84671b9610bc23b8893253a528c6f34a4b9b965efc6d84a3986ae0f0a4d5c26508de5ae243dc26508de4bc2176c45d2c0909a627880a681434f844d58453081e5f24239834b059a346c3f78a4b01420904176826905524bc418a875701f629ac5e4975107965a7ca1642698fde11cc166887b264239b418a87571b3209a415592eb08c21eec6bc8a392702533a43dc24114961fbc23980fb184e366452692f12e264bac54640a1af924f84525834b1356114c3f7840f08e6346c5cd80fb10f60bdc6c88da525e21cdcb8987630e0e1c3c1608bc907965d44050854a9b4b36449f097c9069626ac22987ef08e6346c1328bc9979236626c8d3e12f920d2c4d58453173621ec17b84731b224bc4a1082be9b235f249f0834b1356114c5cd840f149b309c6cc87ef08e60c4c5264d79a0be04448434c2788e6099474f83c325e2065ca164b9b8fde11cc1668d1b264239b418a875725d24bac6cc87a125c62e6c1fd82af2702432a5cdc4611a3628e49c094cf23fa472493597bf06c635e243dd3e113565f24525834b08a61fbc20784731a3603ec5cd8d99184e4bc4b8992eb179221ec5464c2786965f249f089ab081e114c3f78b9b1b3211cc68d8c2717932f241fd4c27af920c4c1a593e11356103c22987ef173636642398a4d949a2f26ab98bb7ad2a1ef25cdc0fb149611cc13292f12e265a7ca1683cb01ba5d42546d14922ae5c2c1cb9199221a1c3c0ca87c2949b455c8c9875b1b49292e23986b70d7a1d8cbaf4a399a36455c9408c27179219f41a38d9093574f84be48a4b25a21d4c9f097c9059a292c96884731472346c9f097c906961fc41668a4b05e609041148a4d135611cc0f4955306b22a3497892e3176e363a546c24304522e6a525d3e114960d2cb424a4b86961fb4be4847327c20b345258a8d26724efc51c93bf1a3626ac0f484730fda292c1668d9925da03743a5955306b22e6c36292f10e0e1c3c15f957307f54ce668d93e12f920d2c3f6847314962a344d582cd04864ce4990831504d20aac9d992eb25c60d6c08e821d0cfa3664865d4cf21954ece23981e927665b242155339a7c2090468d97c906961fb40f4847314962a344d582cd2672554c978835925c62edc1a38d78976f5f24239834b0fda346c5db8d992ae75a54a6791989b330d1c6cc4bb7af5a5a0a546c0dd149b0b345db8473059a0994736835525e25c4caa94a39a6420c5439b82690ec526ae4d58a27149a2a3451c843908ba4b941e79592a67303f407d847303d20b34121824100460d645cd4a4b868e292a5dbc47303d23c542154b9b859a09a418986c50e9655ca1acc7c706b210aa535ca6b144e2934546867308ba1f8cbe589aa90f7090401d82bc86d31adc35e876286970d2c1b44611a53a4a5c99c4369993623e46f3434b9882346c9f097c92f9e11140f4846b059a1f14215834b0ea64b2c96893bf0f0e03141188d8f088a598c21c836910ea21ec94b881103ee07c430881292f5e2e6cbca8bb686d310e4235965d06d15ebe235826507d6247cbd792f0afa31d5c3ef57cf8fd25852b17c4692c5d5d663379758890f114c2434c37825a30dabe6d79f25ce3ceabe5c4412f95543e1ed971d1ef936466bc8dc72f4619bca874bc997923642613cc13184e0f6c5a757cb926a24f4a25d7a328953736114822b057d2f265e483db1b995f261998d64af8f090406e82f69ab31d743ad8d58a5b711b496d57c582d604babe1c35507895f06236844509055efe1e78d8ead070fecb4157bd82c21eac3ab92d6af7711acb1757b98ef21eeabdbc46907d611fabdac70b0d895ece20783c4ae5b11c4b9654ab88de09941f597b310ae24ec75c96530f561d5ca5557b387d6119c33b8f670416038c0b097b19cda107c74f54e7a9ce2122bd1c4412f454a4e1aa8e9e923f09942369292900f010c9fa412f88c21ec448f8e98824f049c0978806af5f1d5c3d587deaf5b2f1c1e98db09ebb1b947ae57ab84e20c52bd4c2cd25a20bd402297a78dc6094abd2c2cd25ca24d44289338af47211c93f92b506ca4aaabd0c36725555e7e21c864b026207d2bcec64d02624bd2bcdc8952f33116423b52e588821934423927f25c94ce62339338a7fb117c9fe57978d4e1e82972ce5d25ca1f3abcac4612c3d5e4e42381f4af230a7c8fb578f809a2b3abc6c6df0f415e2e1648886af1311ac23f57878016004c052578585f20bd4bc1c0452a995e0624c84930b195cfe6d894cf8f62) (q (ReplayFast.packedGroup 6 0x61c4c35877530e651dc2928f8cb0e714948c6586b9ec65b6c364986ab0e31dd4a5f9869286261be2928fbeb0db61b43b98f90b0db1dcc3ba8fbd30ae14947bb586b8a4a3d6ac34c5251f3d619e18188b2b0cb1b343658f7ab0c71524ac558618e0a0a047b5929b1c4d1f6622487d8b0bf01ac15780a8b0bb0b8c9cc507585c641d2c2dc06b007e0aac05458598d2a16cac2bc6cd099e4feac2ac59b0e021eca891d749053e0a4c89158538256539cb8c58518eba4ddac27c43f0e8e3292c24c66b0c8a5f62bc1c44525c94d9e07597da8fb7211c93f88910fb64aaa89bc12b2e1a4c1cc2449278cf611b410c485382ce4dfc1e98852921f1b6c493423d806a1b6411e485d85c60a5c42e488386fe5e0a440c069007a4d9a34fc39707c22204441876b0d3d220e4418881121e1dac89b44218842106c1e045c38b865802350c6a10f2121ae7b58f25104e21aa9c3d38728a9468e8d1828f0506406ac26c067014d52c6013828b296120ae015882ab097015c145808ea78b1c149e251378f221a84aa84ffba24a44dc1428ffab093175c74157adaf5a58d2c23c66b0d124dcc75c58458cf2584ac21c4611ce319a473858418cae1632493c92709495df6009977ca5ff4bfc252583fa98a1a12ab9c46d2ae51f663f387d89063193c2f8883085f7112c11f82faa60b1934341930525555f161a697c4ac1b0d3c1f4960cb07b1114a8a583b8c8e2b02c1cd3790d1560de38584c0b06b4dcc34558338e9a1e643ee529581ea4a52495cf3b0f1e24aac18c43903e9247e1f5891eac57052cb154e53853e394a984c02b26113ed60f38fb4b02b10ccc0a420788be081a949c3ef2525572609c95c8abfb1194afe4ec58c9e3b12439c03510e534fe36f8d3ead5310e4b544f2f80ee3cbabafc42501f21d0420982f8816f019405b486780ca219a73bc4671ced53d603794f49cd35d7c734416d80b605b2b12c4352c49334e0b08cd2908301944204ca58c8a3292c17c4a929e6008ac13c433304d0d660f58358a6eb19a49ba8686b05b2dfc2ef8d34b05710fc3e65829887a07da1e2c40d0789605621e98148a5f14bc6cf5827ae3a07da9ebc13727ad5f5e37097d6af9703a4be555b181d256c2008c011000e0382bf9d7f30d11609638c86c4a0c319acb454fd991da1a227e7cfcf1fb204448305031a6621722814cac7205240c481e46278c6a189c2c85823889e1f72bd6d7ad127539c67388688b04332bc19d8aeab03f105c206838ab03b046c0ab51ff845247fac0dc6610fb9606622e9376b02f02fc21558158882347a1a8c00b06a204fcbae5459889a5162a9fd53f165d53ce2ab94f2b027155c0d141bf810a06fa3cbc3530f2d502e0f4940aade35bc415082a51eb15f5e02384aea41310cc0fb4ac7958e48242689224a3ff08b417a5031899e40c2563c4d709ba47fa194d7d706520d045634a7f8c8a190c53f432986522b12c08c74101f14f5e2ad93d697db60445f9832f17d9604619d980f864a3002c06c18b2e05602e37084aeac2f113cb0b58098c8a190c6e243ab88c20eaa43fc7b11b910eae43f83aa9b7f10cc2188bfa974f2e9c5d285df1b7d2e9e2f285d7174d601e64b85d719316016323864317d14676227879b0fb939ce3348e72a03b0e6466b48cd919a169a809d19d203a0a04809519d852e0a2c8ce5803aff25b02bffc1612cf936661fa814b1b315efe11497feaa7f17a455654f386a253ca25bc6e9096d4f5e1a8953e958f2b1c19a97d68f2f1e5c9eb5511af7e177c2f48dd68afb544455645758afa15d261dc6450c8e190c61d5801908e07dabffc22b05795ff620b840d07215fee01e839087ab32241ea8c529f9f043c0868fceaff310cc218843517f95fde03697f5807e02a2bf9d329041559f6335967d04155fc601f95cca8cb0ddca3257ef9a1a2c74b488c18afdb16ec10c57eb8dd61e7abf4d7af178a175c5e057e7883e10441c857c9af923722bf2c6b30ab95f8e0c285fb0b95311603780712e050ca619d8c4486430ca4190551ba5a6546c21555c787ea571abf0c3050602450abd6c8910d110cae340951686435eb4195832119455eb667b8cb5066e2c0a194d7ad06515f7e35986a70f3d5bbe114822f2ddd5f765af85e5192d5bbe36086af2ddd5f6e335845b2fb31a24994820cafaf312c62b833715995f561468f4087ab0f5463f57d3975617946e157cb88c65b12190c321064a2b7abe4c5d71b8559fe335845b2cfd5efe5e285dd17615666b9e9598af7b224434557af8bbe17946f5432986522bb419a8ad8af5b0cec1978341193d5e96218843515fd138604284e0af4319942d254b9802252e2194c32306522b5a195c32b06422bcabacc013000e0572adfc6bf0d5a1e92526c441108e49fc72e95bf018a2932ba6d2e10f9d4ad63c392b485970d341655747830e09c41e356d9a5fe38627bace4927723dd2b64c6ed0f4138e60168e3890bb024442e9398ad0b0fac1f8835a803b2e6c00e86c4ad0701bc0cd401980325cdab2ec0092e8d58160048007020123febc396d881ff00fc05240198032004c07f401d91fe007407f55fb86b610aaae5c2bf057a028c39453b386120f2a0a0c65f02824eca949c17d2525564e1f680ae825f05d4097557b8312019c0ef55738cfa55ea8e4c4512b95336e222846b2f4902868e480a119b5) (ReplayFast.packedGroup 6 0x18dc16282470f661c1c38583170ba6296c7b18f4b1dba3f1c1cb8d4294b7107421183c114b63074635c427083a0c5c79a8e6b1f213076213841d062e307475e8f430736168c6354c1d873230746a18ed4983b0e642d18dac94b7109c20e831708460f047968ebf1ea63d7c1d185a31a8d245e7c184d11c691ece1148423083a0f0404982c50dc6091c3e487c730fe1b141628917092a108c20e83c10a0a1ecc52d8c1d1c623e5c2688f7e983b28fc1cc83a31d7d296e7078f3509a23cc251bc399147d248e20a841d0f8a11f43f54917892a108c20e83c104fe248c7098f2d1d7e3d547a989171ea1248e3188637092a174c4918ebd1e6a3ce47a5859b073628da491c49509ea248c76e8ecb28ee3b1a491c397147d245e01681248f6718c431b84950ba6108c20e83c11466296c3d88f631e960e5c76e44f589ea387c7c384d11ed913d627a8e1709aa3da227ac4cd09b6386a123c7c72dd5024e15582b50126132c12389230f66578427a8423083a0f043188637122b172c3de48419eaa134c7a944f589964ae4420987f2b164ae4420858328621c3c211841d07821ef441887c50fd213d2420c423083a0f0442084cf1d863cc47a883971e62109c3e3841d25c60c5c6a18f769083108c20e83c10f8e1dcc9718f908f67248c123809309960ad4155827f082a10743e28e89122e1ecc4208f990d3211f43f74841899e3bba3d9c6310c6e174c01f841508461bbcac594310abe160c1c6825523921ecc7b18f4b1dba3acc48e8fca8f671054211838d30ee10741e087b31e5a3afc7a98e9d1ec20e8c2d18115108235b40948c1c8f6761dc3d98ebd1e6a3a6c7a3839b0b460d946b647b387321ecc76c8e911d8e1b2c1b28777122a51523d9d47910da23843d985a31f26247475247b387321f14a0b8daf1ada1ecc3c48eb0922f18c431b85d3084610741e087c3122e3e1c7a98f351d8e3e5c1cb859f1b593a264918093099618c431b8e890b9a524a6a3c3031a8d542e3b98f049dd317e4a494e8980da5aec15a8247082a107474449238126132c4918ee91e7f16e49d54ee98126248c03482471dd2132c79f84d927974d6cc3a4f3f89961dcc9db8fa29dd31074491987f0e220ad412384151d1311f473ac7c50fd613d2735c3991a870c0c6a449238126091c491876d8eda3bd2491c4cb007e4e5a48bc4d30eea61a23e1c7c3099e134c7b647c39f0e13647b4476d89a63bea2dac6c90d9661bcc3244f58ee63f22123c2b91dfd024e15c824709ea024c7c544f5848e0ae413f98830ed60aac79e939d00ca3d04a2a93c5287a0bfc1ca8ee90b3216d47d84093848e0ae413f98830ed60ad47ac82ab1e7a13d476787c70eda3a14180805d1ed6096c04986f1072a3cfc7db476d85720aac15a824704fe620c3b58f591e7a13d4767803f084e107473a8317122d13d63e480612aa20e5ca1e86f104b64f2c7d84247b1064e743b582b5055609fc3e4841d0846248c481930b048e0f046a186f91e3613d43b687c70c6218dc75f8e6b1d96019c7448edd2a163b1c2e580650f8650f43878ed4aa171f2431d84290c6218a411484950e2a4ce4c3f86e90dda3b0c768987d1db13a2676586310c6e1eac1cc94770b9a0974763830329fa3b5227acf1b0df23a2475f8e6b2a163b741cc945504ba3b1c18184f52b763b52a85d2b91d8e01947a093c5287a0bfc2cc85b51da93a2637c87c90edb0184aa8942f04be50f47af8f6305fe511a123c27f05560ad4491890326161db437886f9048e61da3b6c27f31061dac3e3876d1a8652f41ca8ee91d121c5479fc5c70f853a269ce827f0ed650f4a5e839504be0bfc3de87c90b3212e47444ee9856a3ba413f98830ed6024c7874d4385563b92123c423083a0aac15a8d430786125401f87c90f8e18a431b822930fe1b1479886ed048e3d1c7998e9b1962070c08b85b92a15350e24a87c90c7610a4318862904521c5495c933930fe3ce437486ed1e623cfcc3e8f468edb1db42648d429d13511c7c84d438556350a3b6c2ab0eda350e77a80651dc91db615582b50eda350c7724e7589e256ea6a1cee907323c3a48bc06909e20414053969527551db6211841d05560ad41e198830ed61f24213876d062a245c6a18f1b060609e47444d438f9239d418282791e85245e2788d428edb0aac13f98830ed61db412e8ee48edb0aac3e482ff0eda3d2c18182791f8d1db61558ee505560ad4c41830305fe108c20e83c300d2245cc4280a3092a1f243e38229020652e42cc84bb0f661b143b687770dda3f0ac42c2ab056a108c20e83c31b3d620e15c82ab04fe0ad448089231dfd620635387b8b0ff1f243e3822909261bbc362587d8da2158424e49238f921f1c1148923092a53e437786c50e221dd4c3dc77330d714947de54f9892a1f243e3822930d61b14378871129f261d63b98f76b0db1dcc7de586b8dd21bb4c3586f90eea3cfac35c775297e3efa491d86d30d661dc3b482ff30f661d4a5f877512463e347b48f931ef23e1c4a58f98924752fc3ba97d510de22c49e2859912463dcc7bd87c90ec63e0c387894b1efe51dc7b6492380ca52fc3ba86cd1ef2248ca16918d1f4e3f344a58fcab0f71f147b29879902a1fa2c3bc6f70df23cd2c3acf3530ae3cc2c35c7c90f8e08a424986ef0d8a1bc4387986b0eea61c62928f3eb0d7))))) (q (q (q (ReplayFast.packedGroup 6 0x319a351c4f500d20254763806b1e6a019c73f80930c62107421183971ea607543514397843a0f34148839707822b7462480eb199d14c627a81a506ba01a4035853109a6133c36483cd10821ecc20a84231d961a947614841882a108c79c8f310d4b074435247b3872e0a449c346c9882a108c35181d503a23d44352d43107191a8e04a84cb0c5218dc3e188412b161214351453189ea1074033863100d201ac04a8427084618dc18a85311dfe1c2438383cb0ba61074318821d1dca39bc7828bbd1d6d16067678f3d083a108c4fc8f588a63107421384f500ce01ac18a801701261f243e382290d8a092c96c832089eb132c04997f4812b132c04a86a50a61025604a826f0b023dc4137809309ea3b9a2c0c0950996137c36482a50b011c7e03c96ba8b03125404987c90c7610a4318862904521c7c377978f30fe562c136933906ba1c442af87b30ee63e8c7e385811f861ddc3c8890d0ed650bc2618ed48f67351c3b78f428e3f1c7c798807927951c7e12b8dae8d93025424a84cb0f9218ec21486310c5208a4363871f0d9209b499c8d470f663db4c328f7312963e0a3d9c093083a108cbc7958b146e0dfc2c083c31eaa40747d34531812a385c13cc0930a623b9a04ac7b309ba08a413c826d099613643528e0f0f8e1f2424a86c50e2218c4314863b08524ce47188e1f0126107421184c31c060f2c1d18e291c1e109c20e8317051a0252352c0932fed09e63d984d909ba132c37686e90d4e1b3424583932a8e014403b807900da380c7078e1f1c4a38b46fe86f9133a38a439a83070d4a09e471846a584461ddc1d186a510e2098a47ac1270d491ece77f826f84521b8c7094095860632ca049c093012a0ab4114871904da1ba477f87c90eea1dcc3b18fbc8127024c77a426d8f921f1c24a98248127024c703826d012a0ab477f426d812a09fc3e487c70dee135c3d984930dde4eec136944130f509b647a80950f6661fc137826d04fe135c37b8901273a38042cc8907103a01644b180270a4e390a4b1c091011e06940d981ad0222149c71d93591c7d23d604a87b3055214943ba8f5a8f67135c13f87b3005a23d4c2b47b38f663dec37680950f8e1dd47b987731eee22c6b8996e08f673bbc13f87b309ae56da2dbc7c70b6d1ece26b86f712c516de38b87b88a3f0124ac642798f8e09e204ac0951dc90bc63e3972a812b024c04a8e0684f31c542db87b8812b02546b687b304f21dac4808a3309ae09fc3ba886f103a015ca5887c90f8a147c7d08e5f05e23efa28fc7b304f209fc51984d700ae02543b9877510de2074a5888b1278a166460e8e4b0f7a1c3c1f3986d0a3e396a725c7c90f8a463473182f185e25d6a60ec7c90ec611fc7e34a3384f21dac48087b3012a09fc7258a331ada6194ad984df09ba1dcc60e4c6b8d9a1374a314a338f8e1f146358525146613943ba8f8c9467109c20a86290c6e562c293859105f228ca725c7b31c9613e429287751f1a2674c364e4b812a35b413c876b120221a498587b30df2392c26584ed2b6e3da2725d86504fe392c26e87229c973da46d7c99d30e909e602b87b3012a09fc13c84cb09ba135c6d783f11c920bfc3b48e749b5f50f46d78f69133a3dda6d7ced30a63109c20a8530946f1b24365986e84f302543e387c518d61ecc51b8daf1d12015c13f87b3146e241c40e94b1120250f478d8e4905fe3ddc73d8e4b01723a44a178ec300de09e4a378f6884f31f2413c4e919eee1f24a238f7e9d131ecc51b8daf1cd756e44814dafb0ca09fcad94d6d8f8e1f14635c37f2d9128de13f8057287a61fc3d98095056e1dd451b870f30d528de3ba8057287a61fcc35871130fe392417f87690e3528ce1be8ed2933b1f24213841d0e22245eadd93948f67025415b8efe8a63149c4ce44f589ea149c72a44f5884e1054062899c88ff1f1c3dc87bb0b320e5471a4095812a024c16240959ada36bc3d98093082a18c420e84230c6e08a43718e13012a1c243928707078613d448b85c9124611fc2988a331762367c1eb8db494671f1c20a87c5084617d40e39598922f248c6cf8dd70f623f32298d2871b6913d6211841d078608a43718e1309ea562c2988c6b1f2d14c626a8923084e10542118fab28a616042928527071a0be476944f59246245c7cc409584521b8c7098d6d1b5e1ecc04987c90f8e1074211987f0d8a14c47b48f35005a025427a8a33078628dc7cb4a338f8e3a6a04ac27f0f8e02543dc87bb0b76062c7358f86841f19dc10740959e6a107421183c31f2e02541cc886f1466207498b85051f0d14c629884d11d123a44211841d078628dc4918f4e9d2309fc7a597131f8e1d6cc334e898a62134413f87c70f721eec2cc85bb03160e5471a8f391cd706e44ca4e35a89a4f12298c27f0f8e3cc43828e351efe1ee43dd85990b760e5427a94550a62380271ace351e6135b66b68daf0f66024c1148e230dc639acc3f8e889cd7383c213841d08461c2438383c31c620c5c7358e289d13384c70d8e0f0f921f1c3628e891c623a4427a8e9b8b761ee2748c70500ca09fc3e387b929de1eea744ce0f1c6b107421187ab07320f0c51f4e138f921f1c24a97b49b5f248c7b24d6d81261c741624d47b0e23cc26a1c7c91e8930767c38f6d1f461c44c3f4a5b89ba56423d9c423083a0f0404984270c62) (ReplayFast.packedGroup 6 0xfc3ab80950126109c318841d30b657340548f351cfe0c7c03483071aa22c1410e80eb18d110a61818e4884db000c1368f691f1a024c3518e1b096e0b6446d8e4f006610a47c580950f8a561445088271e4a39fcbf885490fd23e62351c09311b6393c01984291f1602543e481110ee63e4471b8f352b0a227cc2544298126236c72786e9012a1f243e382290d92386c08884291e6a1c34362971312d21d6c7c8442982221f2414580573096205c3b5943d1e923e42136c09501261f243e38229092a09bc2148f711f5a236c3748e5504da1b140198f3d0de21c447d883030bd6388c27897f68bd70a2c08880572ad910a63e48f4508511606999899c8a6350ec97d9388885308a421484c304da1ba499984f10bd5130e1468ee4885361d404a8229085261b4374826d29f110a6480876b12064c2c24a809501261f2431d84290c6218a411487731f7a236c3748e5b04da4ce40198f431f8e50bc76a84c31f46226ca1d87b282f300cc25040038d4617542c088410dee000c35185d50a6212c404a80930f8e18a43e2863704521634c3287a71ef61c8c4808905273a2214a5b8ec30d4a159475081790a1a385c47994691c020d741be8f7f0b32176c7a8896307c21a9ca0d46a59ef6175431b86290b1a025404984150846337c286803f02f23a84a9186a51ea11e9e42080030d460ea437b80950f4e15842b18e2d1d6205e49c48ed912024e74a5b47a78d46175431b86290b1a000c0498cea8d4b0e341b28cc680071a8c2ea85310962025404987c70f8a000c28686a51ee2388c02c88710dda5674b918eab0f4e2ebc0da856306fe077446a8f591f6e0a3c9988f3c90e314c43528f7100061a8c2ea84b10a1a025431486370b1a37547d946a580061a941528e168d4b14c435185d50006024c3e387c52de21a94376959d06fe5c8c3d346a58d46175431b86290b1a14c400184b10a1a02546ea82a51c5917ae1528e2480071a8c2ea85810a62000c77f417980d2024c0e180fe80071a8c2ea86370c52163401f809501261bdcc3280031ef605e4a5b8ed92a46000c2f54179812a22ac9858f6f1d6205e42f5c2a31ec105e6049887080071a8c2ea86370c5216342588631000617ac0b0859d0b9605e435180950dee0a347968f310ac227e22f5c0030bd60a341518f2c8bd717ac1468ebc8bd700fc049952280c7166c7a540038d461bdc2ea86370c52163404a80930006018ca5b88af11c217ac2b085651efe3a843bb9855072a0e6cb6b8f510d4e1f0a2f5c59d0c6212c42ea86370b9237aa031c63109621a8c2ea86370c52163400185c9007e024c03195231dba166c0bcc7c51bea37ac3c785610aca36341be8ea080c71a8c2ea86370c52163400182a30c6212c42ea86370b923d8c3528f5080071bdc3518095012653549988003296e17aa001c0930e2e5b5c1ca8637096218c435185d52662172ca6a87ab012a1f1445588af261620fc46c8a3300c628dc2b0943b000605e251bc2a31ea128ce049933129aa17ae1518ebe82f316742f58ded02f21914c2349f9836254924f2c3950b3232c229bc5371119277e02c8029036602424b1d39d0ed61f243e389df0d8a1c5c3878f311eee4f1c3b08f40921b1f1c1dbc717076e1eea479cce519be1e3c6624871807e0df40e7978702b516063768580908314c477f46a38d4613d477d46a38d4614c47dd8fc91f0621043ba8fc090831b3404a80930f921f1446d975b1cca0b6401984a1113a22843b588271e4a3a342bf87691e9e0bfcbea46a38ee61a8a3e1c0492afd1a8e2988f9d09ea3eea298c5310a0a1a8c37184b1012a024c3e487c70c62107431484230c6e08a43e187ab0b9216042c688711eda3e944208ea72b023d541508cef13ca1ec43628cd70e1a0f0a420c5671e6622749ce88f31d96210467548718a6214143e186a30c6212c431b87ab0b920254049859b28d222ac457930b11b224344388f3729363d44ac08ea090e3024c35187c30c6212c429885050c6e1eac2e486e30b02166c486946911564c2c04a8f7b1ec221c4ac085631d6124361508cee90e300b424f484185160a8479c936d1ea91f0e29885050d461b8c04a80930b02210401687c3290246347d38fcb11b63cdc7318be1114e04447a5881f3095210625887c70c6218dc7bf870924ea210479847c38dc6024ca4087c290830a2c23f47c38e8214c428286370c521b8c2c0858d0d4608a47d38fcb0ac2210438387710f8521063e487c714f61b122c0c0930f8e1f14ace85808f8702540498f771f463ef47e3802d0da651a4455930b28763dbc3d9cfc32b3a3aba351c6a30d93142429846a38dc612c404986310c5218dc70b86a31c5a1cc439585050e12163470f85c91c621a962b0859b1bd51a8e37180930f8e1f14ace95670b035c8c3cf4095812a132c298c0930e6113d634c83978f8a1fa204aceff012a0e5c77a84d71c0d0e5e04a84cb012600fc27a85312f4e5e3c2c08f8b0f8602b403580691d8e3cd40338e7f0c62107421181d5072e3d4a2c0c0930a625e3c01f97a709ea019c034806b099602b4777841d084e0c5426784cd1d0a3cf47ce830103aa1602298c4cb012602b420e84f500ce18c4034821d00d6005c04a87c9084e1f1c21182290a6239fc79a8ec70d463e2c37186c5062a1c2418083cb1f2e0e8c6a28b0101d6)) (q (ReplayFast.packedGroup 6 0x10fc4cf496992a225a44bd4a1383a2105420e87c52ded271e232876101da57e24b4c645087e1fde40587ce83a319440e88edb0e821f143fb868f1cbd14f629e89c7142603a44b44a3f947e1ec45424e7b8c92153c096892a9ceb0fb4a6e4e6f88c24dda735c44525b53996ba696529cc7281c3a38a929ca706943568495001e45d48c4900d2562095472991349cbf03e44b34e5b9dae16148df4e55ada603e2727d80111d9392e23393749c8738b43444e3f8006109c20a82f49c7705a48864e378866614a4d3c6470c86269a718d37908ed283e4bd969b141d38b6333866b138d214e09688529c3f195c2ca4e1b87ca12024cac9950bbe2a12596c0031659385e3d990d69c070fc40574dfd88aa080a667c443199d37b6227838c8933124c24c879d0cb216526eac4d1200536be38182629adb19f4bf14d478cb2163a6a1c7c503ce19844b34ce5a58a07d2667c34f07ca0e32663c4352d5532ee1a783e508d20f02659d3070d1532c6232937498d34c2c7ab4c49adca3fea5f4d3730d0507460e88a92958f1ad4356872a818f031c54947f78a921fda53dc7d9220d298633c85ca8fef1fdc5304a7588da5692533c4452be925be23593a68fef25bc53384d30fee132c35a86ad09261ca48ae4a6789261fdc24a91588fef25bc26684d9092a1fdc8b54a598daa6172512c2e31c4d27862399694931f188c939496f92de1fdc8bb496f931e124c4b7498f892a45a24b7c4cf22b524fe170907e923b2b1c26a84df09b64802487c4cd09a640aa3acc039121d1b2629692f68d87136481943a192f61d1c4a84365a2b645a4268900085bf19ac22f97f2818f031c4d841d18a92074406382df0d761ad41d0836514b21d8cb8443a18a92074452c86bb0d6a1d8c3ad8f0485bf079c4d841d1892a124c16f40c7892a124c06381d105bf331c36182df18920e82361c4951dea133c3fb8efe85bf0b7c1b2c49709321a4c34b863e85bf331c24a9175099a31248c041d1818e132c35a86ad092a005c00784930fee32ec3618eef22b2457426b84d31ffa456c5f481d10d1623b4423927f2e1a4aac0178759034a07540e5914b2206247489c8365165a5b5c89383950d920b7a1b2c4930d8612548ac80c70fee457426981d10d1623b4423970d09ae3ff48ad84cb17d249fc7a692ab0f0e1d640ea914b0396440c48e913906ca048c1558a4d071e0b944f84759802e003c05341d192de1b0c249849522b2031c3fb915d09a6456c26b8ffd03de1f2c1ae81d121a604a43ac898f03aa452a0e8c021001e07440aa475986ba1ab435f849306ca1e848b146c3818e1fdc26580170d86134426684cf22ee400c49f91510eb2031472e9491108e213486c88ed125e1a2c955836512dd1d6606386c3099e1fdc26584cd22ee1344801893f22a2005c0079069006652449cb80a721b244240d2811513c223b4345896f06ba5f343ac8a7493c331a4bd1931124fe31a495586d7094924fe00b800f03aa029a361c0c7092a1fdc8b584d922d23bd42498cbb0f961ab424b86bf0d861e1c3cf85750cc64c1454546c3818e12543fb916b09b22a2c34588ed108e31a472e8a7b018a1b0a402d29b2aed1fde26586b50d5a1ca23acc7cb0d5a1afc3d086c3892e124c24c86570b2a14d40918741096b32c4b86448987d260320bcc225044e1ffa063c0c715161524530412781d63d9a073c4730431031e3268a1b0d86122424988eb11da4c4c423927f18d25c3472e92ab1e9a048c06281790f0e1d0444e88a71b7224fc4b68a6727da1d0c063866713fe039c3c48a2505f60d144f040e78dae20143fb81270eb2039c25a85468d871b0c6638be99516193472e884711da286e65986888d8725d40648be9198e2a2c32687cb0d861aec35a86ad0d7e124c3f98a6f140e49dc47697832992286c3b380ed0ebe42c2663cbe909261a4c34b8eef1dda259a462c849118a15aa662c4430905289e22e847692df25bc68d8a269967199c5374cb1a5ce3d32634c84724fe5c342b392aa98cf1e1c09195a298931a6478986990d1e1a5478a8966983b57647a64be98926459a5dec56709492ede26e8e6a90bb1b5442e43b1806e1b6c14a96d909490eb61d883ac8e731cdc39c831a975f0e64181825c960b04b40948be895bb331c5f1812b16c928de035949c8217042c045499d80aa2672519c76b273a53b4a5e49f980b200ac9aa499d805606b414d809092c719ec34d48f3a002043c84a48d58f3a5832457c43f0e8e19143e748a1888e3b0244fd607176d21c637287d327e5210602092a082f31b4c0bc48278e42314a3ecc7d9220a167c8b947d98b3a166c88547b38f66434c2b090dc8f6715942b191628f4f02bc23e84490fd11b2614c829522a11a9632987d88d4723b493b4279902a1a6a001c2790005108e22092c71e9909be7c88fc70b363e8a136c6810fd102563e194a6812707540554003800609b4352809501263e2c71187710d91024e04986e304de386c28495e30d463e4204ac6a504da000c04a80930f4e3da47c5848b0da61b8c21195811ada3a947c98f33113a1cac37887070e121c347c88f971e6a1cd43bb82230fed108e0018093083a108c7a987b30e121c347cb8f3507860a3c80e47b3800609b43e487710ec63e423d3c26f0d4a350c7d8877104d91b2627893b71e091a963ba826c8d47) (q (ReplayFast.packedGroup 6 0x39726a1c67928492ebe37d8289175d003e00792849143003c4504d23801e55ca5e4c00f305d2ea6007919c974f003ca8d4b05801e565a56ec00f2ea106060078180959f003c9e44ac7801e554a552c00f2a311cf6007873c9527003caaf4a8b801e3b0253fc00f1cd10656007819494df003c992479b801e1e6a534c00f264d294e00793d2947f003c9dd4a13801e4dea0afc00f02bd1b1600786c48047003c0114a0f8df2015c367829b0056283ca5e8a1301220f4ca9095b294271b3ca244a0f8df21b3c14d93b093ff1fa405046a18d961a84a5f492b809254b2491c9231ffe13347fe492389b613548ac47f78c8a19a43fb49158c9224aa486c92510574a5cafe476d822e070c01e8e148e1f0f3cbcc42f18c6218dc17889148b6b1f1c31487c50c6e1e843d186eb0b1d16063d193f10b1d018e78a80631245130e36e875488ff01ac159949e84c31c3415996d680c709840318efe85fb015c415426184c21604a8542619e2a098427a876c84c30bf423f8ef51dca1eac17e84c31e2a1f1c3e2806519c61c3c3d882611b3e1b1c2da83e70f411c3e31886371bae13d42e4447f89863c3c7728ef508fe1dcc3878f0485fb0bf47038f152666243426f84d709ea3e1a486cf1505fa27fc48684f500063b847878ef51df61b3ca34943f2db527fe0018299054a382a17ec90d00060abc51b89ff015a07547708f0f1df63a5c77782990dea0bf2503c6990c1927fe157806b2a51245e0018e0b05c6389218fd3330581068618180270bd5018e03182b10e61018e78a87c9084e1074031870b122e13d4ab281a10e621ca415d86dd13fe0c7c50384db1f461dc47cf4a079eee1dc47b9431f883a109c18f8ee51e0a0c0c6a949ff9c521dc471249178e16245a031cf1509ea018a137c281052e383a031c7c91e923c544ff8ef50e620aec3e28631082a109c3e48003140e09bc20e83170c6e17241e687eb1426286caeb83f107ee018a137c003084e105417a86370c6217247148fa304de283c26a8d2294371d6c3ae8d5680c712cc50d830300c63ce250dcb871a8a5f1469e4a138eba1d6c6a84a0f80063ca41718fbc940f1b743aa852d05e527fe3188637048e27fc1dc84f50b9527fe3e389fb8e121ee24f8c03d00d2070c05349eb8866191c83081f68b1b154c2f8858c93cf003c17c82f501724cea4ebc04d1dce550c56749d196de33241ed8cdc936b2c1456e49b18a662f243ee4983974e260a4ccc00f154a013a4c5c00b2839260e6e08dc70bb62ea24bfc97f20060a2c89f497f854a0a347fc4975abfa4a649be496d87d2552a4b4c5a322d1259e42292972efd1a0e238818307d255c229bc66f0a9e190c34188eb252e23243f087df0b4a102429b495988b64c6a007c00f14a60d1c4ba49558ea65dd24a8c7f1090d25163238e8b26f21ad2364c42f07b611da35fc6690d772fa47d746b58866289a24bc29b1c71124e3b9918883a31a043f840c788ce39f42ef9686801f003c93d81d1151619a424b8493018e26c432e87530c8e14d43448a6f018a23b43ad884726ee100c0fb46ad8c8e126229ec6691f5d12662329850892b11ac9784199888a598a010c16705bd003e00789b103a22a2c29e800f0d5a1254323819911da211cb54802112b2254421e81f52e32048c24c896c80430744545853d001e1ab4323819911da211c4759297092a59ecb5489f10c8e00844fd89ff2c3e126420195f68d5b260c4bf89452d1e262a24ac00f018d0e86201961e8333074450d8a8a80435c64201843d2c3e27ea00bc43d2e31003e22380210cc20e843ee800f2b7e074400b846907ca1e9a00bc0210cc20e8422387dd1a86074429e801713ae06621d0c6c90041005e54580170baa1a2c475929d14de25d409389d0804307440108a0703a22a2c0078a7f1c8623b493f88af152500863f49086803b119c73e40178d6a1afc3dd8020801f005c29e800f003a0294223865b24e6048c980852d1e4e079c56383a10fba1614b6f89b487432b1c00b853d001e029435682551426259c33181d11516255400b800f014a198c545849509260f342a589e70a1a17544cc868b11de210c0e086bb01060e844b449e78d5a1afc3d085052f01007622389e7210e57b400e49e7888e196c93993010a5a079c509896703a2279c3f449999306613c4cc49e78fba161429e81d10332265623483eb0f4d24868bd9169212a248489e419995161ad435f87bb004219f44ca8a3f22fd008624a8021002e06642e7867e93af111c33e936b24e526d60e8854a934f0a9c14e901a92f7466c14a82990502472a29ec1d10a7a2a2c4d889750cd2191c34488ed108e5a6c503453d83a21ad4356853d0e56111c4d387e9015e197c93981cf1ca52556a0386bb93ae613c4f3453d92aa269c223897b07ee07443f49711003b1ad435d86bf0d5a0074b898495232645d429e90a0934f393422392f70cc20c7429695bf0fb925564bd89b503a22a2c22b8e2d134e61444aa49b587ee11f422480c6934f26c4334868911d623b494b88472d363ebc4f5497b9cbe0fdc23595af2ef2074454586bb0d5a125c3aa8a6914d6269c4da88ed1cc625ea4dac1d11516269c344497b908e49fc4bd8a0f1369397e22496629c5b191c4d84a6983a22a2c33386651c5a3b245344a8583aa07242e7499faf6654524bdc7cf1e9a) (ReplayFast.packedGroup 6 0x250e116822908a31144b5843059ece0c14b294941806238ac9cc4923869a04ba3b2d7e10ec91ebe140829923ad1af64b886bd068e293a360c6692d151af635e87c5002a11ac7a146bd8d821ebc35e4765a11a0c0c84d46bd8d822e6c22487c50d7a1adc11592d30eca5b2c50b4815868e0ccc50847af88ae2734b5e8a168da33cf44a746c183d21f144c24521839a0ffa117c1c903aa17320b9c9ad0a422a3c491817308ea1b4420687ae82e72a3c1178173135a1abc006801f0d822052491ca8f045e05cc4d686af001a007c3608923102b1e840aa883113da2052491ca8f0a42248c4d64521935a05cc11783cd08ea264476f845d13c629da211c787136508be0b989ad0d6e1b042fc852112820fa4117864f0aa6052c2c787bb0bf23cc46a1422f94ee1abc360879f02e614844d6894107d2250c1e684330c9611dc44a884703ea048c117842314160cec4bb44238d5e1b043cf89ad02e614844a084330c960f341f4894308ee225442381f5024608bcc1385f9045227a4211856514060b9c895494388ae5a544de49418d5e1b043d0894112862a3a4a0c5f90cf2193c2c68831038a3cc4b0945218d5e1b044a087a102e626b454785212b46048c418894394ee5f345144521935a05cc4a08a8f0d5e1b043d08679045227b432785530b1a20c4091970d109a24bc7a687411286280c17b91ff082610542904943867625c24a0c22b1a8a112c35b86af0452572c395833d13a9248e22586d091eb0d1c4a1481592fa568a117c22f045252623dcc3e71db11ebe115822d102a0da418b46d1845e08a41c5c38b18ce0e2210fc1232f2505ce4d684330d6e087c36087b9147611744a08a8f150219bc49181731322278c73f86b5084627a444986d1252e1f8cb1a87350f5e1eb4a2f41738cde2a3c326894108ba10cc10f9607139a5b0475f842313d23394c13889302c205cc368929d252e37341068eb92ca628a405987af0f5a1cd447a4923951e08ac11783cd078e0f0c0b08923081a11c46a289cd145235e41054d45845e08a46a24a3b935a08a45478a8114763a643d8893512e23cb442393f914053b7e3f595e49bfb5c2c8cc4dcd845608bc11483e92e0610346a2c38902965bba516cee520d6288e17282e320c527d6335937e93d34acc23b49e388665c74b8d49bd88b611644de49b3824620c24d2d297134319a43f141f1819207c24c6c5e51a8925f64d0897d131926864d089a51445257e3308dfc929f257c1a3833d129d257e4af833f13e9205640a89e9067a284240ac327066227d200ac01508d620544f4833f12a520561938333129d130e33595b080370c1418190a8802b00543e2841509061fa400a84150906005403184cb1029005600d822d045e112400a842a8037130c78e8a2d14063b7c2218447003637344c887471365006e78e8a2d1dbe111c2218dcd1406130c35b86af04561b0411481d507ee1e8400d89e313da164c9e7939a80371abc36087a1001a08a400d80e11e913b7e50184c3045a08bc215822905c63b7a6e6c00d003e073c0aa4a2d945a280a4eac22b04522752516c47d1b9a08a4115897b04fe1adc357872a936708a45168f47136537362618443088e278c3608dcd2f1a26b4514800d0452006c0708f4912e2032477a4f4985ca0b8c83b4f1d89863c747a44f4782523d1a7a4c22914060b8c89a4f4785c6434278ec4c3045a08bc7a3842b04523c7476f4f4788f63d1c114822b189127b654789ed14513d1e23d97bf13c5130e07c92d309861adc13f86af045208ac395939a93db1e3c53b44c393c6111c22189ed001a006c6e680e1098527b62238443001a007c23d93d114521abc36087a104525012261c6bd09861b04114906b22a644bc772978d13da0d8c8c54015801a005400d81e701c2013a7a1c22d045e11148ff981108553cf63a9845323fd2616236844925a525f64c2813112f9269609489a4924708ac00a801f045e066cb9d819e86cb248c1b24f39a2465d2489f828522593cd62cd9174984f211c93f97a3184e4492526ca4d2f353cc635b801526ad3cb63379635149a24d24d0c12b025a2682794c4392a1d0e962e485cb0f5605841d24f1d85c6280a77fc1e70f8a11549694ef5a0c60d8c83241b786c24e2c0db935c9ddf1fc49864ee585ca0b848974ee18f3a550276ec70b29653b6613293609c9f100c7274ed5863622c418a4ecfaf0623b2765c7530fd13b1e487902693ab0afc4bd89d49d87539cb864ec188da596275fcf1d04153af615596d69d6f052c4184eb3869e0fa41c64eb18ea650ca757c64911113aae239942a9d4f19b425985469d4b17743454ea182d2177cb3e4e9d824e4ca493b4e9b8bbe1a1a74bc4470caa573c74292729d234a04b7f8a8a9d1b19946a24e8b8ab6063c2e64e898bbe3a0a742c9271c1e3c0a405c6690c86202c79d456d8bae153c34294c50ad933962198ce50d6939fe22e842f0c9a543a734c5072019398e30e85a69cbf211c93f970d257a1f32729d29d26f9390e94a937c9c7311747394e2d80560a1402b93b529790bbe17582ef085538a604f809900453856145943c81a30b940684e0f8172010c0074e0789b6561a6e3d281081a08026e0c6530cf6115493995cf2d4e50ac10c80b9001d290e0298a429aa301cc9a0410b80a6009c0854d458c861a1a4eed70d13ba)))) (q (q (ReplayFast.packedGroup 6 0x1f0a148c27f006a012c153829d0522402c8999147142e1bbcac5814b04a517ae999914689ff12148aa409384fe0a8c04942fd82060844c0b42358eea461a118d33322e504963ba918c8213149c8374035806a461c068c77530e500d686f8035213e03448b984e91b46402c014810f2afa451c05b828b22660134489958b00ee157c88581a7022a4d447ca915510320adc41c94c32f4d034601a909f21be149c837802f0117022c8a3852720de02cc08684fb0dc214948c680d11052218c3b891912bc609fc15682392265022e293906f09f61b843828525231a0b94435827f2bc61dc48c84035a1be00d4037806700e601c4885900b22e6451c05b9133005204540d38051000e0a2c092917f09fe562c2af810922aa0adc39797a70e0e0d748c881332ade50f201ad0df1e1a00d489989bd228e022c15c82b720164554084c0290462149c837811102120bf2045c08b22fe08d42f548e98ee2463211ac7070e5d024e04991548117244c8b980352266022c8058f0d137a451c14590df036a00a402b85d50dc23c3c09292af09aa442c2cc8091102e1dac4c88f4128aa464417f83952942084410984fb2bc60adc291851903c22132045c04d0572140cae64035a1be02dc8a385272aca13ec837917311d245fc01a900b05660104ae6403585c200d414b8111036a01649c8808b232a20649a682351a7e4552474c2e1006a51ec805829702220164ab182b122aa32dc118c1b9036645fca2990de82db0b8c8c640b782da402c05b917304624594368cda30da108c6118909f02da402c05b91732aca1b464a1918709ef1dcc8c84231807205b4805823120de017405b91730502250c8c8943d10d24d3447442318db60a04170810d016625020b6c0b722e600ac118916509ee461c38586d109b645fc9a395652216427c4cd810f02da41ba368c4f7230e08c48b286db0056015c05b91730da241bc4cd8a2289ef08c48b280b722e61dd44f28773231a0bfc27b91908463015c05b9173050208c48c38bbd287a3c6c8c8909f09ca56ea5dec02b10d24d3471e8a5915eb41bc299918c946755948b94a23aaca427a4cdc0b722e60a044cd88e994b223a24f2c05705021374724876b19a5266e18080571e1a3c3c42d88630ed6207412f8a430de2132c26d917f0a3a130429585b282db00e41808281243a02cc0b6885a846302dc8b99565213e0a046d18527201641bc01582e104620bf6b67919084631bfc43540b7816e08c417e900b09a24594b6785eba3221dc4c3942fd8462132c05b870500ca0a0417e916500721b6c266917f282245542f58869269a555c52c906f11d314b48c645eb84be3dacaa882ff213e442c03394cb272d0bf605b86e10462132c03282810a4a149c8c6906f0472216c3b5943d27264642118c0b70e0a0194140823105fa402c28485eb22ca1494293918d05ee41bc511823915ea216c3b5833304bd17ae05b82fd20161424258828111d227948aa82bb039202b217ec0b70e0a0194015899b20de1b4408885eb0daa0bf417f918d1bf646424cdc2810a4e45944cd889d1ead266e38280650ed650f412f919105fe1da205bd18713360a0405b8775231a14944ec91649337461c38282810462095c26584d7099e134c805916522fe02dc020899b1c7a019c42d909f0ed63daa05bd18720de02dc267852722c902de83786cf0e0a01941408f0b177a402c0158cd30ed623f4724909f05fe02e4081806f221628cc05b809099a700ac367881710b6023c19f9398977b1b3c14094f717371dacaac8f1b213d27964f290df1c3254d442d886322fe4e749a793c519ea16642af81cb0c15279638280650eda21a445594bd13ca4f12474d173050223a415d941122fe173c3ec8ce091d3442c140915511d231a443442fd85fa4ee44c84a93836a06bc86f8e0f22152a3e22a981a95030fb43de4a77895e293629185190ae618fa51dc37f2a9928de26d94ac9453002c003819e942f00fcaae4095890a0ad404a4a11ad524c1c7444a0b91d61a221a4c06106910bbe00182ee940717d4770492b800624aa4f6c1e9256d27a601b8bbc921f135448749d580ae52c24e6c3d32f8926f600195829367000c7ef49ad800654b24c8c0571c2926162f88d4292fb19f474549779dfe37022c6c64f0b1911fe285847e91ab113c46a4971855e28da28fc1c50a3d257632e983292a71b7c9f9423d86ce08f2104c6770411109e20c8426929f000ca9d49498e9651424a1c4f1276d24be0018f1891eb000c70540b7850202da426d6ff2a610d261488348902b095c669436f80060dba368c031275d1af60019464884f109c54946b795d21abe47c8ce888a3567417b43698c8a33ca116ce310d0d05ce72988ea801b280c00686bd02e5006e00d90c9060247720b9c445045a08a417980df151e08b4114844505e603148ff8741183a26b2006c00d149e0cc440a8952803f1f146c8400d801a293c501822b06d21252006ca030d5e11d43688451045a08a44a7864d001a1d047a6892d1022397406282f3089628a47be88f4801b08b40f7847502e6003400f822905ee4a24062815514523974426892f25561e1c3f9940488a308b4114845113591abe501834308ea08a44a186d1135a10cc4a786af079a29341a3894907de2572357c6b70d5e08ac11483472b9625224a7c34712ed) (q (ReplayFast.packedGroup 6 0x218c40e81f9213e28cc26889de804f02ac899803500aa402c0009165004e437c0878297213e55948b984d100b2125c72391551a7e4652055c03500aa402c7868111021e41bc84f804500e226b2045c29b1c3100d60558055201600048b2802721be00dc068909f00a600d4453881f03f2023414b84d109b644cc8b992d522fd00d605580552016009c386808b231a1cb401a850522aa07841508a9881170154805802721be1c3400091650da656b48bf8505011503460558055201600048b2802721be00dcab2917309a20164046881926163ccc8ca86df17c102ae02a900b004e437c0d981a722aa4db48854055804e437c3868f0d129e44cc02a906f0156427c284872d231a0b9c0009165006e3c944148863284e08f48ca40ab8e1a15fc8c885090e5a23a2045d42713d2465202ac06b0a124dba013c0270e1a00048b280552016022c28284ef22fe45cc3ec805926da45541508a37232a1b7c395408b8116559c8bf408b80aa402c0009165004e1664263917309a21c34396918d04563c343ec936d00ea4554495808b054206e4899909f2d9a02aa02ac0270b3211fc284839d22fe22043ec4027804e0154805850912e10156000916526da442c01a88a311b2559c69f917f232a136c0d785610bdd00d600091652ace34fc8bf8f372329009e02a909f006a009c805808ba2aa0a84118870d0e5a4634000916509a200b45218819102e4d349ce8a25292a44ccab4919080ab00d4013900b22aa1c3400091651e1a01c42bf892b23220a8489995650e5a45cc8c684d100b21bf4512939f097100d601a84ef22e500d6013900b00b2132c00091651e1a00d4038857f1256464489986fd097231a44554035a13e009c80584cb22aa14148bf800122ca00b408782a11c0e206440b930b273a391470040278a1200f48d240018002402c0689187004e51ec8a34027804e00d4068918728a645fc000900b0a06015444087d90b9e442c05b91332b024554144881480ab03448c38001201600c615c85c4804f0004368900a800300c48c3808b221600048b980771225000601a8031230e0154899958122aa3c34025808b221626cc8a3828f022e514c8bf81b904523c3c26a8001213e01bc707800f20de030401395bd255e205c2cc876b28aa0e540d182130b1213ecac5400180aa44cc01891871e1a00d4025808b221626cc8a3945322fe1354ac09155051e06e447e810f000221ba045c0350062461ca29917f00aa44ccac09155037201f40b081df011645cc2e787d910be451c15682a116d5022e01a8031230e514c02a91332b0201f40b081df22fe45540dc86e1009613a4489957d0b1612bc0099147232a157c147869f06ba3b4c93d815480ab00c48c3805522e655f43974055852e00d4018918728a645fc26a8059005602dc8a38055221606bc0488819102e4d349ce94b70dfa4644084808b213d04261898dfb14b2463202ac0b7228e00d4018918728a645fc9b6915500aa465427d858a80ab1b64015930906c60a6cad340318062132c01a84f90a4e14948bf906f231a0154899829f2d9a06940d782372215015602a8291228d015601884cb006a1be414980550212206440b934d273a129c27c84e50a4e14948bf917320de4634a5b82392216147c8994237822e012c25385270a4624a49c141098062132c4ea810880ab00c42659155054e1c7403e80350a4e41bc02a9147058a1be450789d522662074ace823680ab00c4265805522e60164853913305230a9402a917300b21bdc01884cb006a3c3437787732322149c837802702221dd4047918d103a22c448394bf232a3e043be82ef06221da211bc90702db52fc8ca40ab9c1e41ba02ac4e5006300d4025858b232a1b2c1488055069200c480580ab226600acabb934d120605b4b13918d0ede464411b93fb22e61a8603c935a846f137c26b917f0e3e45ca0b6c0ab2266015401a858b232a0a44018900b005655dc9a6890310c224441b1855f0b061a8426f917e815700c48058349045600d42c5919500aa0a44365804b2b16157c2c1933322fe45cc26f81b90dee54944998bb12216009c09c814b00ea41bc01180d71da500c61a48035009601ac01891330dde562c1558253029602aa018c7c322fe0d2402a8291006a162c8ca86cb107200d42c5919506c655dc11b803120de14cc0b64839a69a240c48482308f8700d402587c28693451c01a83490b06562c2e2c0b722650d268bf834909be134c80591730a4a250c8c6876f23210d2602a871d006a162c8a386f9232a0a44365804b1e1a3c3ca5f834914ba2404885876b022e20e480580690386008c433886b22e63c6c84f85171aa217142c44839879a338c03e82c480ab0a4401a858b232a1b2c8aa8055226608a4ac587050abe160c15a82a922fe402c8a384df2b661dcc4808905120e46443b588d9103a3c6c4ea909f20de56ec7078a930fb217ba02ad155006a012c05b914700aa1f0e2c19627024901563e182af201600ac41c803522fe266c8858055035e429c42e8af4933708ac02581171e56071403a83b5033e008c33e886b0af64ccc2e4486b80963ed49c148398f861cbc157886b20151f0e3e1900b016e451c41c886b89ae08c241cc29119c51f0e01a89710e5f02dc8a34291806a09fc14891550e0a44cc14f8287201625c48a347058dde) (ReplayFast.packedGroup 6 0x15c2369c3a31c591b4612f821c8d9b5dd43ce94f0851f47dc827828f23ad1b1647389d0860b4a7494b83048d3f0d3c6f6469d8a324fdc9af4619897218544e345ef891e124444445eb888232922e2c74903f115fe2f28f3b122a24b430c8891131914c621a944f2d45147e28f83d307ae35ea28fcb93079e2eaa27fc6530fb913ee6c78def0f1e37da27bc67b050a08620dcc039037113ce2348e9f2cee099420f87ab2fa20c5a274c84b0d1112e623284b78ec24dda251cead0bca32ca250c59f0b36443a24bc34d25e912168b7859b22f511fe32286888853443c889859b22210ea6180805d04b50b5e3bb82d6801b0034707439d801a38a21b7c00d1d090d8e0068e908693003474b4311801a279a007c00d001d0bf600688a085df003469142eb801a384a156c00d17910a460068ba8850f00345824285801a2b720c0c00d030109ee0068ace84bf00345634243801a2a2a11ec00d1bf106560068194846f00345374235801a1e6a118c00d14d108ae00688fa84530034509415f801a057a0fcc00d0d89008e0068022837333d436d953280c30184a2b41a18dfe06820d8c62304310056573828b052e428a006c1b1001a00520d8c1b1149d003616c800c83630cf400641ada34206b48ea8285208d06b614f8287203d05b622787a4824b468c8e691a7050a4092084c7af22690346334984e8193191493b40b78fd6464a055c0c920e1024e2a985f10b99024607a8b32811f11cc00f408b84864efa02fc1b1035a400202cd48b206100d6390808709c500c6162803f057d009e02d80b30ff9000601391870002459401884dd2016133c8b9894309ed00ce4c78218806300d48a38027230e1dcc8c887130062463439b803306261d9a019c027230e00048b28033201600b402c909f1e42290a01ac00122ca016401391870d9a56cc019900b000245940139187006a017c8b984ed22fe02dc899822900ae016448089070ed6207478d8a5b13aa427c549906e80bf00cc8058027230e00048b28bb7004e461c02c86f90066000401a84b10a1a1dd48c69199129605b2019c059006a009c8c3800122ca017c8a380b72266141c278917f22e600cc4848f7909fe4652019c03509e245cc013918700be451c37c805900024594480808f173600cc837405f806a009c8c3805f0dee022a02fc059006a00048b28027230e017c3ba918d2332141c8bf8531232a1f4cc3c408f8002459401391870d9a240c98584a30abe24049ce8059006a141c278917f22e614c47b794b7232a437c88581c30eda045c9a1913280bf00048b28027230e00cc837803922660aac46d812480b3017c02c900a80bf009c152918680b3009c8c3809100b24634049914700d6023c8c8827f004e461c7868f0f11b61ba401f84b720de094c5968e1d05d60a8c38c915522e60dbc1d6805f29520c3c84f4093804e0a348c3408f84fe009c8c38f0d1e1e0a9414682990546402c8a3913322aa00fc70e827a80b309fc013918700024594152828d05320a8c80591472266455402c906f1f1e1dc484f857f23210166242919500d600d47868f0f1e4609ec8c88059011713c48b94059804e461c37980350002459428396f322fe06940e485612a4a442a01ac027230e00d480582a50116241c40e89010ed601648b9800122ca00d4805802d004e461c521909f2b760e4c8c887190852451a02cc00122ca00d48058027230e0ea4c2b917f12064c2c635855f00b1022e0009165004e461c36693fb0e4645cc01391870df217aa02cc6f700b22404483939d103a380452d8599034a182a01ac035011e338a01ac08f011645cc01a9147055644cc013918700024594c2b8c691205023e0139187011e024614c9132811f09fc0458035228e01ac0139187000200fc151809322aa45fc242953d12e21f642c987b30b9e374a045c0350bd501561aa9664806b009c8c3828d000245940139187006a427c3668f1b0ed62404ad940358062463401391870002459405b9133007e573415a854b22aa14b483780332b0a4c2c8cc89030d323de48bf4031846a009e01a900b1cc200d480580270062451a01ac027228e00048b2805522aa00d426884db22e645fc05b91330dc613ca01ac05522aa009c8a3808b006a44cc37182b713224e848c8408b804e451c2e2886f103a21a49858027228e01548aa800122ca560415b90df1e66465444189d520dd0156013914700ae00048b2802d051e00d4899808b00aa21a4437930b103a4c5c048917f034a06cc0d690df2216045cae291950dae1282045c00122ca00b4013914709a2136c8b9917f283e5594055910a80ab009c8a3828f00ae00048b2802d00aa2274453939d103e4c5c048808f22fe06940d6808b2216507c8b993c50b3253d202ac027228e0a3c02b800122ca00b4068869d0da6097c02a918c81a30004250916481574d4484f408b821e427a00cc06f05fa006202ac2ff004e451c6fd96f4806b1cbc013c00122ca1c34013827f05660ab4158900b2266455401680350996134426d917322fe507cab2910b213e06b40fc8819269a55dc9529194806b00048b28027055a44cc01a8c69103100d601a90df0002459401382b3201600b41589155055a44cc13f822b1486267484f910b1c1e276483740358002459401382b3201600b41589155055a44cc13f81b30116))) (q (ReplayFast.packedGroup 6 0x5dd40a8974328b11cb63f691808a6714cc54746fdac76264a2a0c67d14ea11b497b91bf001b003410c44e78ab6063c09d94d8836326bc0d887490ade1994273854103ca20522a0c4e7040a1504726897914aa116c3cd44e78a8215bc27389d312f207fc0a09485081e0354ae4818114e21ebc30c8a1c89cf15049958e4d0ade19942cc864512e6139c4e0833b1371139e0ff8141290a103406a818109ce08522a0c56f0cca20a42a086fd12d6547c3b689568dfb20a432f86fd139249ec0a089fd0676291ca729301026a03540c087af064a285237ec56f0cca20a42a086650cbe49eca8f814110721914245848d0e5a1bf43c78eeb1dee3bc478386eb2b551cb62458491143e5394091872c90731914433833b13dd15064e98a7d12f249ec5068541067629522a0c1410c86197c2458491091a123ca72930102460354538856b03022304a71931301c61502414c56f152207943328815891e124432288ac8f87588c10a47af88e6097c10a476d8c92219a37ec48b0922123c324878f0df91d260d8848b092220a472691bf024615bc3328a790e5f190c396d83f0ad5181e2458491091e190c42c42fd8c8629e20d8c993135e1cbc0b4856f0cca1cb42cc81b114a20bf453c89cf02d605845488a3d0e92538217ec48b0922123c3228435115a0bf43038eeb1dee06a42c18e9289cf122c248848d091e22b47758ef11dee139c6a8474988aa46fc12180730e911ba63c392ca85fb1244247822d081222b20d8c44702d205840d892730cb61c7c4e441b182c205a417e8447029e010c4e4820108da06c217ec12302c205a4223816b0cca0bf4a7189c9128e26fc32d8f2727ba4c044dd80d500461a2c248848d11d623bc46488432f4207043d589b707d609aa17ec48d091e038c3b682fd14ca1ba4345476d82c2004c03980710e92056c65d8a348e93122c24691590b0645a2397c56f091a124433285a7101a23bc3454363888e11b41b1472d8ade1cb4321866f0922123c456472d8abe1664303c4e10916123477b8ef10c0e3baa38fc46d03625392303c4e70c0d1ba645c85408adf2a24270c8290dd2122c248885f0cde13840f1864b0f862304462856f0bb21d243d7856b0ad205843d8812302621e1c49389bf199e26ea2b7c66f0bde232c41486e90a92270c49381610e921db42ed8a312c0e2622270c9af0ca215bc42f866f09c220a43748549091612441a494e502461c7c4e189470bb222242b589811142231a38fc8290ca25394091856f10be1ba42a4848b092207943e188c10ad6176452b872d12c915be536885f0cde1234247856f11824c4c397456f90be15bc374864909c215242ec8a632cd6268a2b7c6e90c921904414848b15221a943c3856f024653944d744e189c22a0c40a89af0cde20a43f386e903c6192c41c87c30bde28f4492893515221c7c7d792bb143239d45024815905207bc32a834929ca048c42f8829102a1ba444586490a92122c248848f14be273c2ec81e510b1222e41487e71521222641486e90916124424694e5088e048c42a856b118223243e185a503ca1ec44df485f89c22a0a3e1c491091e19bc44647af8922123442f46e989c22a0c414888b0f861ebc40a8a790a92393452f8889139e1ba44c9488b8f5e26ba3e1c7af0f8620a240ac4e10cde19dc4d4834913951ebe3d787fd918a273a3d7c7af10521384493960702c22a0c51e866f0eda203449b8e988f5f20a438fc1e309c2152452f8a831326222c337871f139e249c76081611522193440a47498cde205233ac7e7090d13864b987af0be229e43d785f90baa19d43fe86750f5e17e42ea85490e92231c45a899309c2297a3a4c64b10521ebc2fc85d5091612442b5856902561e1c35289968ceb26bc47388290ca2539409187af0baa122c33a856f0f0e1a94548467590521ebc2fc85d50a9223044639313116a19d43f38a6309c2265a33ac829069259ac53889d30cea1d22473c8290ca2539409183490f5e17e42ea848b092219242b588c7116a239c270899291cf19242a489c303ca295c396c491091a123c07586750e591ebe3d7882891a70e8ca0947af8f5e19e424591670a461a6a3d7c7e711a6124424789af152229b40f1864d0ce656d43d748d391a6231633b88c491b7194c3f3869a905320a452848d38692273a462ca6d0e92203c49c962c902b1244246881484f3194413c4423a4fe211cb8684232555024e33c8092917f08dc01184ad0b1d22de31088b18b3e3ae2455c0630c7d20a64148a6c914322d4270479b93a61e6c538488b950622262f089929103172c435c7150725219e24584911e761e3c9d2479b81d61e6a42fc5ef2b351386245848d09c121768df8a9090330e5440c4859aa9e15aa425c04100da029a41cc491091e19bcaf88e989053117440b481f8c9604ac462971a90331ef43d880008ffb1ff44c94817ac3e22f43d748158bde232c2d347fd8c9a122c248812b118a3ab23e1c349135d1ebe33987488f3712342478675266e08323bec75b2bf11db6248848d0f6216aa310c1e50922123c310885904151d9e21a96c08e931234247872f8eb614fa396d5d5116d1c8e248848f1116589449d87710fc51c7e33886e98dd2234c42c801c8dfb57bc45f46e9892212340b485a68db319f4b0941c181060f740e0457188864f022b7c56f0c26) (q (ReplayFast.packedGroup 6 0x1c8a06cc0d90045217642e8c3c92571fc4b3544918aae1242004cb3b0012245619f8d348013002459d8913088a2454b31834519dd245659d83331ac1244e59d83471b912446199834519792426bd186b4806705ec09a8032920f10e40fb49058ca21a4c2a488aa920701040f049018e8257a247ed2eb2bf5239e4738d8c91f7036c98148e9a5c23cea473c78f1bd5237e93b93292e9d237623695ae9197516cb4d48c9854e5daa460c14303b500260048df4817f02fc62f48898ce60bb2004c88900111e463c88911100522363e393628e5f57f4618414f8e5e12ba013c14f004d21660a789dc800b053c00247f5829e1fd2426c14f11b9200e0a788de8ff3053c40147c3829e1fe2004cbc5111a00246e440bf824e34a2004c7c3187a002405f8b3b1192326205fc0bf2c2a216459d40bf8a92018c49393ab1e0603f40f4846b167602fc1d78858817f375c031867b0ca21a6405f43af88d6111416683af29b902fe514884d014e14641b24009967630f43e18009020a286c3b488c1193100260f4867b08da3c0c49394bb001202fca5c876914363c142b893ff21b604a46c647d18c921e3c3e8488d911a2cec464927b067e317a464c8f91bc5231e0d7910c918b0aec05648c1a13603a40758d5691733d9c419c833022522de8b388a18d32456a446c7c306923722445c64d1ef91f0e3e18889868e2cea42fc6671bc51f0e3e18dc89073097cbb447e1ab520c2c0cf47c38f8637ca121c0fd04851f0e59d88391bea1f843e1927b10bd219e98188e327ba035414287ae90bf111c3228de31a6a0324476927f2606197c06a9273066e33bca9b87491b1a36b479d8e6f1bd61d5ca7582308f872cec61e885d088a4b9447687c290bb378cb478d3490b34fb469a4627894e183431348399bea1914414cd610972378a40bc6690d111f866f98b3b1bea32643f0864526ce378a3f0c7e11b9104364f5810d2fb51f866f987e11932205c223846b2ded205ebe7866b1676205c322866b309e3b346944817987e5a3469b4815a5ca23b23f0cb3b19321f8464c8d6312ea37923fec0df25f91f863e188eb253a50646b047c38192378a3cdcd35066e33ba3b6c4731d5608640bd825e8e9311a41f595ae8e5f002c2ae438b889608fc1a7838a8e4718248c046fdaf7a24b236cc11d00ea067a2f5c5eb0ee2606232dc75b303117be42385ee8c43118c07a98488bdf053c220864d2e1a07dc08a802f2ab515be42897768a670d3c1f391fc89c30b347584491827a5d8a247c565255512362ea81da829f15bc334814f0c8e124424796a51fb1122e1bf928888130f949e64405886605d43388ebe829f13840a78a88801b11b433e800d14e90fee0a080d501b606043e142fd813a4a4c04b8022836319f40ca821c829f26bc0d8814f080a06c40a78409029e0bf40d883fb029e196c3108533091612348df92f72d4e04d42f796970172008c03991588bdf19a44e781e50bde23b4274462183620fec0a7865b08aa19842ea848b091a4bdc18e86d90c42273c6b6855913624562310c66903ca119c31085ef02c224d4b4485ce8db346fc09a92f7097a036a32dca7d0bca175c4cb8a870cb6117423387488cb7205c53846078e1210b4395453388aa1e6c74a853312bd15ae0c492f701b7035406d8022885b1b7c36e8a8e829f0fec54881b107f610b4b1d89930bd2297c22a85d5091612348df814f139e29b42539159097a090c84880eb12e510b65488a830bbe1bf2202c9930bca29e21fdc1b107f61012204ca830bae29e2202ca830bba175c2ef8405081215ac216899288132a0c2eb85dd24f610243b6927b09163bac2538965067627da204c45d0cd2191439144058c8a19a454184090bbe10144c08e4d128e0d1c4e044098922123c0f295f1081115ae98194b5148e05144c3442d81aa036c2ea818114f239340ff814514821034b7d97628813119c45b44059396175c4e443fb87f619a43228491091e10140ff95c1081a10b43c396950f9a2494496888d1122079406489c4880b0fec33481b10baa29e42f18405030a5a54b4b840d08ae11cc204856b00e6040c05c82010c4a503c3d587e1126a24ec93f88911e760324510456b8cd21244246848f0b9e1eac3f089351de23aba204d697030a050cb2893d703b202e41ce8a5e880b547c20486690c8a1244247888d080910260f289ce880b249479d8a2a87f706c44c985e514f21f2c2708f27080a273c33e969f06c628f43f68a5107f60f5c8ab44058cd21914248848f03ca2234505414f8cfa154c09e814f080a4cd40ca8023097a1b62202c67d0aa6196c0f382172502371c0ca841d017906c62b781b10c8a1244334848f115a10143fb84090ee24dd20d8c1b1150626bc2b58a910a821ff22b5ca910c0e15bc4d7872f14a215ac0a8868b11d623dc94b8899102a5dfc510481588ba1b244c9456b8d16048c47688c314f2122c24886430ad51e6e025858b2c4e2a3a397d1bf135d181e4d7885d0e5e29440d88a830ade19a409189af028a3b2453c89cf03ca181a3a4c9d31d922952397c56f08ea19a44d781b109c2124424787490e5e46fc3cd8a7d0c8622b43f68f108f3746fc270872d8bea1cb2397c66902460514397927b0edb27f419d896a8e5f122c248872e8e93122c2488a87237e58ec091872f14e505462a9865b0f3a) (ReplayFast.packedGroup 6 0x4b45a1452b8a7a34f4b168a2285d30fdc340860f0a0e3f3c28e80dd0a5613d42ea868b11da230c47592970a0a132c23c83f107d609fc22282d913de26bc43887e925961e1c72a863f1426153417480d90c8615a4720912d0ee644c206ccddf2c5a0362438c9ef0a0a13b42838e550b6218fc4f2807b0e262852294c4450cfa29d4b7f8219031e5684b2e8a5305de14a417c4375a13a043c80442cfa4f6074423c83f107ee1a0416785530a965d8c1ba81052cba19f49ff821886eb1a040e8844507ee0b3c2a5855324f65d8c091975708f20fc41f58a7506ea026c278932d0b9e172c438862f0cc629ac06286378986191c1998c0311f22f421bac5532ec65d5c1ba84a71f9e14b406e8e3f27fe53fc0aa842b298e004c1748a4b0fd20b043928228859f28dc0828a3703a211e41f883eb088a07a433e94bb2b420b3c060863705f20bcc29480030c7d28de502927b03a20fc41fb868114ea06ac03e8509056a1fa43b4875305ee031445c81f383e645da45cd7dd135203ac45c41ab91e606ac4d486470c8628e20f9c77322f506ae4798fcf2fba031433588130d1223ac476929d108e28dc0fb81f3080610e410581ab170529be8bb828d22792326be081d08e971f1c3a58e3e851f0a3c464902505264732536d65d05dd29a6038806705890bbe236867d03d2086417780c10b61299653a81d094c718e431b4a5f9c2e45f42b3915a89871a2447588ed253a4a5c42381f309863ebcbca8c0294bb26040ef4a5183d64d12525c83b04fa173a521c0e901da2d7250ecfd3051a3f423c1c499188d18de31b8783085528562ac8783298e07e2501c0ed01d2324a4a7c43b087230aa342c34d0252321a290c12d0bca253c342439bb0820e1c98f41d183a228741cd88e51485123e50a918887370e6c59581d1073649ec2438c3b091e2674644448fa4f607442438c3b0736123c50e867d08e619a434488eb252e280cbe98a052d3e264c10c91811b765e5496185070a0a092429094071999280e166844b27ae280c1248a4a891f07441cd927b0d02121c247854b230217ec528448f987636ec93b88ed108e49fc6e18c291b9e123cb864a57974623e45ad47db88821f6a528cc3b0d1623b442384991802352c6a78ead1709280e33e81850da11f6e49a87db127520ae343882b11d527164c693071d5905ce0b99276937b1964501439b83a20d1c528927b068e295c0e88a1d1e2a3c4c1858a050eae4bac9718001137a27843348b2315822b4caf9843307360bb24dec1d1090e287452b8f151e260c2c93d8347307627142f989bc94b7019c07f4a57a4f626ce1a3983b166626cc5874a558ed229462e89192948f052cbb249bd86ba0b648c0953f138226f4bab84a7148e5d924e5c9cb15a506d60da900c949f154c2e48077286d290e2a9855f143a0d7416c86810fe6290a523c38722ce1d6489a4a43940a5d5c25391670eb217ccbb183872269290638585ce9473186460244c397aa130c5ff4a379812130c5ee4a358c8630ba515c65d052128763408951146a28ac50e8a0514622cfa51aca1d24f62b02515d27b143a2ccc51a8ac1145660ec93b4a35963228765028a1d146a28e451b8647147b49dc4768847146728ccc184a39868e36ea50eca35068e36ec51b864724ee23b44238a1c946f49ec1a38c28946b0d1c6bd4a3382465d92360c6c12f3d28c6bab8c672ec9208e3fa8822945723b4423979f166d288e63b861918c928863408950821b191c0864a1f8c8630e250ed79f1b85286e9b3810d1865261e4c38c9c943319143238c2a942f191c3218c24942b133c8ba4a1385ea0be437695fe941f19a4bd64881830a19f4440940e941b1b8c3944a058d02152a047c2cd011d27f659b979f158127ee55d979f162527de4fb89fb099e37524fdd16b09ba3ffa4fbd15922ba135c7fe49ef83d65d024f5c041009607624d7c9af01ae008a4f3cdff157e2aa40948b1693cb1a9c35586a906b64e3a4efc66b2fb1274e38186db0da5147e4e9851f1b3527764e7925493a7147c5ce83db1add273e6bd8dcf0f1e370a4e5cb3312ea2c3a4e4c45d11d63a3c47b49c78c4a55224e2c9c10cd21a1c47b889916562cfc5568cc71645270e59b8b3f0f1e2c623a8c751138326f459b4751967e2c644058b368e971d443a581f8937f08ac28649af935e008a4dec5e5155926ee3228643167126e622e86c8936f5e9cbc7850c93671d84c0c48c991920a3a368c4730da115fe096857e935f294c78f49ada66656ec978470f885e1c3a4c0c1891301036663686191921034e06980d89353377c2f28bb893470d5400f499d9d3a36ea134c06d04d1266e30c8c92932f1064b7f8a52932719f423992810432063c12f498f8c32360a4c4c1892c31261e64b878f18f126060bf8022921b243479d497980e6008a4bbd5e10b9925ceaf0943692e3205c2438008902719ac40984c2902f002448987e7102e37ca42ec7ab123d205e59d891510ba002448987e7102e37ca4b5c2cd105353741f5834a902f20a4166891329ba11ac00489150892205c3a997149053002448987e7122a37cc61e86471051205e3a992d1018a30f4323881711da211c4838d8c92cb0d5c4fd49578026001c0ad494fa6e2070248ad27b122a2cea4a5c26507de28e24a3c27125ad24ce23989768db31b6418a4723afd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fa43ef48538bca214a165c46505951bf637e88ae936b1da43f4919292e3396c8c0496f96fe1794698437186e256ba4afcc8d0bd22d7a4a9cb4116d204c45b2494f98125a3c67e494bafda4602202c45f08091b3622786cc8adb19942b6425383a2094a342c4390d0923061f988c0929311bc4a548fd8bae3a32464c667309d15ae0bf856a8d8b11d4362457188d215c227bc47109ed20662cc88189173176c73d484b885e253a41ac01b12e120a6275884a8f73019cb794783859a39b23a8c46f0f711d2e36b89e8874b11841d247178882309a2b6c6430ad91c4e22d8ebe8a6f175c29b46d39c7e51c20dbc29d036d1b3e0d289b487c70a741f146bb8c8a10d411646af8c8e10cc11646338cce324a002d30f000914f62f28c3886b71d74583425386660cfc67b41d186760cbc67e404584aa0124022895e803f1e742ca401b83a2006cb0a81d10036007c73a801f00360744340964d1d9211ac16684450fd23b2c50687c506964bf49d483112ef6094c0c492eb0c660d6a129c46b059a111497e8e3f11fa5dea00fc1d100361a0412993cd07ca14f400f425383a2006c166868104a620a43f4425383a2094c00d453d83a2006c2358445106912ee0488ad288a31c2c2e442cfac720b3a0c7c18f15a503fe07f897e81230244587418f961e4df4599401b80fa074400d8ec91395006e00d807d14a9006e00d81d1088a1a040c787e908a21abc01d803f0ea60bda228c01b031e1a040e887e90ed2399c2288a050be6599c23487a7259625241da871688a31a0400d818f0fd201f457489c108a21f1403e81d124f61974c1d84bb14da29d225dc6690d761b4a249c8eb252e14f2228c01b03a21a04b33900108d20a9496587a71a7e45da0c7c01b00fa2ba4367818f092617cc34087e903a211144bf927b12ba3b2cbb2872b2eea114402193ff09751b3e03e801b15d2270424986cf031f53340c7927b30751b3e3c184c3a27a0a2c80044938e6202b44bf42cfae5a5be4167418f80fa074453a874a80370744222818f092607440c795e7140a132c0e88445031e5edc13f807d05b2006cc1d80af14ca1d2c41d82af05520ac48069135231245d436789f8803707440c78e03140a01f43b4848723921d4409e97570be63aec25389af097a026c2868953161e173c03a801a831f22e40e8818f088a25ba0c7c1d11172281423c810503a20fc41fb927b0cfa08640c7965d098623243a987a30e25284e222962e92df11f423681049173074403e8a7513951d2e3b487650da51c4e03e97570ea11b4e5648ecd160d06ae38186d280fb074403e961503550eb6152828b23ad0a5e152829723850d6616682730e960eb2168c3f1088a0b3412092ed08d64f7c4b788b90e260aa41ac82d103f1124ea8681048357074403e84932f8206aa464d7572eca0e040aa449380fa07444648105015e1da485084932325232603e88c88927043c80682bb0925280e07480eb1ab51eee3dd85ce8de738f437983032759265e5018d5b01d631c22e9c9a7209d0b46168957486b70b34971835b0ba618e421548bd87ee0b1203ec68103a201f44cb8a0d1d9222f424a807127aa3b2c97e48bd8d02074403e8997141a038c93d964d1d9211ac16684450eae0c4c3f48ecb25960d2c97e82f50dda09041fb80d713024bac9ea87a500e6154c2fa85cb0b9e198c9718a130c2a191cb5c8bd90a8a22f42794a138d1223ac94b84f28ba7174c2e685fb135928369ef896f0e26593416684450fd24ba476592eb25960d2c97e82f50f4a39b412083f704ce035c75e85f5046e26040ee499783a201f41668681132e5374aef83eb137f0d2c3f4499783a201f4129c6811d964bf406e94dd1326007e76592fd059a11acbbd80dd088a0bd43f492eb25d24b2cb8a92e304a61e94154855312de4ea49ea899700e601bc00f86330ba5265e23582cd088a0ff41ad92eb092a5dec6d2492191f22ee245cc96f2c9226ba41ac2cd03d2264c12080dd11720ff2295c27112dd03b60768c4c80fb01f40e88445106a0414546965d03d219f423695a10a56265c23e88b98d7a0bca07fc0ff273520d60e88a7500fa06aa31bc75b170d06ae1a2863703551e0e283850512fd1c5e2e78717290626fa399c5531a8d12ee25d87090b9d1abe03594a92a2a029231bd27b01b1153631286230b9511463a98451259514ae2368ec92d3e0ff423e42f98d561cca0d5c1ab10261e0a167d72d2d5a06c20d5ccb91d3a311a06cc6470d5e2f3203ec1d1088a0b3c23e846d020a2814265846908ae107420c841704fe1a043f487692c6649ec1208753259619744a482f905ea031406b851d0a4e036403e80a30136141c27882ab135e27bc331892111725d94091863681b31a043f481ab01b217ec52e41ab8be6153206cc1ab0baa1a2c47588ed252e211c29e961f0a560364bcf8c0282271a2c41a81128f7715643dd49e58aa621c439280a690e3010401e858e8e4b01a403696128ad319143238c428a9b08a425d87250a1914a63da81f880f712f403d4191a66657841e3405583220152174c2c5141a0af2167c2cf05d213d62f98a048987111433e8a752dfe08640c7965d14a60c42174c2cf0baa1a2c476884711d64a5c0e883f70d02183c283847907e20fac27a927b0a5204147e780c50a5a0ba4331853d01b2190c261852b2f3e) (ReplayFast.packedGroup 6 0x27e40b98a470a9505ce00d8c3b146205cc33588130fb6374a4fcc15108ae3524a8f89bd13f105ce4098173166128c64098d5688af115c0a849b591d61a2a35fca311ba1115e6a480bb08ae1a0408287e9136a1afc85044578d02115c532cc6b0a95115e22b89f9985e126235fc0f501d20d6a22bc66b08ae185432186bf0ebe390a35fd6e71661115e22b8d2d1d3a26a222bc4632f965b1407a835b1c9505466e38d490176054434084570f9629944da44578d02115c4fc89b488af547c4de8bdb07e6110c23e8457096e324a0a8cd490176054400d86bf0d5a2f3a35fcad30c665a3430c8bd882a3006c63181511e4e5f7437e8c9c82a3054464b864302a25f7435f43058cd61a1c18288ea9bab110433596c52cfa1a1c98388589ba725d459a4c2f8c8e190c4ba8c2e948b2864231866b2d8a1a1cb3e80f511da308c6de8a45108e605442c4bdb8c8e190c5ed4dcd867a2bda3edc7db2ca92ffe3a3843f17fd372632286431bc1315e198832718ad371e489801b04a5208e4118f2490b3016c42c81f4800b00bc0024d6787d2062c3db83c70e32173a6b0c7710fed352605d8b0f18e234f647c8d5a89731ec429b40bb9a7a02ec25c8d412e4a353225cc0bb1a82371c05d8b891b92358425c927b106a3584221868b11da230c60486130c8e35241a783e51d6a359c96589550f0e59b46af44b989722c3a6b0c5df1ac112e66e484b90d1623b44238dcd181112e625c8d429b9b5a6c67e44b9897209ea6e4c443001a006c6048b0f19fa5a3c6ad4dc7817634f46a64dc1810a0b940894db58d665e5a6d6c7bd000236963d88d6e9b475a346844c17ad1e35d24c7cc17309e2fba05dc0bb163202ec4c74da1a7ce255c9f24d91acba61326c6c8ed11f9189e31a86269af3398c29f49019cba3d3406289009adb2dfc9f68b508c4f195c31385949ac71754baa95109aaf0c9c5594d4f985e5a446934d4b8bbe2eaa624d539189133866de984f1a2d31166e485dd1b6902ee05d8d3d2e4a352a2a0c5d72d210dc62eb8c3884b31ec460f40bb84b234f405d42cf903236ca05dc2cf0176338456040bb8176352c3408f270a82421cbf4827b102e18243b484b90f7a31143b0861906e102ee05d8d4b9656351e30c8dba988b184c6d08643093102ee05d82cf96a249ec556832516fd02ee221846d03d21a041678f2724f609ec32f94e504020034bf486092dfe002431884b90f7a31143b0861901760dc65cb9250817702ec1b84c458012184c6d344b988da0f946229692859f0b3c00d84b8859f0b3c0044b978f622c8a25ccbfb064a2b02167c5df186660d4afe400d8cbe5394006820084b312e469e8bb90c8e36ec2368769251a2e5c6f18ce92d3e0b3c3ae82591b4d2e5e23285df0eba4dd2401ce99172d12e632384b88aa3200c42685510a2622b26a2c5d71b11350e6b088191a9134fe3a087f690bf199442f472f94fa1cba69ec331068e2c3a69bc123018a0bea696c9c102a215f2694c6812cf1178e69885e31a49287e3238a1e9a470c8c57e4cf78b4645d267acd2b27f230ca61acd2d2d3630d2671cd3b2d36310a670c6191865183634095110c1a460250ece9916410eae33b81750f620eaa45fc657117d0a9650e828b054a41e2669c847111533360be97c2998f103c0904cbda1ae43340d78fe6996f40fc921829323a132ce03b819a98d331a46f94c95822e4ef251fc1df070207623eec6590fb91cee39d8a3e99232e0c99f4c8786aa04e4b1042cb859624d212cc259228531deb8c8c6dae4e5e52635c79d2ead0b5616a92f298d317846ec4c67889e3bba632c273292d28ae3a68a2a808b11543309641008931364409696987f107c1a98ed498631ef4b9f8000984f0d341e7812e970f0fd43464b59826e051c0114887909e4ff2113c5f5284900160028132844b089411388869487290c5c380eb16b130163d88b9c98071d6c5dc42498492008a600caa906762dea5ffc75d1cc92d16198832716ed2d065a083d916892fa6327859096732ce49fe4bd58882397a5e8d60530992ea65d484c0968f0f3c5a34bcd91f22de25e4c33d068e2a6a52bca57154524864908b5e8fbb114c3ee97752f091d3e229874f0dbe1f725dec40114460ffa5ddcbc5176f20645ce4ba99aa22e0a5b3c34716cd268e166846f13452e6e814891d1d8d2e165a48ba502622e325c1c71126660c62362c6c517552a765c18b85068e2a725c1c33106662a8a31bc75d0c6d216608a885896d723e45dd4b6982c2024a5b2d6e9173d2d0e1e98b431ef9184e2ef866908c21ec454186131ce52a0e74c816b15052d762218e1a968704a4a734b3990ae24ecab04b2d8eae59d2582c6651d35094e1298e1095eb0f9cb814ae7867e347256ec3e52a251c8e340872285530aa4b0d4acf8c1243e2563d6a915812a4e1698a229523097c3c1438d883e10441c64a8b8cb62c7a544d71b15812a1e74c8a838f6258c253cca7915a521fe43f8d9a94fb3a645ff95fd186529e62338ea094e73a6463f4a7188c63a82536cc7114cb1d846494a5d8eb657ca52ac65b1a1d292e1eb8b22947310c42178aee8ae315c41848cba89e70fac27943f187e25e2251bc0eb1b750b0e13282c2944711bc9e043d587fe0f548ab4a159da60b024e8c9d107ba5002429c66b10a528367668d0e93f31d7c64a49e98cd2)) (q (ReplayFast.packedGroup 6 0x5c7c3f6411f9032308207ec28f2a720492067c43d0c8e07d2014c5df13f1007e00f8029019e03f413f826d0b320d7417d860d0e46132c253855f29e6459c12f81b9048a44d207ec35d05f6007c0148373019e03f407d827f04da166423981e90c1a1c8c78a84cb094e157c32b87e122ce06f40dc9181226a091412f800f023e16541c1837f0a89033e067835d05f6007c014837304fe09b42cc81730c1a1c8c0f982138ea20994a16831883e7132c1ae82fb08e64a043178f15042a16643408a2929720a444f680e1094e29ac83891670e725d6c4ec9134837b16646a5833d305900a60678028833f4c642138318819f007c13685991e4e1c8a014c029003e09b42cc835d05f611cc0f480cf01f603f430687230996157c0cf8219221a0ab4a79862d0c46459c12f802502a643842ca8115037a455c0d48133261e228c24f41bd9e2a0d741bd8bbd06fe0c2489a9149050206e20cfc01f04da1664014835d05f6033c391855f0c1a132c78a80fd01f611cc0f487e1094e459c0cf81bd050a054c87081f322ae0dec1bb83b5232e44d48a482811c8d07ce1d8913529ae00fc838900d02220a8457441bd87fe23fc5149157201a003c15090e1036629c20cfc1e91e2a03f423987e10abe03ec17f819f072a502c142830d061200948c99149093e1bfc44e876b04c6097403280ff1dba45d20cfc3ff06a2067a067c0cf0052007c136859906ba0bec239860d21424a0439182150c5a188c0de821308220b4c1428153095207cc2c7421386364bac97495091daa46243ba918e83e7129c0f48f15061611cc94086230c5a085451182d3050a054c2ca894b231e14143ba9188837b0ffc47f915703434034150810f15d1033e01487db04d900a600f835d0f760bea00fc6810fe20d7417d81e90d020e5c06780290ae211cc0d0865729e6097c0a984ad043218b400f87e8834309b42cc97e90d0218241ae82fb005203f406787bd220e00042d1916929fa3b740f940cf86ba0beca9b835d05f600a407e827b0426110c136859908e61a0423e95df28c223fc0cf80cf0fd2195c3e2879d0c4e4afa067c26d0b32577c514835d05f603f407d844308e607a434086092fd2400477d8ba70fc20c3418493f522f644f483381a10996152a014c35d05f654dc221826d0cca16641ae82fb08e61a040148f2705320f341f2972f29c618b43f487bd02c228a4a5c88ff0f3a5dd44aa895d01c2593c3c28d631daa3f3c20f983b07221a1c091946111de01d44218319037a54244bf8a98805309b42cc97e90d0218241ae82fb08e608140f482ff0d1623ac43e8299079a0f94a7190950a961fa447f84cb200223cc0468029059a1d4c369408da60614b4b0b402980a61664a5c8a292706038486b9067005202cc07b882d105e209440d80cf011a275409583a716410a661ae928b05f50a4620f86d884db115c14884e70886003441a835d05f61a0414c80fb01fa152c2f9826d06e6128c38dc34506722bf22f9c5f32eca291c38d45458a0a141c2a244a38cce1a2c476884716de128c4d48a6f17d65a6c7568cae8e231c445f54a6f99da232465444a395d62b942518ab0935333d461a47bb88865dca38dc13f0045151607e80fb08e607a4163854505890a46148829994ea139a148c6810a9631ac27388350522110c006835d05f6199c34588ed108e1a042a5867d08e607a4a9b8219160a4f3438d8a6f22ee0c2414c86bd22551c6e284936d0985199e4e0896f13525a3c29ec53d16a115161848245174d0fc63dd85ca85231a041ae82fb0a9631ac221800d0baa13b4282868b11d64c4c5a2866705210dce22183f08523038c32e87c50cfa110c23981e9043216c42dd850f0a2a146c2a2982305221d5c38d830906e64f325a2c8ed108e2ee46ef8c33002e34aa582d80517d61c44538ca99067e2d8a388c711025633aa388cbeb03ea10f46564427862a4bac9748711084d252e39c97608e03508c13144e78e020d7417d891309ce19f42398219003607a44fc868127c6006c32e8c670fe25c7c28d85b123021f3ebe9833d12dd1c061ae82fb12261a042738993004a006c23987cf0fe61c042ea894b148f154cbb8494b8bca14f44e0896f27da37c2380c67d04321a044a59181000216e48ba87011487152c28284f90996141c8c49167201a5614a228e008f9f19f41ae82fb08e61a042738219003607a43e2865d18ce5c7c3e7853d138225bcb4789a88f9f1a043f891810a3616c2273c47309ce053412f976903610bee17d95df0f9d208652188208f9f02ec0a887cf16be5ba45ce49f9979635b455648138cca1a243228bca8f9f054417d8d4901761f3c2318e7d10ae24ecb5a47cfabbe18863098c7e89c723ac94b8a7285f705446a480bb13f2204c17d833116b62eb43108ba285f70cc42ef927b143229c45828c8b17ae23b447891370882211c93f88b5190a07d40fb87cf0f9a048c06287410f0e0bec6dc8c4b0936129c64080890e42138a4fcc1511a9202ec4098b4513f2291c1988a18948f29c462b49f993f22d12518cb77309e2eb24fccc571e4e118c73e929d11d629c447e864530120c8c699481382a21f6e2cc81738d021fc40b94151906a02ec6a4815119321f6c323881316751f6e48a87da88af115c00447db864e2fe222bc81702e7239439141519a92054422b951f0d02) (q (ReplayFast.packedGroup 6 0xa4340802503be078409b814701b203f413987c5089e01d4005818901c22294353870d2a4e501a07ec0d9005200940f081472552077c8c0900d22ae03f414482a7048903660908029004a07840a180d8851311bc0c58b5d04d909ce9e687ec81b3036414484e881b30364c1d4271b00e175cb748da8836706cc2e99024836706ccbc891a683670a6c4d391c280eb0d3cb1b829916b1002e0d1800b00ea3122012c029004a09cc227831d0d0209c42358481036617ec2a5427184e217ec50242738052593409082a0804b00a4340846f069e58dc15687c5089e235414c8b590d3e1e540eb818b0c0a132c96c834f005258dc14c8b592eba0094b9e951308de0bfc0d2868113321cf437882730fe240348ab926d22910ab6014846f02424b64150c6810fe640348ab832905421ada122c24523110a660f68a928017501cb718075034622940059544852f49c4560428991da211c0dcccad17d65a6c57441218052547c239802903720d3c0c1868307d258dc9f782732d2a4a9cb4c862d01f62d640eb81210f5e00fca4b838e850f3a646d542818bf6027c0ee41b9837211cc014969504e30684489426d92261a04be485d72a2e099e19d8d3084b70cdc1a08d1c84270cd457e4201867a0ce456f41b988e64b6401441b3902e068640c8c1f024b344c591968f1b4d00a6014801b06ba0bec34081a127c606cc1858f1300521a043f9812512aa5fa477c41b3805220d400f8bb6834300a441a801f06ba0bec2048bb6824b1fcc4aa8608803f00a4225835d05f60b3400f868103421fa4b0a81b3106a006c9f181251e26288a0d9c68106ba0bec00f802903421fa4b0a844b059a20d49f18f13144618820d0c2cd2cf24b2c3a9848b2799055e9ba8e732d8a49acb3e4153980a2f1205ac1e50d0e23ac94e88ed08ce4dd47398f672eee05e439a86fb0f5a168442688ad0a7602d4289414d964a345419b8cd8827f191c61441099d9a36f204dcecd1b2901ee60c80cf1a19015e35386a9145500a603d8f270abe0d7408488e500ae175401480090aa628142659757094e5d948b3839b070244d48ab82950371015e084807b230213d4472801f06ba0bec02b809b04ca11bc57a8213014b4ea4b41409b801206745db8ae12219015e00f807b021213d447280090c1a132c253916706ba0becb218329029a04941ca8f131e2a3c9c2af82ff0d0219fc02b90e1027e16142bb91970a2e1b5c011849d00a209c444e91490ed6098c12d86ff014a464a02bc4cb006e127c44e876b13f20e540b4910d0136455c1dc9523076a0004806914900ae36ba04dc09b03664284b99900c829b157c1ae80251316054c24f910d21c2228c08a8169100104960ce8e3b176d042603d81090d0204943f495df029a205c2ef8bb6829b1a04532412799d22ba447c8c52821301ec0848681003e0494aef8817033a0a043f497750e8203e41cb867f024e146c2bb4127803e0d7417d868100f60494a9b95df0212205c5db87bd0f2e1fa4bba844312ba1e7423581272c9e5f9c76a80e30d1623ac94e8f9b0c41049e5db879d2eea3c9c00f835d05f6581461f86cd04da3f3cc1d8a78821301ec3408a650fd10296a8492e904a20424052827a811b0d0c19c8af280f71a0404687f10e460d7417d87cf230201ec237812704ca1d442dd8af4824f023434087f10f9e460430787230b32559c28384f909da049a04dc09b05420a8c806850b2311026e574810f1cd101ee340801f011a1fc48c0860f029a01ec0d0809b0e4616640ab844d0cbe5474100837d27aa019c28282c083431a0404687f1003e1c8c2cc835d05f6099c0ab93d52949026e340801f011a1fc48c0814d00f6183c391859902ae58149d48fb500461414534407b8d02183c04687f10e4616647898f1506ba0bec0ab844d0cbe54741008fb5050e099c04d807b0a3a16c20a6c681011a1fc400f91810c1e0f541ff9157029a1adc1508295201a296c89a414d8d0202343f883ff22ae132c391859906ba0bec8508157029a54747da8287097a45d414480a503410a268ab914906320a2471a92eb25c637f2140d10715c22eda0abc6810cce28148c084ed0a0a13e42838127a2ea46248b3900d0dee00b452140e198925b8a046c35d05f611ac221848301c21a0404687e881c303841ae82fb08d6007ca9b812726ca199c34588ed168a211c582868b11d618445ed83450531049e1ae82fb003e54dc07086672c0a055cb99812714e1055eb0282812e66049e4bf9567098503861ae82fb08d6110c24186810fd20384046c35d05f602349e640e181c2007c1ae82fb0cce54dc34588eb168a4a7494b8127068a58b454b412796aa049c54c40e186ba0beca9b86810fd20e5c1ae82fb08d6110c14b970f0e821d3461f952f01f210ac046835d05f60b4c34087e92e1e1d3400f8667055a0944070839102ae5e1c7e7866930761a1c14c8b44855b199c34087e92e1e007c136868b168a14b47e782ac85031a2c9838280852f1a043f487d3003e0a5cb0b86670d1623b44238281168a0d14156d83b05333b3456942818502036438842978d020d7417d846b0f4d0a468148b9b123a243c361428fa67a52ca140cad715ca2ac400b8a9884f70a5cb83426d807e5fea12ec3ad2e09091603a859683e73a645ba41bd8eb636da0b9c2452d85029603580a4824b) (ReplayFast.packedGroup 6 0x7bc234834f0b320da401483f30cca080c34341ef8b320da450f967d02ea307a0eec4632cfa5f2c0ba8ab8829b0d7400581511a92118c323814c82ef232ca21413786ba002c0a886650b3202ec0bb9807026e318a0bbc64706ba002c0a885991a9205dc136830482ef0d740058d4902a2191c0bb81dd00520fa41a7824482ef0d7400581510b3202ec0bb980709c63a0a0bbc35d001635240a8864702ee166434081ef2a2e118cb62967d01ea05d458f41ef8c8e07bc15697ca848b11a42cc8681048a0c94a8b42459d06080eaed88ea83bb16641a897cb15f9068e00580bb18c505de231859906a20536be5967d02ea2bc209bd69115a504ce332968d15a50436492892d253a20440864121ac56311202dc20d0416016c08a8133106e1fd45178175149104361058025a53a0794106822510b1002e0058025005236645024025824200940868c6306762b4a086c025026d03660f081d70baa5ffa012c0d9021a0094122833d2f91009606c85d5005200940a1844d27ae002c1fa865f0406036c0c4809703b904362ea8029004a050c2f18b870015038606d820281b3038406c8245067a19acc04868711da49fc4578dce81c303641228d1d01c219143218d3281c3116c9ba8d3b086a358206cc029063a009609080d918c603640868bfb06a2036408685e3004a113c3e2802927ae03841a783e92c6e01d414c818b0502008a070c64701b2344c070825b24ee34aa086c0d917f60364012844f01c210cc33586470d0e23dc44c96c1079a23b44239271241200bcb3f80b311d64a7493781150246058402d810d05fe00a40d2825b02ee16640a681a282ef05dc41e8a010f85096e21989c8834727cc01340e18616036619e812101b203820a6c34f08de3acc4b68c650781036619e80d90c8e00a4b268ecd1b750366014964d1851009606c825b01b22fec06c8d311876009406c814d0616068c3358fd90882211c93f96b703e9068e22d84410cd60794343967f2cfa23b402d884702f207dc05985ee829b036469d413f8a72169a06cc24501b20cf46e740d9848a0cf44648dba804b009409f8c3b005203640a682a1034600242358289054d053609f8c3b029a3a74619414d827e043406c8121029a5f2400494ab04e1053601480d9027e5a3c0868c3b2cf621146dd846b051210f41cf8124827f04846318bdd2d1e324a012cc3b001604fc23580250cd61a1c47588ed108e0534b488ce30a6610fc1cf8c1e85130994244414d97f630ec012866b0d0e23b409f84430052002c1fa8d3b1d6a0d3c14b413f804a19ac0d1833b0299009609086330512318a005c029001600943e2844f027e0b044de88e50cb2205c95881a085830094090802905820c74c1d8ad306373b3459940279d9a5ddc0138f66858300a4012831d0052002c01287c5089e04fc18d866b143e0a9c160968d18650da61b88c3c86a30a8469a431b8242318c19b8c5283472fec0868d1c827f0d3c1f481a2804b009418d813f048a19ac194d84f1b9d0c6e012830b848a347217dcbfb1a76344c44392aa85bf19143238bfc852f15a415340d981b2091414b42c184e65a3c22f8c1e855b175c1b8968f1bbd0a9e689845f04e634aa150c5d71a610a5e09f8c3b004a2672144d69117b9096e0908c62848b59340144213828611341a783e92edd068e03a976e829b3474b488c28827f009409bc12101c300a4b268c88804b009406cd51f00510096012821315d10096012812105110096086834106762f7a005c02900160fcc09b8b2b01b200a400583f307d2009407089bd026e366c22f831d142e04fa09bc0d90cd600a401280e1063a002c1e6845b026e17540a68afd086211dc389889502c2211c0ec8123052d0536014802501c226f418e8a1f0052038418e8a1b01b104de22d866b0d5e04dc5598335156104de335845b0d5e00a44de931b146a08b4218834119590386014951f01c21754014800b07d20fcc1e680d90cd604dc0a581d902c205345958029029607640b08a1903460b7c60c968f1b29068e68688df1a2d0536bfc8712826f0364070802900160fa41f983cd187604dc150413f84e636ea09bcc3b0cd61754bfc98030e2622540b0884703b2048c9388ac126ce30ca070c02900160fcc1e680d901c24ac47938641026e091466e41378cd61a1c47b889904b61d9cc1040e1804a00a400583f30d021cb406c866b0052002c1f483f3079a30ec34388f71132600c0708cdc81b300a40a6800a804b00a400583e907e60f340908913004a113c18e80d90baa0a6c09b814b2eea1e7432c81d90b26164477386e70aae0e440d184172c4630fa09bc5d706e25f242028da881b300a418e83f3122619941f483cd01b204dcbf7845f02ea04fcb3e41378cca116c3578c1f0cca05d46df871281b30fcc19440258052002c1f983e9079a0484489802501b23c9c2b4829b026e0a866cd8b2b11be36ea14dcad319120a2619d8c6284270d04109427381d6277a122c02907e60fa41e6824501c30384335868711d64a7412d8dbb16565d3c6cd425b8cd6116c11683412f490916014814d87e6048419441378cca0d0459197a501fb05d438940d980121a0406c825b2a2d036619480d901c360244dd89591b91036633283290d0e23ac94e93fd1b36116c35d814c804b0da45748c5319ba4d9c674400b8242)))) (q (q (ReplayFast.packedGroup 6 0x57a498f41038cae18fc28b88be81e303c423681371d92205c98a800881e303c409b80050d02244cb4b812502f617d42a9867d030a172c440807302065d5c28b80b91eba29aa092c5f50aa619f40c285cb08e64e04440807301f604920bdc5f50aa619f40c285cb28721c540f487c526a614541149757308222042039731081a5c3a09bc0f10d0204dc0ff9485028a103c20695c907f618042a54137826e11b434080d9034104de0bd81370cca166407886810302060cb4c87f1140a443430091810b3a167c8ba80010e2a52ca0c0c6470302191cb468a551a19060658f865b163905ee0bd813701e206040c192a7190e18b450286012ec605243d78c29066230220c0cbf1067a30620bdc46d026e1a0406c8c1e82a35a2c0fa4137872a0682092c2372ec503c6078812502a204dc1928d5e82a3049459b40f1806603c20a1cb33161e243459f41418eb60d6a092c0f1024a2454764803304a50496019812502670ccc19f8cfc824b00cc2eb86690c862ccc4158b0e80670504019817b10720602019c4730f5e086409a80330c5a331a086c78f232d03d6b478d1c81e303c408680f51d9204cc09281a303b904ce07a81851d920434078812503ba191c002833b1a0a349c93b8a0f11ee1eac1a0889919521c3c0a18d1081eb0434078815101ea04dcb478ddd0cd20ab4b4840f582a202ec099810d0c8e078c078800516122cec57c8b2901ea060c1f6969916622a34b2e876102ba1234658415182660434078812503ba217c0a88d271bba0ab46a7415188e6191c002968f24ee34bc68288eb11da10e494b88471d3207d4688812303060fb40ed81510baa1eac07741dd9a325a3c6db41a3867604de67c86191a4d04ce0788267024b03c459b410d987203c6321810d024a1b043348005017611cc0d1813701e2060c0a887ab03ba07bc099800883df19a400285d72d2214dc68141dd967614dc58a41a3800a3b245898177982e3402078c00501e205dc683968f1b0105de33480050bae5a4468184b919fd03c60788b3a826f00144898b130a823402099c81708922152092c10d0c86049436080ba824b04343218125030619a4099968b2f3d04ce321800502660cec50787ab0682050c6504133800a0cf457741258c8604cc0988ce5079e0492099c00502660cec6844133800a2c62086c177021a02ec3218669034604dc764836903ba1a1c476927f1e7601ec0998bfc83bb0434334864306d21a1c47592970e5e29f460341a38c862af455d8ab50ec23b241b48cb082ef043423a8bed15660c8c55a414387de59da086c9e10286043448941438c8627841b481a1028630a4239818302a21eac29b8c3282a30fb44cf414397f600140a1842f0306278442f868711ee226419a8e39144e0cec3d583cd2cee2ac20a1c14317dd053674c8c0c82870cec55b4137b01e2fca099cac3064a302a090d63d124904367648c3c81eb2c841658a1c81e32c4425c8b1481df1d6c4f440d987da1e9a03dc4492a29016e47588ed252e49fc0f98e99115e2e7a012d7951925002eb748d9c800b0364012800506ba002c0a880bb00b604cc5ee405b86ba068c002c05b00f615a4002407b81b200967408028800b0d74005815100f6016c6a4802901b20694002814315820cbc614400586ba002c0a880050bba016c6a48463005203640a5855f0cca0694090810c800b00a406c8e81000a01ec02d835d0016352450c832305bd001606c80291d020d7400581510cca1a1c47688471a92118cb3e816f11d65b1407880ef01ea01ec02d80d90abe00a40d2813708c60d7401481a517ea605401281f503ee282400241378646291203dc05b01b20d740148e4d0016054403d856908863524231814b0abe19940d281372c1a1e1c086814318862b04c15884f2885043669d8bfb0882043495541379c9a15a423181a5026e050c56082731865050e231855f0cca05dc21e8b3f021a4aea09bc5dd05f60486692878728e901ee01480d91c9a016c2b4835d00160544332868711da49fc6a484632d8a03d4be5802908860364726805b0abe069403d960d0f0e0484c158b3482432bfc559894d1ba901ee231967d02ea5f2c59281dd12b6375202dc35d0016352406c8151026e01ec02d8143064600a42cc812082870d7400581510052036446a96e91a2501ee1ae802901b23a0409b800b1a92191c614832317f5016e1ae802901b23a0409b88d500163524231855f02a219942cc81a52d8a1a1cb3e80ef11d623b40ba929d108e050c1918c1900f660a4065805a828700a406c8e8111aa05345f841378052036434083f31d46105c3d340d986ba00a400580bb026e0364a8f8bdc81b303640f7835d001605442cc8d490406050c195832f2f91080ec04832f1375050e1ae800b1a920364be5938481b30d7401481ef040604dc005815102860362101d5d31875050e2cc951f06d103661ae802907e6002c6a48463026e05442cc86812d8a5f2cb3e80f5158205840ba81431182036430280a304262c7a0f7c35d001602ec0f7813700520c745ee41ef826e0d740058d49005207bc18e82030c86285c1918bf684070d7400581510b3204dc014831d06d207bc6a484632d8a03d410183231845080e1ae800b02a2166409b8029063a0da46a484632d8a03d45fa41ef801604dc014831d143e0d740a88d4908c6) (q (ReplayFast.packedGroup 6 0x1fbc1bf443180b61a043f88ed70f0e122c6e14109869e60240848c8a837b1d6c6de409b80b6026c63e8c8519061d6c3218e6e8137026c42981670379026e6cb86430135107e0fc851b271906f60de95f287975d5cbb2843707a60d344fa87872195016e24c834700b50d8e41a8bc880b70f2c93d843124f6107c334847f00b61914c278b751cde1d6c5bc405b88fe0f2c20f84990cd249ec5188b81173e10dc1a6805b00120034213405b883e11fc1e58b9f08c219a493d8a31088e02ec235802903ce016c5b287b11d3223f475286890d162d8449a8bc31766185c2ea87ff06c6124400082c90c621f0220fc499068e107a232c44710cd109e5b58b60883f11fc33483cb24f628c434087e9084e111cbdb841e88c70cec5bf43cb879611d41a743cb88c60f2c23f8bab001a2eea1e5c0bb08de115433087c508fe1a041a7846329ca003498196a701aa0a143d78215027a0d545288309061a5fa430483cb0a5a1d2430396dc88c7126423f892087072f34231435b87d65ec214ccecd154d02ee24f849306b6356c05d8835129d02ee14c80bb06b611941c1849388ca0a6405d835d0926069424b844727ba197c98080db001a0d6c6a1969301c6127c48a85df018a044c04187491981124e6e384650bbe0d6c14c80bb0d1623dc44c89b91a9911962328493096f20d4013446586b62e242328027088a16641ad95151a85127e1ad8b0e88cb127c4d98464893f11fc249c35b171111961ad8d4c87ab177c00488350bd206943338c330d7e37a21adc35b07aa186425b43d587aa0a64232800d122a177c24f448db07226e2232c35b0c320f5414c80bb097211941988c2288cb0a64334835b0c320f54249898d08ca127c2ef8915106a12341988ce0893f124c3454465866236da1adc49f07aa119414c80bb06b6268449a8847158d127e14c849f07aa11940068b3b06b6177cc1a89a089731194b5488450eba269224fc3d508ca0a6405d835b134224f444c89b916550f561ea86191772127c013844507aa20d430c88192a2a369a25bc6ad186512a6a8a849d90321ef4000825904d636a21eac49d07aa1194c1d84b7154d128e5a9979f17850f5624f8027088a20d4a8a83d4893f127c1978d46893f0cc4595449d8932186423f8bb886b71d841ad449988fe2ab224bc46d0cbe111c98194e511c63682246c1e90cfa1a043e293530fe2146cb1f448b825a15b2135c26b2f3d1226b93979e89075a2cb5441158cd6045214cc29918e2120c14c899a89070a64569434f8d0224aa14cc2991a7a5b9c14ccb0f053220d44ba832715ed0a664ba866b1f5e1d7449d95f3112205a447e849930762a9c013932b1661092622583e9053201d41a795132c6e0922240c34715a9032e47684a7019511fe93d802681eb30a45958a11106a03d223bcbab1852370c013979f106a09ae4238d8c81a70fbc66680d3030e09aa231c02716ad117e0138b772d222d2222bc9fb1651113e0648dde887f199423f4431804e00145ca8b7311922e3a150c2a11a75109e013984f16fd107e5c0833916e1103e9728c1e880f265c25d440580522a7a1ffc70d078d0fee07588332e9d0f7612c8c3c87ab206459143c59092210c0e043c186660cfc1a28c9e833701a40cd43b987fa02ba1d8d4032bba07f21d6c78706db10dc11983dd06d90e9e20783c4873f4d049d5807304290e6e094812d18490e5e0b58b428723187429f4383942230221c0c01d17b90dfe3d1860913b90dee22e8bcb06ee204a0d1cdc5034635f21bbc43911da512c47b4373830a0762136c6690c8e09b21b4cc8912123272081c103117d01d61f4807486a319bc54143358c92125a195c59910fd0c8e325966c863b5ebcacf400d888e003218dc1eb1345023e0f4808e803f069400f430b8a461a72177c6430a410b7e32385ea85a30fdc16842c385de29d2101c4f914ed05f65108026824b18042539831120e048c062830b28ea1b9409240f18d1223b4065c84724fe0b7a05fc0f10cd6191c065817d0d1223ac476929d108e28cc05f417d9d3a3482078c647000a315462d8c5f147a3162013c17d01e2009c6318647058505f6013820302fa39345fd430b8c0251d4bb185550f410a861508b3e85bf24045ea402785be0c2c32384990cd65a3432380268617080c16f817d1c9a2b04182c8f918650bee999939a85bf080c0be8e4d01e219a4165cad32d1a2f72156d2e904a905f60be8d31055a190c0be82c395fa3a7469542ad81e205f46314297b09e362a0bec2ad02fa0a5c160c8f91bbd05f614b817c855b0a5c59b42a7819230ca150d68f1bd10a5e19f8296853715ac0ef429781e20a26569864306350a0647592970ba2594a068c0d1191d09ce13982e520e909ce49f91b884e3482c87a8567249d09b63088e8684cf29cc64c422d83164ab20f9c66903e5080e11682130406096e47c8dba848b0fbc161422d81e20a6a109cb2b04070d1c0fbc33d15f907ce22e822c83df0d1c56941a38c8e5e7cbe688470d4636f20bec0f1192d05de0be8c86822b24d442888ed03461a1a07ac0f51b75033e002817681973b3457b40278d1223ac94e977711da211c323843d019e60a40658115253a07942338225004d040e0f6810283bb4a7494b81a391625dda07ec3cf01f906865eb979f190906064138c8c826f05740f593f6824b) (ReplayFast.packedGroup 6 0xddc1ec875710f633b2084c01f00aa30ec334868711da211c06f96a908ed037e00f8c3900aa007c4058c4281af07a423782cd088a4bf421580dd01ae0d5412f852b0045031e1ed8b4680ab19a402a80c701ca20d400f80df0c8660ec60d84610d1623ac94b961f1a9d037e334868711d64a5c00f8055018e039441a80df003e0cfc5fd40df95725e5455e40c78b32007c24e40558cd2007c02a84b7106a0394063847508ba037c489864330765a7c5ed931b1a9d039641a84b7003e191c34388ed108e5aa4c18979f13ce5a445bd40c780aa12dc00f80c70c86285cc1d8b4d0d1623ac47792971086044a063c0550cd21a1c47588ef252e210c06380e50212044e00f84b702b230e441a84b70cd2007c05d812d0382044c5fd8beb295613cc0cb82ca82271a0440b8ace821312dc04540e58cd21a1c477884311da211c25b801f0176244c5a4969f073606840e0846702ae09945f240c7803e23b442389fc80ab0154063802701ca28441358c0081cb007c01380df0c8612345a640df88ba10bc00f80bb1c7207cc9ba87ab079a0f6c5968b40818f007c50f809b81760b3422e93750eae21ec1a540558cd2015404d8a1104d62aa45d2969101062dea04dc055003e05642cc801f0d02182461c808b025a435a045c01f16a1020e22480bb059a58bc1a5405b803e30a202ac0bb0b3205f4012c449004e0b3496587532d3a5e14045949712921e92010c0bb1cea009a00fc055068e031c010805b003e00942ef8915001a35ea012c669018e008402d801f004a20d448a800d1a02613c1a78d7c804b020c063805b0176026c34588ef1086009204dc05b0c26020c3348021003e35a404d8d01309e057c6be409b8106016c00f80210d1623ac94b80bb018e026c34084e101be472475d8d7d027a0a146ba86d12c3e18bc2018d3f14d5020e04183470106008402d801f162e190c068c65b1629020e063802100b6007c04185df0bca24540068d768107016c00f8021018e02ec23980550cd2197c0d2868b11d64a5c0688447001a49eca72930311c6245406293e70c260854071811301060cfc67f84f31941034602d801f004219a40d2868101a21fbc6be984f1a02006c1bf40d180aa016c00f80210176138419f8d00818f0154010805b003e31e4010805b003e01f647c8d8280ab008402d801f1631008602a805b004226e444992972efe0d1c03e409b81f65da203ec01b1b99015602d80211372225c4488e7912290096223865f29ca237447193dd02460f34b9087ae8043026c334805b004a1f2c322857f087601f42ef85e9122a20d4006802100aa1a24476927f0f9a1e1cbab80d118b10156c278c5c8043016c03e85df106a009433480550c8a613c0108a0c80ab026c02d807d0bbe20d448a80250c8a042422386690176031c02a8a0a818f0e543228e9d0cd2613c08c407d804a10ec02d857f0c8a042404d86690d0e1fdc47588ed252e49fc3e6878d0f1201f40638915001a0a24070c6690d0e23ac94b929d03ca119c98d8f672eee594c75c822501ca058c37d87350aa1031e03e80bb00b6026c012843b0fee1d043fe8669139a613c68940258502016c04d80c70bbe24540068835021203842f481a50462257c63f8c6307a60d340128437126206f2118c8f91b4e34ac1e58dd081c30a0406381090136016c2ef8915001a20d42f480bb05de111c47c94ab00aa34ac6e88ce910ea5d94bab81230759031e03e81090d1623ac94b809b00b6031c00682890d1623ac94e88f913ea369a063c05b122a27346d9805b122a273405d84e1067e344a03ec281018e02ec04d844702121a2c475805500fa0cfc2328c6280ab4a5c94e865f1ece5ddcb298eb901c605843ab87ab2ed2251c118805501c1031e14081090176016c04d8465122a49ec06382ef867e318a140c1090502026c02d85df122a00342f281a505825f72140c1090136016c140800d122a273446e927b067e0d1468983eb19590a260128c7e85030a0493d8c63067e0422140c10908ce4c6c04d805b0d1623ac94e89f501760a04a558da68503377c33482ef19d1046633480bb1a4e343c17794ab194d042604d805b0212177c48a800d0232177c41a81a5017654fc5698afd16661744bb297572c5a57cc0918787126a059c43b8b2306da52ac574411980b604240d289c08213042404d805b017604640068465122a2734591411982322b4a0ded765256a5d5a08cc2810d15042604d8447017611ac02d865f003e06940f38109001a539498188e312ae4f9c06d94e304320464318842b061a069434086090ba245ea084c289166d026e04d805b0f9619a40de85df106a04220dec09b0f9610ec33480bb0fee1d04a1481098652347204dc66900b62cac084809b069e367430983d3069a24542a98dbd11f21d6cbca8c8b1cde24e449d867d0c2a203c448853f0d1612c42ea83a4813704241ab891501363674c0481bd1cdd026e02d801f013619f432f81e70d021fc476b963f2d3a1b94ac7841e86af0424595805b017627346ce84e1067e3432084cb2b021220d41a78356821304246e7815f80b6177c34087f112e10426595805b003e02ec0848431106a24540af8357867e347a0afd72d032e1154237865f03ce1a043f88ed72c7e563cb4e874d02be1e941ab93b3111910c602d801f034a1a042cc85df0862))) (q (ReplayFast.packedGroup 6 0x260c02dcecf0d11008603d80210baa016c04586470cd202fc41a800902ae195c2a982a117aa3f6205fc6470baa16642ef97e92a222f2c32b80cb1025022e00f81190cd220d45fd984f1885016e02d807b0042007c05d8027096e006c22285dd0ad2022c05f80c925ca23b421f40c99bb6049442292971d3254546d940bf896e009c222801f0951022e00f84b7004e310c153844511d64a5c74c9515183d016e03d80210baa007c045805b0c8e02fc32b80e1106a00242a982a117aa23b406483d5177103862ef837b1a9502fe013801b00b6022c03d80bf096e1994323807b00420d1c6228689260e049205fc4b7167e042421f405b80b6007c1a38ac08117008404597d313825fa419d801b12dd022e010808b00f6009c25b801b0bae5f246f8845d06ee113a045c01f0a7a0dc425b407b80f6022c05d846b0042038408f86470cd2068441a8157090619a441a81510aa6197432387c50baa02ec05f81e90cfa18fc28a85170d1223b4423983102461ccc2c884ad045206c412f819512fa1c54b0940bf8cd220d43238197017e257c74e968d16f102fe41a84cb2d1a02fa0d0c5df180a610c5ce411f803e14f408c8835187a2fec21b8b510bd230b460f834d07a6068443a81bc8233177c5a840e180f6022c22487c50042175433480e1106a047c32e815102ae25742a981190c8e19a42418647032e19a4b468382832f0a6454b4157803e199a0a8cb3b2d1a60b208fc0e100f6022c22487c50042175400f853d0cb2257461e8553022604660f481970cfa18fca1b85150f6e14a2089c01f158203d61828bdc81c319a403d808b0042007c05d85990bbe15f45a8968d12d62dfa03dc07b004212dc04580bb004e0b3400d87bd0232191c3a9834b25fa39ac0628907108a4a5c0ee826680f701ec04540df88c2031e3d88e70811705f404586470042031c22e8f2906c616642be833b144260b2063cd4b12265f4c21c86470cd22814bb2812302a1022e04584b7106a007c5fd80c706762b02063c01f01ea2d22045c021003e177c0be8b5080ab182486b40218116008408f866900aa191c34388ed108e5aa406380df03e6070455640df8cd2191c34388eb252e2abc5cf96911d3220d45c040c78cd2191c34388ed108e5aa447b889911d64a5c00f8113018e5e8c4a2845f100620d2063cbad173e0f3c4a2405580aa022c01080df0cd2055c322868711da10ec93f87cd0f0e0024bab88350f121e3447788430fee02ec063846b023e157c00f8ac1183e2fec5a880e1185a0f4c0df81612ece370206fc08b0042055c32286690d0e23ac94b801f01bd055e00f8c42818f19a408f801f1096055c322868711ee2264614801f018e289a0abc01f16a61234615411f81761a0401384b7023e191c74188ed108e241c0628157096e047c74188eb252e3a6447681b92f4625146cd41b9896e047c74188eb252e3a646d94157a5fa3b2cb0a411f896e199400f8157096e007c08f41578c8a1a1c475929701bf3a6460f40218116037c01081b902ad07ce05d8835088a205474141b98872191c05d81b90cd21fdc343874111da211cb548907018a2ab497e81c1ad222dfa0dcc6470cd21a1c47688472d522f2a0abc1570c8a037c01086690d0e007c5a8843b0fee1d04475929d03721bf45fd40e18cd21a1c475929d003e0e040708bdc8373007c05d88351c7e035c1c04157803e022c621413d888a0d64a6e40218042037e05d808b0cd204f406f86470d0e23b442396a902ae11744a28e3906ee4dd41e683d90f561d5cb3a8b7082af191c334868711da211cb548baa827b022c06f813d096e3a0c32380bb02ae11744a28e3906ee4dd41a083cd0f561d5cb3a8cf282af037c02a808b0c8e12dc74188ed108e60c40918907018a23dc44c927f0176009c16681770cd2007c425846f02ae1fdc95587410f0e1e346dc80b5095a0da412f97ab135d055e0458dce827b12dc7418109965611741bb8b3e81bf022c0728669003e02ec02d845d188615a435d8e3926ea0d041e687ab0eae59d45f5408b8cd20424045813d02ae191c34388ed108e5aa448380c5155a5a445bf80df0175055e00f8157136a06862308669252e1f8c0afc75b1865055e00f8c1e827b02ec01384b7027a191c74188ed108e241c06280de827b009c00d87bd023312dc00f82590001022e0848669003e05f404586470d0e23b447b884711325aa408996911442117c3878b7482272a8c3878aa08117007c045868b11ee22644dc80f4811705f404541098cd2042408981190c8e1a1c47688472d522ab4334969101062dfa08cc1130106112405d97bb003e1a2c476884717f60ce40dc4113821219a400f8a210226191c34388ed108e5aa408c846308bd046632386690d0e23b44239831120e5aa4448843903c62a6c551845d128a0d7c16e840a8227042402d845d003e2d44c1c86c8821302ec0138e7502f9039600f8ac081bf1d4c97e4055803e02ec02a8c3b021219a434388eb11da23dc94b88471132037c21c80e52d52241cbcf8e99018a2e6414380270fee5e8c3a086b525fa365a084c01f00aa30ec05d86690d0e23b447b88471132037c21c96a9120e60c4bcf80c50212128c4f387f72f464fe43a086b516f64bf45c24109803e015461d86690d0e23b442380df2f3e10e405d80270042042422e81f326ea) (q (ReplayFast.packedGroup 6 0xf444068857041216ac2d480eb0bb222ca064ca37040d031e05d801f2c0e032406387cb0fd61e8c06580d1192e3cec49292972efe324a068c10d05822cda065c0bb018e10ecb038b2b191249ec68e8747251e36ea064c46f2c0e1954b1d81450bfe07fca4287eb08221a6c316858f281a1bac3d092eb2ef5031e06580bb018e032c06492f701a5032606580d3008a032406840d3868e2cfa063c01f0b3249e406380d1868e0d0c57440cb9b9e4bdc93d8d1d008a032419c8cdc8193007c2cc929307de036c04b96372e8e259412240c788de21eca1680d2817700142cc80bb1861026e3c78649013502fe0028cf08177598405040b5800a34e2050c0052e022cf203dc0051935007e00f807b2ce2350403d9671003e028493d83251a11028603d9671003e2c6204dd6fd0f9901ee00f802900b7001468d8b3c805300146c7401f803e016c1a4807b00520d1c6a6407b8662016c00f96070b321ef41a4807a81170014b80405b800a00a42cc80a100b61fc2014cb0f0662007c01283491655007e04d808b18e2007c64b932b064a318a00fc09b0cde007c014845d1e76249494b8a6d0fc5026e014801f0116026c99581d081370cbc6af8f3b124a4a74b058d5a811700a4587808b2656348a045c01f0f96050c59b408381422cf203dc32b0001016eb308c30806b00146b24029806a31c401a802924f6007c21d8cfd0e8e4a3c6ad403580b601ec726801f0cde00d464b407b9912016eb738029803e00a45668ac91c9a2b44337803591d23eba014cb0f003e2cac726927b166e2bf43248bfe803f009c00f801724f62cfc19f8d3a804f49ec00293e1004b001459e401fa4f6094a00dc0051b95005e3f3966a80170f444914005806a0d1c00f8017005212dc002844b017603940058e9925ca24d2005c0170052001405d82cd0036002c23980251645007e01a8347006a007c323845d002e00a425b80c7006a005c014801f0c8e001405d82cd0036002c23980251515007e00f8027188500d600b8029096e00d432280df006a005c00280290176593432282cd0036002c2398025096e199434488eb252e365443f92de806b005c002802901760b3400d800b08e6009425b964d006a191c01380df1b3900d600b8005005202ecb26801f0d0259e46154027802e00a400280bb2c9a34a2012c44b2816060c1f486830b6e5c0a005c017005212dc00280bb0896002c012802702264b9449a8a72804f005c00280290176007c012800b0c8a12dc22596e9081e0452005c017000a00a405d964d0d02002cb3c84811915002e00b8005005202ecb268681004a12dcb74967900160d1c59240258176005c00282cd005259342258681004a1fbc7898f15144500963e2831b0491008671f80d6802f005c045802501c200849f68d08802f022c01280e1004e005c41a807b03e5009e010805b002f009432280170042009c33480d10882020c065809b106a01ec34387f711da1d04423927f2e1a39749558123018a1e1c6dc84a71409009e06880250192110425b8665004e191400b802101760d1c65286890e821d1447588ed11e24a5c423927f116a3a64b868e5d255602fc09180c50f0e05dca3a8db91ae6126c25685dd006a02d46618a9118e9032601280d1096e199406440d18042007c55b8347181d009601080bb0116191c01280d10cd203c458d8b952d1a342c41a8e770bbe184c63d8d711b0a03bc3d58345123e332a078c669011600840708da3004a112433480d10116191c01080bb106a25ac3a981a11b4a4b443438e73018a393a070c02116310346010802500b712dc013801b088a54546d640258116008402d80250106032c04d88351442177c5ca40cb8cd25a3202dc08b004219a404196910136288402d409b868e3402041c647004203445894025804200940be805b868e35f2012c021004e288458d4017804202ec33480170f96191404d80cb0106009414b805b1a09032e04d80170c8a19a4010801f0d0e23b4423970d019607cc01389e72d2234144e28b728197005c04d86450cd21a1c476927f2556032c3e580cf868e273a065c09b002e19a4064c02105be2c4a04dc0170c8a1f2c3348021003e02ec6088ab7131e20d434485d711d64a5c0a68347181e39dc5e981e9027a12543ab834513d221745f140178cd20084045801701062c5cb468d051a8a20d2041c0210bca175c25b8835080a5a345b94025962e0d1c6bb40178116191c334802101761a1c47588ed252e211c46180250106032c00b88350c26026a00bc6470cd21a1c476884711d64a5c01080172d2234140648d02802f2bbc00b8b168197362c6c280c987425c6204dd2cb12d61e1c1918d6a8107022c0128083003e191c334868711da211c010868108ae35f44a880ce8107191c334868711da211c010971b068e2c5a012c0250116191c334868711d64a5c0108b95080a5a341a38b73171a20d474c80831715009604586470cd21a1c4759297004202ec01384b700360b3474c809b08d6111413680252a2a39ac1a58d70804b31ec0128c728137022c32386690d0e23ac94b84b71d32009c01080bf0192026c1a38b1a8193009c3408951034502fe6b483471621022e010801f182901ee2ee85df0c8e19a42ea80bb00f6022c1a3805b1741022e32b8647094e03c203dc5990c8e19a405d8681068e) (ReplayFast.packedGroup 6 0x211494b813f11ce5a7c6b797951b0504fe06f813f01be05440dfc9cf068e270a0a8cb931b12003460a8159294504fe6c98b931b12176c2a783511ade06fc3f58469027e261c0068927182a058458c844127da614c68483cd25b904fe6c98b931b12176c0b48d8303ca19bc2a7962d041e24d449b8eaf101a04fa06fc1bf0cf636246c9815108e6278475582191b06239c07181610a9235fc3ad80de82a306fc6c48d931a820a247818ec9124e038c47381610a9235fc0a88d8285130cc44e74287ae4e5c6a142c5f903b10a06070802884db21e434240c385a65a84061831525d24bac39d426b97061312133cbe10929067e147819e84b32b84602424d85761cc2124c255057d08961128cf2848b1ea462142438d566202119c31505aa0c62118c92f051623d2114c12b1b110896675878f1991083e107962c843f1bfca60412d825204b461c4215a0aa1dbc82d420991521a6a0ffca4b16550666095819883f7158c0ff41eb8e9a17120dec583192906e625091ec836b166c2ce91208327194c3a7418d8eb6356a0c1d62725425c3a0bec43308b61c4c10583cd10a2087c0f0415b8aa6156c0ad41578cf217e446d415589e2131207ec7b101f905463af80de8243048495d4101998a0ee207cc43305d9037e06f88cf1d4d033609483c52e1901c63539752802307b40f580cd13b6008c0388067002211ac21283172a6e5d7c07c87410c7a18ac29a96cf1429004606689db03d6079c0f68023002203e43a0842508260bd4a6e82b71ca90336209846b08fa03e43a08183084a07ac209846b019a5d7c17a80dd0f72220c4cc8a7f00de01c403981010812092c1be81510eea4e84754415186fa220c06285272742003c31c8e1f03ce07a40a8854916de05540958ab117ce02144b0415599ce2b946688c4f19be02141fd4101aebe037407c8741084a104c17a81eb03ce18e4bd4978f02aa064c70f81010d9e254a080c0f90eea3aa2066c0f90e82079c06692f9000e01c40338011049a5afc0c640cd83da07a41f2810103d207ac0c1973701f21d0421281e708d601c40338011062e38140ab8edb019a03e43a0863d0c5614d4b678e2f15ae1d1c575415782a20a2c771415183d205f40ab8e5102a1064eb5f8145000e26620c1c19307ee060c3988e54832711ac209847c8307104c235847d07ee0fcc07c874103d607b41ce84250826079c4ed802300e201cc0a2818305ea4fd40c6c0cd1cae2b5a0c1c3f707e607ac0f6839d136e180c05f4145ad7e5e9c007ce2f1c420a34706400d801a003a09dc31d0329003e10a8349001e49ec09d8183064e06e209dc34924f6003c19f83330369003e93d818d29c611b410c8623260202e438f8043122a002c1a484470486097cbdd81fb001e04ec18494030c12082418e8145067e06f20c6c18d032623ea10ac34901ad082680980be801f11b422381e704125cbc10c811d001e10ac31494e4841311b422386230c622944a7242078a06010425741ff89b2235c44d41f3a2ee16748b541f186920422002c005186d07760028c6883a300146ac41c1800a27fa0dfc00509f506f60028b7c8373001458641b5800a33ea0d8c0050bd9068e0028bbe834300145c84199800a361a0cbc005169d06560028bc68307001457d417d800a2db20bbc005197d05d60028caa82af00146284151800a33520a6c005182505160028aaa828700146f3413d887a07c209ac4670cee108c49a88511d72082c3d58b68825f0be49774125afbe4a9208fc60303bd046634c850c822b32f40da918081f703ec27b4113a1c244340d3900c821b4034463918082131954958803281fb19b43f289371272203440783910b4903c63e387c903f103be174873081cb1034a9540e1800a346a06fc66d0a9e176425985a681b70664735800518de0014a6740d7800a30c2069c00518810346244977e81975f3469840458fb225a400040338016245405080450bf219e432a8032819340248c2917d1eea4512022c0a1237e01140e7963b25ee002c48a927b026a17e429680db12162a3cabd806b2d3a1d8c05dc31904a50116005891503ce028433c86550f8a4bdc28e863f0ab258ec22a8045085a1e9405d404581424bdc22a8045017714b427f404581920284b1d958f2d3a002c48a85f90cf219548df80bb038a115497b81e70f8a49ec28e863f0ab226c409a804501960fe418f83f08197002c48a86790bf20fbc3b1827901b60a44039807906320c82064c5490141031e1a38ae68177028400589150bf20a6a041c0050105026e0028dd880671fac34d401f800a36c2005d51f00162c6493d833f1a11005e33d876c801702ec00f80330692111c72696632bd6048c00b80c90016026c063948718fe0cd464b40c78066393400f84470176598c0648349002e002c04d87a30caa119c93d83b1018e032c19f8b36819708cc2cc87bd0f1e471c19b8b96813710ec66b809b19d5002e64e8cf3001636ca064d6610065031e6988f3b124a4a5cb0f8d2a8067007c06380cb019200cc0f7843b0ce2034407e88f91b4d032606587cb0fd6031c05d8d9b16563a6449a893b24fe215c79d8dc31d8a032464440cb818e02ec06580d3003e24cc0f7834701a3309c59140cb818e02ec00f82ff0656373c6cd8b2b126658ec1a6866f1d3232246e1812f075624dc49d81750a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x11c04e84732d2a581c0f8822f25b259641fb95e72cc610443de819f00020f742a486990f7a000406d81e105920524a1a833f090a1dc469882cf02a23422117c4732d2a581c117404788e65a54b03804704d50b261bb804b1205011e2a484732d2a005c33d839f0e6209e4a6e961106ee011c2568525061909e61a2833f195909ae48987bd000221fc1a082598f62335a117c9130f7a000443f833b04f1083e257837681b7244c40b95e70f35006e06d801a83cb19e49a941e380c20e8ca4441b9800e12ba0dac259000103f61a5829101f90606214818123ce168c8fa41818b3a06e2098c6550016583c48a40bf8642370a04dc0bf0a92025604a80bf0e6206040da835902ae0fcc0e781d50392083c04d87a300fa461204dc1d50392055c1f981cf041e1e8caf5892707da04c421d81e317ba30e460f87a903ca119c79d834d24c2026c492847908f65e2c53141318262310a107c64f1062154c2c08092826337c409890d883c7055c1f983ed039207540e78063041e1e8c0f18da902621e3c87e41e3839e07540e48063041e10e40f183f307da0f34230834d2f3a026c312960f08f211ec53182c9111e24f4bca8dde813707540e486790136172a107c6790c9e083c3928553047a163a0dac1d5039202fc04a818102ae19e41f981cf2bd60fb41e68cc917d6335c679834d036a5e74af0943719d506d633c96132f3a33aa0c0c09503920754a498a81036a01140c041b5812a075454094930e6207240da80bf0ca20c7c0048b3b0ea61e6a0c0c35919dd025605f81c906ca0254a57822f2b9902561b28e61012a02fc0e481d5039e018c0c08efd21b245dc135820f193207cc1b483c9000109ae0c08c970aca158c8c2884122b9092e4e3960e827f1ecc52f40ed922601141219480812b0d94398836506fe010405f81d50a4a617c07685270c5a04fc17b830d2f1e092c04a413f9dce04fa076c37f0a4a0d9402080bf30be149c135836503aa02fc076837f0ca21a6c0e4949312260114293804130be14942558381012a0e0a1c0c57907020fa43de438385ee04fa1c0d78f027e4b2c3f5437f86fe0d94398437f81da0d940ea949306ed03b61b28731017e19e40ea80ed00821494293952930be1c94135d863061a04fe516939b19460d1c56b40ed86ca07543988377266601b49ad8599040a0f3496497f7027e09ac076437786ee45ac8bb832922b90dee1ac8ae881db1d949cd80ed15b10dde1bb833506a245621bbd1690656456a1b8d60f06df18944e395e114c10db684a9093065242421b4d1770b3e44221b2c549017d0d8e8db91af065246a2107c679041e584a146c28d15be0cb4581428d868a0ccc65a422f839202fc33d821908e65974a5741f383e6442205fc025045e0fb400d8341017d08be012822f017e035c146422f81c20fe204dd5e1045d0206040809a86bf136c04d43598e42026a1abc4dd01350d4626c809a810f021c04d407f80fe026a1a7c5e101350d2e2ec809a8693135c04d433789aa026a19ac4d301350cbe268809a8657133c04d4329899a026a182c4df0135040e2fa8102836b06d4182414584fe0512048ca03012106669ed8198864b06944e840fb81f63aaa10fc4750065017602e821e840f1b8410342b7856e608a078c0f11549083e32786790126154c41887150b1e4cfc003820e8647151c30d85428643179c04d416da61a05b43eb431f902e244cb2d80088207154c527943702fe040a0dac1b52232168c924424d8a120932022c04514f50c76166844508d610aa186d86305ed0c1688a92250b3e48ca17ac0670a925bb2076c2f501da311a17ac0e901d632e2104c67904110216042809a85c32dfc19f8aac85bf14749a940798e3201e433c931c85bb33041998ae885ab15948bb412b8256370a165c75d03190b061b2809a856f194c02d42a78006562c150c51926a50a6e15c8730853334743f38d3a852f026c2479166852312cc04d4175867e0d140ba428d866e02d2144cb97167509e63d88d1284cf099c83982e320f5099e17082e5236108ae00f819507a600a20eec1ff15590226044809a838f07740ca41bd93ee026a0d1c29101350686060897883334c0401940dd87ce0e2a04dcb2f2506026c59780dd1bb61f9c243927c81bb018c3e58b2f0136066464681e90cf611b40068927185a4fb4692865104f2037449292970342354c99096b50b6200220d0c09b124e07a403183af1ba25e546cf40dd81360664646867b165e003461682790ca24fb4692892703d2018c7a6874103420ebc97e822b01ba0b0a0d0c09b165e0664646800d185a4fb4692867b04f23d343a081a125561e1c328892708da07a40318d53264216c46eb822b2d6a581c66789351762334c6bf41a18ca2249c006846d06de071c0de92fd264214d20cccb2f11f237420cbc5af0c1505362ed812b03765c62002c005032e068409881a2800b00140cc814c84571ef42978000841f4a8411585150b0d036e05a80d78106035c02d82cd01b609fc4df40d781ae01ec107803484371114bd495070dba099a06bcec901ad083e4ba814281b702fc06d802481af60f406b41bf88862b720a8d79f25ce1f4209fc1a5211e42548489097039e07ec84440df8caa502493996ed00ce086a03ec1bf1632037c03e898681bf037c5c9800d182a364c2208d892e32) (ReplayFast.packedGroup 6 0xd061178b2b06622c3a18dc69711550aae15d86e10dba1c9c1554311a3660cbc80c42f38d320dda178c41309fd0bb69d581d885c33be4776835f02310b7e9d581a2859f4ee408540598cf2522c02c8a60855740148af82a9865e45b214cd00d22ce09f6197917484df09bc81f902d06a2411a137c26f24160c14908426f86ae0d7c9214259816a484212ac7bd00023ce4123c25919dd08de80083351ffd08c61908b368457194402d4119a0060464800412b825630a20a1c05b0bf2062c1f4836f03bd04f6311862527b2172205ac351065248ba00fc22b0252007c1a681430872211443a813d06d61ba405a4143a52e5e540a1422797722ab40ca8021124e23e45af4021832a008411386750011089e1138b3a804300845dc421b84de08c2010c0210a920652010c66d0522008410d41c78ca2258a010c02116be054e47c8aac804300340e38ec11e06038c5568bcb16a20cfc3ad8b7f064622ec407927f12723d3496f8faf0e82054c0108b8884370a449d5821b046e281c006854b1d823c0c071875b24520c8ca1a88bb244a49fc5e58b510eea3d3211bc21b046e08fe34c854a846f02940ce806305224eac7c290b510420ebc170421b8522086a113c33f16fd086e9d59174841f11ac166844527be1254bbd80112c0a4b4417986bd055104be243820f2c2a300c52b812f084e2aba097c12f068e2a5a097c4350cee580caf982ed01c605841e6812f068e5ec40ee420f820a20843b486372135068628c8588825f04bc5518343153106363c182cd0ea6114c18d831082a31034a3f413997922a8c19f8b76825f0d145b3411fa09e0d44817411986a23ff2088c27905ee275c0f840ef9b7603ac64440cb819642b485a832b2175032e06590ab06a242da065c329066a42ba064d045209e0cd481d40c39ffe0ca47fe40bd813600ecae14031a5b2110c20b981f0712052c09240038036035c02380c301960fdc077803106fe19e406480032e720b1c15f86a70e3202740518227041d000e00d80c30196011c06b80ef00620dfc06480030716044415580bc82230fdc05788bd1076618c08c81bc8193030c065804701ae0dfc4c49735017b04143b484070eca063484d403187ee4c8c05787bd05f219e44c4827d0062091c097870901461a3408f95cb022e1704082804900463f3c34b80bc80630fdc3de898904fa0be499196c7058a00c405180c9095e536c1bb40c981923adc12a40ef8036032c1fb9323015e1f9c06b80ef00021ef417c97450ef25ee433c93f30c9e154cb948709029636642c782a7057d03be00d80cb07ee02bc3f380c301ae1eac1bf80ef02221054221838b0f4504461fb89890cf202bc3f3847d083a0e2c3d197df2e7208fc3768f810f3e1a342ac933f0b9103be1fb80af0fce2624077934b130903be3d197df024a4cbc051868d070e0af206dc22506e9032e06180da81931ef4af28553019218ec48240c98f7a154c32786790c7e032416f851b01c903263de85530cf2193c31f815705f24b6407740c3803611ac96c9659019211f420984150196193c06183410cf2154c31f838b05f203be9f985190b19030e065801b08d6032423e841508265374077965901ae011c0888123018600243de82cf00020f7425a833f0ee2344c59c8c628187193c23586791312154c31f82370a3a030406141118036032c23580c9015e537407792d908ea035c02381db03c2058404b809d022259bc19f8bfb0532342463187170add0446418981317d1032e00d846b019203bc96c833f29ba02bc23a8bfb0532032c68440c981de006c235965925b20bfc06b83f70136044422282cd04360d0433c8a6302721e8c0a881d900b225fc11280c921b9054622282cd08d6298c1fb81c52eb21734ba5878105e2004418e413982221114166801b08d64b64b2c83f70682298c06b8151038a0e0409c4151859a53ecbc7852705e504461fb801b08d6596496c80d7034204440a885b51b6a5ee41c1838b8cf2040a1c1c01b2cb20fdc1a0415190620d02088c1a107ee026c00d846b2cb24b643d1815101ae011c80483750222588c9ea906c83430fdc04d80ef003611acb2c92d9038a0e0409c87a320120dd4088880720d904e60e283f70136006c235965925b2035c09c8149068219e404982f905e24fcc78481a106e90e061fb809b003611acb2c80d70f0e05441a0867901261634b0984e50e2a149c1c98fce868300243de834082a30fdc00d965925b20542077c01b08d6596496c80d71c9a111cae895af0f46598c04d80ef02a30d1411240efa01245f42a4852706be458a06bc0ef0c06022c077860301ad03be077815101af035c19f80b482a303bc0a88699015d0dfe1998d4282a317e40a880ee86d312bc0de415187ee0fb40a88a81068300041a2825882a3205c00480af2cb20fdc23589108017002c48a40ef86ca0d04117815107de0994b5780ef0e121c1cb3a4151811617e40a84365868a0d1c66e434181161a642fc89131dd245d41a382911b750cee19d83350652485a19dd2490656483216ec3f50135067e1a59180808f011c0cf822e84d740040889066845f0d1c1998d4c8343193c2a99613034218fa0f8c3470519067e0238133008e39ac06dc34505b9011e023801b867e0d1c00d404788e65a5402380db1cd6581c0a8c7bd00020d1c43f40db802e)) (q (ReplayFast.packedGroup 6 0x2862fc837080b71ef4087405180d2014202ac2cd135a0c5201ac7e70211001602a802502ea009419980250382016c00287dd059a00d202dc05500b605d4012405b9d96020a02ac99501410016050847101b2016c0068159000a5a7c09d8054821f0a2400040c3aa3e00ca05ac3430519014632780a7145217c44f240438e6200ac3944039807202d412c8335240500e690592430656489a016d223247e0cbc82d402b805600e439394350ee2464a015c02d00862bf436e86e3005600b4012804300a2299c57e4043805a1c9c01c80c305661d1c16c80250dba1b7c59f87e7008500e635387270186131401686dd0dbe009401c923905b60ca4927869924cd00e639386dd0dc200ac01680c305661a9c2628025007202bc34c8065286a050492692370652486a01cc7270dbe1b7401680c30566009401c95010326010e021825280731c9c36e86e1005600b406186a7098a009401c91eb23ca0ca48f8869923f100e636e80c305661fac01c91d905fe0c0c9f4926480731c9c36e86e10dc6030c15986a7098a09fc8ec921f2476471401c8f408187030c01680248187043c34c80c30e4e4ccc370817104fa40320b8c5d5116d043e39380c32666074a061c02b0e4e05c2016c6e10e4e00b4061823b0a9645249998067021d08ee061802d05664522061c02d0e4e152c37086a70d32030c15984c5227a44ec194913881871a64061913d1ff20d7c89c40c38d324ccc061410f821e40320e9c6e10187030c80088b702e70cbc8b440c381860d7c19b915881830e6400040b9818202e429a4039807220120b8c6a705d1043e13e88b6819f00e4252406780ce0cdc1af920680cf40ec194902e806f0cbc916402d84ae1c9c01586e30dc21b7436f802d006e095c15e80af2142152ca80865100ce017433d80470d366134b76948f02e636e430580cf2d3e147c8fd405da7aa234429a4043a86a1fac27f840d259900de393854b0d3200ac37182bd006e010c02e80c700cb11ac23e943525990176393854b00565374028c1930fd5010e6c88105045e39ac09940378d4e1c9c01586e3057a1314370836c805b095c393854b01c600b49748318805b038c4cb8f03045d00ae36e82bb00a200ac016810f200900b60288037060200b201bc6dd00560ac48a0402d8dbe1b74015918b00ca09fc36387270dbe1b7437182bb006e00acabc98370b320ac4028804300ba00b40b884a5113a1dac7b58703047505c613f87270dbe1b7437182bb056200dc0328051005660dcabc86a7267e010c780855f0ace05c4768911b219e074c4ab977d0c1e0de4c2c851d2b9d05c603285670abe09fc39386df0dba1b8c15d8037005655e4c1b859905620144353933f00860174370823f02e246e48748f1706de074c4ab918d07ce0e8c580423f90b61dac030823ba31a3c5c8bc41718abe00b4353933f002616643638fc504760d743c581e3231a170c78b85bd1f3e09c483f851d02e1078e38181e280bb3fd4829903f1e2e4634029c7030eee078a021c6ab0d8e0d7c80a901f1fea414c01c8561094a22743b5805d07520184828839525c64632015c05100ca00dc15882bb0dc609fc154802b1fee3fe4512929b055500ae15486e30e4e00ac11f913480570144087805300ca00b4154827f144a00ac42d8863034a1dac9a7805100ca00dc158827f0556452434c804285571a9c3558f6b07521c0c1ca886500010aa603280370e4e1aa4154835f0ee23d148bd42a980ca0aec37186df0d8e09fc7fb90012012158401c837480a3019401b95650e4e01441af9095006e0aacab282b1211a1dc415442abaaca1b7484c42a9806e1c9cabc805100ca55943718f1706de4fa4852908b218e0b8c4e9405180ca00dcab282b105761b8c36e86df0e4e1a9c363827f1fba3f6c7f08fe30072289442d88630ed64d3c99f8051094a1d2ca1e85611fae0dbc1884065806e1b8436e86a922be1dc47a29160805700acb688a58806f0194370803722b1019637082bb006e3ff41558727066e0aa4370803711421dc439386e10dc600dc032827f06ce50d48d543678056296442d876b1e820ccc01242a9806e0aec3708ffd22b21b74370803722be00dc37186e1224e1b8401b806504fe00ac52c885b0ed63d044c882ff27d2488a032c2b1227100de3938037065e0ac489d8727006e0cbc371827f05520dac8b7806525362642154c6dd0e4e0aa401b4065944a44a201bc2bb006e3ffa021c7270d8e010a01bc727065200dc03282bb05623fe2021c60f0abe129201bc89d10b600dc15d86e30dba1c9c363827f06ce00e47138a250476555c2528917207e0d747ea855f03a6255c0ac8c6100861474305860f0caa008c34789ee86cf0aec7fb406584fe1c9c37182bb00ca0ca401b876b1e8250f417f93e9202e0c4601c82bb0dba1c9c363827f27d2410482881d3144a218c9a784a50abe183c34c905a806f0ac415d86e30dba1b7c393827f06fe00dc1b38311206e40848298a592786216c3b58f41287a0bfc9f4905686ff3fb47f58fe91fde019401c8a5910b61dac7a0943d05fe4fa47f8436786fe159c15d86e30dba404481a836705c61d621bfc567006e0ac415d86e30d8e09fc252889d114e1dac4048873201e01947a0943d05fe4fa480b4375a5fe29621b7d565056250d418c436b8e4e50d21a6d46d2c01) (q (ReplayFast.packedGroup 6 0x8cc2a9851905b1060e04c805d014606ec76481852d2a313418a840d0aa6060c3f540cf819e47a2065c407020a032a02ec1b1013207ec10281bb039e084c15680a3012e0274084818b00ba264c1a0405d898a042414e813f2fbe0d043e9805d19210a766e18347166d084e051809d040a06ec1fb81db130216fc03181ec839f028c04b935b013a06ec0e781c305a6156c011821304e24ccc15f82a3020a101c16590c3217e0d448584213813a0b4c156855b01464ccc14e821285a7070c0518205037625da156c0a3037608142a9931f038625ca151c2d32a6e53741569668853b49ecae3815c85070c9c58741fb8362026405181b783760dda0d8c0990056028c394870b22b20264051802b0e521c2c03a82ab0e0e06ec1b181c305660aec15c803304fe06c400090d5227645341cc85631b5106c68e791e7235a43cc914922b1c324a6c5d740c182120ba204cc0c106e206ec034806d013200cc1b68376819f477c1a891e681830dc404d81bb034a0dd404f803d0182033c87690eb21de52341a890f0819f1664067914b03f6453a067c73122a103060dd809b06ea00f40ed809f006600fc1b88599034a033ca4585c7291a0a0c1bc80c1036e25ec70c886111b245dc2b181b0836f0d840fd829d27162184442913d05460002060c37922ba456c0db80c122710de686c90d706a2434a141c28321c6439c1a890e48507449c89681fb2255033e01f9129007a43540dd8371013e00cc1bc826122b21b6c89d91690506158c70c8863269e033a1bcc09b013e06ec164437580f602a21b8c20503760dc4392952886e3092c1b7912906e20dbc04d914c86e3081c1b7916b0376010404d8371053a0dbc0e184fd2a5200cc03591052aaa44ea1b8c4fd2b850dbe020806d09d602a21b6c5cf0e1208141f84213818e084a1b5d1e1066a477a0f6c10903da4b3a1b3c205008601d42284363808601d452042a387320f8214ad231066e412201ac29505460d8a002c03500090c6e18d800480b301640024325aa020012028c05100090a16142800485e70bcc00241318262001218ac37100090c46c228004861b298400241e583ca00120e3c1c700090c0e33a800480f301e400242ff861a001217ac2f500090826104800481bf037c00242f19d8200120abc15700090ba6b07800481f703ec0024135826a001200bc01700090b6e499800485b3241400242c5916e001215bc8db00090ac64b180048557261400242a99d560012140c58d000909f644f800484f320c40024271924e001212cc6a50009095ec2c80048497618c0024245acb2001211fcf03000908ee94f8004846b3b6c0024233abca0012116d607000908aea578004840b19e400242018d2200120f5c68f0009074e2f8800483a317fc00241c18bfa00120ddc5f90009068e2fb80048333193c00241958c0600120c9c67b000906463f3800483171a6c00241778d3200120bac697000905c634a8004828f1a4c00241438caa0012084c6510009041e35384ae81d3091403e40e1800a152403140d5864a1b12069c3df164d022e28681a281070b34b0e92d080f71524002402988d24a44a8a402583765c32002c0050049006e1488912800b001400d8194804f111c72680d4803f31b44454005803e01ec0458083000a0034140835d02121fa200fc08b003e020c01387e9089258bc0ba80830fd21124b1780e1068a25ac0bb4027840a0bfc074876903a2041a00fc0e1034a020c3f887e90052009c00f80d282130694069801f0501012615e82c5009259ca013c7e7004d0356981950311c6035408b93e70046062400540a18a9e176c40f403b84f2080457e40338066028408487f108d21e9a019c0a100c600ec0c586790bf21a5c01980930322246cb098a61007a051c31a81370332149c09e83768067028434b85f900c6062c0ef822d07d20fb43988033028605c42fc81d90cf229840d1863513d604da0b8c0a10bf2062c0ec81df07d20fb401981432eb21a5c33c960700c600ec99f87b70fd65a0496581372c0a324412941438bf2062c05081df07da19e401d85530b1a149428c87eb05e20c6a09ec73107de00ac06c40a1814257940b840a1831602842a585f90262583c125828503be04f40a187b72eb24cfa050c18b0142152a08fc30506be4862087c11f208904261f687f081b301d41ff872881270fbc04d40758e6200ac977403b8a9600ecb2f80d900e900ee087803b0fd501d62a585f900c6062c03a87a28077152c08485f9021e062c3e987d5012607040c1819300765a742628a60830701040c1403b8ab6152c2fc81932bd200ec0ae891b07de02f20e0c54b0bf2062c0ec822d147e1cc42c597592d3a4cfc0d140938a96043c2fc86790ca61f4c0c585530126584c3c987990f6e21acaf0933303f2077c28a8919076608cc3b441938a9617e4031818b00eb28fc03a964a821f043c041417180360092087d5e502e20fa408787a282e305c42fc946a82e317e40c58370828f08acb07818b0bf20fa40c885cf0f6a359c0a395950fd5051e0f582b680eb062c2fc867907d206442e586390c6a173c1b881471ace4f5c1c2945d00ea0fa43b48171077a0eec0358a5308fa094a0b8d703197610643f5873f0469055688b859f248104ee1a58b36821f194cb0740d98be219e40c583ed308a50dc0ef871502a9) (ReplayFast.packedGroup 6 0xa040d08527028a35720ccc10302120ba423d81bb040a01ec1f683f707e603840ab96090332000c1bd89c3248e412c1af92148333042402585270a32396409b41038182040a0a5c2cb2135040e0dd81df0312078408b80e1040a23ec03d810302920262081c15d009602ea060c3f3279a01a616582e30ed208fc203909a806301ec08182df00c600c425681d10296066406082dd03b60afc034823d028e1464293863f0b0e155c1c680231e3e1faca9b82e3ae4a0412081c0310a4a5dd2060c14b03a2076416f8063018200c4256814705c6026604c810285c74eac0bfc0b902fd0b7e06081d10296066417482df05ba0bb416c42df8332074417480c12552524c16cd18123120cd48ba40c1806207440a582df25520afc16c80c129260ae4472838f0012467c0008f3523010b7e1fa873085b300c40a581d12552076c15f82b900d20e3c11e8579028e146418d4031829607440cc931f0b2618b43ce818b05b20b7416f8731057200c43f542df85b2052c0e893a32926066498f862d05e6062a16cc1d102964e8c0f081d907ea1cc416f42d792260adc00442d58286079c083852703f909ce79f807281bf037c01e89f1309a08aa135c26b04e502760e9809c8517154c1b3828a85a705a456942cf80162b02139c2f704e5082619d8209240a0d4491941658f7a2e5c067c165019d0afe0f080412b850ace0dd837284e709cc57e4125824a02ea06bc0d700b50ab60738d910455069e0098007095e1aac28c81a68557382408342a385662f4418c40d381a62b8a150ccf722190a7610b821908e6597214dc51903050a5605c9002851701ec0e980ba84cf145428b81f9097e008a101c55303a6066410288710e4a02a20e0d7fd07f906b60e881c1035a07040e880ad02ee40320d6c1ad155a021c5b741e39e2629320d6c089010a2ba208dc2f704ce2bf2083c0e102e207ac02585830a4e146410181830d56041c08d81bb0ab9069e2ae81828167401405981a722da0cdc8bc41a782ee463a083c04b023624a4c0e40b380fe047c802835723050206084818a80ff01fc08380b32666457c04091d505160a5499991d502123c04921851901ee46340d393ab063e167c88f41a78e063c042cc82050c7e16fc88f83a300c221b441f88e128e60b5c87d858b24b502068af807f020e3c04c1b9349000e0204c0541079f5a3dcc37082ea816701fc81690470dc2389478098372692001c25780818a32079203fcf010e3a01fc8168e25052a40fc05990530b163fbc084851901ee4ccc8c6901f0102166410282a70c7e06b42df88d31fe902ce7128f010166463407bc1090a320d32059c295207e389438e8f0102121464999901f0102166410282a70c7e06b42df80531fe9020618f93ab0b3e3fd203fd15f052a457c1828107010a01fc04080b3266647441028599060a3e7c0448f010212146431f946d0b7e463488d81e3034e1ddc87a858b249d02ce26391d10df24eac6a894df2236149c85e924d20fe0c1c05980f6820f0c1438e8295020e131c65b84c723a24eacb008d512236463429390bd00c20b3c83f4107860a0a547cf8f01040a0a9c8dc829f05424ccc8e8852720fe08142cc8f9f1e02042428c863f28da16fc8c6911b07460184436886f107e2074a39810b21ea42f4025810707250a56780823683734d040dc84c084c706ec0e8823b268206e635381b8846f05c40f58519046e060c2d68223a682130400997e484130cec915416582ca40e419a904c82cb0cdc182923282c750d410440f781ee058c0b2870081ef088c3fc87c310de20b4131816701ed09be03594e884c30a5492242138aa60d9a104c7710059081e1098207041108de0cc81eb0ae6060a119c26f0ee2484c1af90488427081c92e42098ee64992103c7750ee2497a02ad33300a9046677c83351de502ee08c80bb06ae0c148ad41fb806e047e3858042821f043c08f924b06ae483a0dbd189201a0d5c8b34067a2ea019c1958349205d060e070863e82ff400c8bb833722d5019e827832f243100de033920f006e4112039c1e9045608640398d5108e653442d940cfa08649241a4922a817702ec08c40b18162033a092c4c506ed032e1988ad8817745dc1af915c817308dc182834922d10276102819913c9025e02e84b10376042403d80390aa621c418882ab00c6026201cc205037600cc04e82b71d92025401c81c30176098414d9435024a0e3c0328003020a270c0a08b0f23b60c04862409587ee025201cc09d006608140dd82b700ba12c41f883631d92025c001803929ba032a01cc07115fa00e43a38b3e816302c48f7832923c502c6258832b06d5027604b803300ba12c40dd80bb04c20d8c03a836700861cc40e1806902fe08243128707013a260405880b90fd61f4c09f829c8177025c02e84b1036d02c64d780ba812f010404b84af00660be204cc205130217040f64097812e01049509627040e017425881bb0b9e070c14e809921b20b548c24099866a1dd48bc40978a4e08140dd8041095e1a9c363958b2c4e081c019805d09624ba417c83f1150a070c4c095c30162025c00185d0812f09fc23a81a5012e496484191c100060b8c4a04097866a46ec8f983e321ed01761028099013a025c051805d047a060c0d88525054e149c25786a7098a0bfc1338afd039f318c47c8d2a8363)))) (q (q (ReplayFast.packedGroup 6 0xc41558525046a00a4bf580af03820402014c525046a00c403d82ab04fe01a40d6824b009a00e40df802880d300c413f803580f602b2018c07b006a09fc034978f0062562a034c039006a009c13f8731011600fc04980812b8500d601a804d84fe01a201ac027007200d402685270115013601a802704fe020403d80bc806b01ec01c804d0102024c013827f057e00d4058407f82220232026c02701161494001827f05ee00ea01cc07b2666047c13f80392fee25fa01cc11f05f5005605682030071003e13f94670a4a003c00a827f06de4cccb7181090a4e01fc125804d04a228ec38289d7035a0394a5382790c5a35449d5831f16160874b6e834f03b2208203fc0150a4e146413f836f093601fc999821b0212355417b82a505ca02d45d48319040a4d4c31f84af0b7e039cb0240b584fe0f041968aec802b4ccc13f836f0d4e1bbc99f8393002a01dc18c80a904e2101a007c00f0d523d12007d35b000e004ca6f8205266609fc1b7821b095e099c0079352815309fc05a40a38fd609ea04fd77d291d026e2cf80528127072402340818386011a013c17701020734013819503a2024c04f958b058e07440ca809f2b16024c00181bb1226026c04081cd004e45d40d9829119d1027e049809b004e06540de40938376026c0408027032a0744398804300ea00ac359870d053207ac0b8980b0126001cb6a409b8102065479f4093829e0a6a040c195010204f40dd80d68103009c0ca8177010206dc0ca8262810305dc013819500bb020480640278396009a019c0470006017413f8033032a0d643989003010e0d0c595403380ba09fc02381df03b200cc1be95812f1e01ec05d4033808e077c02e827f012600cc18685cf0efe01a41db8f388067017413f804700664da479c403380ba024c13f948b00f600ca049c04700ba000c48980931e724c6488081f3053e3fcc7ff859d2001024e02e827f0e6213bc02e827f000603b2040d189069245d202ec07b0006017448981bb040a0204023800300ba244c0dd81df050a038410281750186049c1b187eb07ea02ec4f585250a32162cb87813708264d4a02ec0470b3201740ef81d702ee06542ea8f13201a041c162829906ae60dc8c4405d8b32049c1f7805d068e016a023c07b008d01760018b2b0093096c6444047808e12c402e9492808f008c03180270006051c0ba8097122601240f9804505e6046402381db01261ef2024c0970006244c01380750089011e28c863f0342591a013c177004701ec0708027008e0424011809b03a207540f580490a021efc04f952900d610840d34049808e01d4024409f85fa4a4cb2281ec8137000c0238913292602568c091750b3a443202cc1552459008e02394930006008a024d493052d011e0dd805d05d212c42a6402780060d02011c91305420002001c023015e05dc0014023800605c41f981d10046096411a82452b1e5a74372841b03f21dec0134023800605dc0e8819500460fcc1fb83ed012a073413880470e62041412e87a301b62ba2023c7311cce09dc13a86a7000e0da2011c46b048a008a013c1eb0a36060a011c00302ee564c00181772bce11acb2b96150046009c0ea80ae804f000c0e88195004e00a411d93190d4e093c12a40298f4605dc014918522e20d24806402993860894043900c804711ac001819500861cc4a1a870d259a598a00bccad19e62fac04d95048007000c00b80232a2a11141418afc8047009c001805a802f000c0118059004e11ac23e8411005208b411f827d002e0a24147809f00820304104402980460164235847d0822000ca6e8afd279a011c0a883170052581497480a300ca0922023c02300060164a6e8afd004e02bc0c8800b005209945918ac11666048459f402986722ba2001c0270046016403d9493009211ac23e84112e2e0304001802904ca0b240544029804e008c02c804908d6011c0018029285a4a8a060c043286a1c34b34404982661114a8a80028047030401181030092009c06788bd2f1e0952067c023019e01ec08d40cf80f6012408b8023004e1ef40674117804e040c024814709ca537c292820680470fb4057814702060fb40f096612bbe012c0ef811702ba15ec0c380232a2a10540f6411b8092009c26382d700060592067c0cf00060a22081c0490116009c98c810307da51f42648028820701240458027020601ec5d44103804e1ef4024808b263222f43b481030006050482c9251244201ec1af4103848e0d14144409b99e61d1c65640998d565db2024c04901320fb4014870d00f6010a04cc04f00d2009c1fb804900f6010ca1a870d00ca0b2c0018289247a416419b925080d301ec3984049804e1ef4384802707da54540f081df088a0efc02482430e550126aef8048809f13bc08f4027809e01ec3988069009e01ec39883f703760d8c1b380430e1a156c1098039004e0af4b5981e080d354dc034404f812e013a02cc3f70135013e08183ed07ee03840dd8205021201ec02c81d90312013c04582e10b7e4d6c001863f06f6146c11996dc809f055c08183f301c201640dd81d901321e8c0c48109040a01ec1f683f70a4e1494ac58519009e060c2df800304d6046c1bd89c3066e412a04cc1bb040a4e8c256809880b3040c0dd820507da0fdc1f980e102ae07140cc8553286e052402c82f927e6) (q (ReplayFast.packedGroup 6 0x82a01ec0471656011444983430d6a0f3410289132dd2119c3d5803d10ae24ecb0f9653163e2cb4571403d801e119c0c986630079011600784670326198c0224047868e096a022d29d007b082c019c161006500ee0b0801d808e077a007c00f0046081448996e91b4e23e4591400f80460814489800f1d7224ec42b801d02a62ee2007c00f040a064c3d5803b00f20f1c6598355078611bc1a0403b807601140b080232be6064c2e8834701dd00ee01d803d212600ec10289130b36425201ec03b0079011610289130f5600ec0078193008a01343b482cb080e012c2d190b8809b552cb3b80d48097064c3b482cb080e422a022c7ab001e081448981eb030100ee0078205032604149d49605014a0114026830f06260c2453f804b074e552cb3b808300750136022800f040a064c05283c700970814071802312263d9c42b893b1d32580c3ad8da6808b1eac0718f89004500f610090a08047064c644819303dd003e03d800f040a182c0119837292606e405d4023828e0814007860b0326244c026824d00ea0b04022898b3015003e03d800f040a064c46294930045003e01e814700f6003a01ec1eb007a064c102819d076a029403d82051226064ca1a8319153a0d3c2039094807b08140c981eb007a129c9d58022807b08140c986230c5a163c03b808a806f2c8c0b38ad280575e1c0cd402996562b0471b8b368047051c02b401383e202a4065828c800f156400d4001800e011c000400f800e024c000c001155a0d1c19f833317562dfcb0a8b888003008c0008007221a06940568013001e0abc0d280ad04fe0a5c4a1806d2dda46248a4913523261bcc8384013834a008c0008007002600f413482968027004c8864023800e44340118029034a02b415d80128053001c02380ad057602bc01481eb055a02b415d80af025e01c2014c1090316064c0144023800e020401180ad057600f4c26822b015e00a609781388047001c04080ad057600ac15c803d04d261341378001015e455c8b391752292428489a986101b20cfc0ff4013a2ae06a4870400f81260ad40564001800e008c003882900021494084818b040a025418f4001800e010401380a700d602b413f943100c644340008f130a3205c40f58027149a065c0c1400180c607ac0138f13149a182c2cc91490002014c8cb4007a21a003c01381eb02e2001c35980130556149c08981fd003600a48c496cf023e01d438680370c6e1d6c0738aa7169604bc0434037a1fe477491f9269282a416a014c00f00261c7401440138026462408f82988027003c2ea80592019001e007817103d6009c2ea8063008600dc0338393042e012c089918900b238cc260933f03a6095c00980072efa1474494405986ae0b12025d189155a2ee45af80eb21660d5c7f24037801e010c014c05d1e2608da007c063221a00dc0878029001e3ea4822924b069248b402592570a3214942939333016642048e9829300c221a4437934d103a08e408591bd2182092c0f28d50809741141a4922d1f520162007c037001e012c0648305066e48d2025c04b021e016603180f6809738cc1828fb8801f00a401b810f221a012c2cf808d040a173c2e694370ab2092c29285270166003c950800726664d6c02c8215209d016618291c3210a475c36a82e70355003e025859f001e043a025d05f060a498a007c00f2666012c18291d700a64982025d05d0136408a014c037021e018c88681a5022a162c0258059069e0c840d78029209e0324719905d040a0a9c07b85250d96406c82f85cd286e02cc19282210dea1ddc6f8815b0e860d743c84059821e018c7d4904524aa492c1a48089245a1494059876f24a61a84a6f91d301ee16640299256806f01642588037014604542c5804b30160c44014834f00e5028e02c80a306c60234039c07300ea495a051c059221a16741b1808d922601fe001822680b307ec2928109023e0d8c03a8059063d01ce2d1859b223901c601380ad286a0a8c129402d840a050c01380df00c601cc0bb807105aa019ca1a8c03005901ce2dc807280e3018c0d280df040a050cb3582d500e209cc0334071a4f6069406f8043023e01c40b180b280ef01dc9f5406983ce149c72c94b5089a0684185404d809a0b6202bc04d122600e403f824b0a4e149402b8913025e0234148922d24760d2c0348c96811b067c5da407f809a244c01c85250a4e015c097807f22ea0a445a58aa7010f02ac5bc407f922600e47938ed317720a4491d91b520fa01a41738b5680d3119c148961f236a41f449d82e710ae2a6cb058b7680af0d3c8c0404d804e182c031803903d605dc0f1403986ee05dc14b40318f7a06d2014c91304b2002200dc07b04fe1cc40148069007202e40468087007200c40348029009a022c292852700fe015c28c8e231c4240f400d81e512260d3c5dc408d80620234556401b9c4240cc0f2801a811b00a41ac804d00c600e4034808b0a4a149c03f80570a320224702903d03ca0d3c489407f811609fc03f405785fe022a026c07b2ad601a4014803901161494293804d25fa1c6a026c069005200e403d8031009a18dc1ac876904c101360348029007201ec044807b052900a601c8069009a00a403d81bc8053013413f81ad00d200c4084852502ee092c01494070146100402b816c805309fc0d6824b02ee) (ReplayFast.packedGroup 6 0x30a40f4821902c200acb4f804b025602fc012402b804e244a014c0050026003493d8ae680230014008927b05de0014008927b00520cfc695402991f20012008c005002200a46f488f9193900a600280f5000a4fb40e74011800a004c0248005002237a46198c9319b65b9c6ad4011800a23e43ad801101c6265ca6e93df05a24bac00d8c5280230014008909b068a1da409382d129b9004600280e12752041400894dd063a083c97583452d0a049a013c34f073e0a448ba817722d100761548769059602da00ac7eb0089004e1a3800480170b0402780ba800b003c013803108ea042401e807b00162ccc01887c503d2001400a80e3001e002c00981e9000a085c94084710096016a00ac45d08ea00dc3be89130a1e0792009c005045a05ec02d400b966600c423a802b000a004c569803100162c6419e895515f9002e018977f127a22641a1893b10ae19cc0c78ae9067a08343878afd01c61e0c59140058016001400a801d00522ab410f8030805300bc0188029012e373451c977f0eb60cf4444893515f22fec1e68847005900be018927b0052025c599803115825dfc49e8899126a211c339875b086603e41a18331079a00b464b8ae516122c5c4d5870f164100b6325979f03ea2b2c091962914b900a65548aa7152a034454f401d805249ec0058005002a00a4016801d152a2af40198a5c803b19dc0138029006210cc00e8b31154e192c04b803302f90076018875b14ba22241a18161079a00740178a98805b00c4198834315924b0c5624015802a00a60fb8030802b0054018845d24f600a43ad867301f22b0200ac005001601ec4e5803108ea0f5c1ed83df004e00b49618ac501a6005402f8a5c805b2b2c58889ab15b500a659889e3157900160028013801e009c0188475021200f2002c00f00165a7c03d8005006211d40ff823100260b6c07381610051004e002802700f608c40a0876922f50016007800b004e00c423a810900f6062c3f58aad13c2025c0028185005a0acc14e87fb02ba0fd4009402f806211d49618a9c805b061400e400b80f62ccc59d866f0eb60a44018977f1272203c29f85110c3e185401b893508ea002c015802d086605e456984332efe24d442380f3067a297490481f502de00bc411402d9676002c167803a80172cec018807b001611740a087690cde1f8c49c880f005a0cc4583402d801e2cec337806303d2009c08482910a7e143c31f8223027648a2005c07b0016003c239839f167600c433780e7055205840718037166200b41a5854f045a2a1c58f403785225dfc3ad8939101e0c8a016c0310866009c5538b31069e02840b9814c801701ec59d802d045a002c55c8abd157e1d6c023402d801e039c0b08109004e062c03d803108ea2cec01682db0fd500b63378a95157a2afc1a782912efe153c466402780a6009c59b8031009a068c01b802d16662b04143977e809b003c026803700b611c4b7f803108ea0d0c19e834115d2063457e4053801e01343e2803703d200c40e981ad00a615d402d84712dfe4c840c681f680a700c402692cb03ed009e0138aac809b013457e927b0062009c5568b33167e2b040298b3712ce3ab2029cb3f006e013457e927b158219340138aad006211d42ea81d3035a2cec029874100ae2c641cb834116465f1c07d40578c9a009c55685d508ea03740ee8b2308b205ac29898271d861e1c69b4053983a12d4062812916320cc49608b0e809b0cf40184037804e00c423a804d00a6244c0e98aad15a62cdc59985d12c5a580c01b833d126a02443f58afd108e13845444053804e00ea026c02703462cec01dcaad00762b4a01ec7eb031500c60188b2b166619cc3ad804d15a65a7c178800d16762cfc560803d14262bf495d8925252e5ad43ef885d161d00f60268ad305e22cfcb4f8b3b007a000c55681ad166e22e4aef8b18809b00f452e816102ee014a01ec00f00062ab403d82b70ba2038459f804d16765a7c5699603007a0c8459b809d051601a409a8ac0807b013459d969f15a601ec0718091007a05841b1835b06f645da01ec04d16765a7c01e404d966619cc2e8807b00062ab41a78291009a2b4c0b4962d126e24e4406880f1af1013603d8b330522000c556834f0b321744234839f24521da497594d30036247c57440378002058452e40319656000c0268aad15a600dc018405380f60002026c00d15820bc459f84411646000c556805b00f609c40f4804b166631dc59b404b801e01440e981b10515011e23080fc8043000c0104045804e0ac200ec0270039001600281308057119c22e8acc804743741368228801f08140118b3b0012003c19f83031a69008e0c9802b02c2008c01ecb3314ba2b4a015c1eb005500ee0b4803194ba2cca015c023040a003c03f819300560b4c883402b840a003c01d807e80470814007807f03d600ac0188023220e00ee03d834e806300ac018800f07d6000c01a800f028e07ac102810d00fd00ae01881eb001e000c1028193033a02941da83eb005600ec18c92e927423cbc03d817e8077064c3b48997029500c60a380af001d008e0078003040a064c018400f8046003c0c984070596580a007c205001e002c489804716565ba419e803b17f62ae44d58343156100ee0228893008e2cac0078467004e198c35a83cd007a3ae449d88570076))) (q (ReplayFast.packedGroup 4 0xaa422982cd011e0474120825e80030004001c07b000a0bc400380032bbe5a7c004846d001a009c1a78de91866360c06693ed19d2284c6954003800e0bc4138800d000607a400b800b0029005e007800500f60144042804b201a00240bb834f2001005600181590f46005409690dd01d210e400b97192f9a21146f4963d1b65005e6f88ddf003e36a200ac7a30006056460a8d931ade01f4326802280170384002800f03d208fc236827100de0bc40038019021200340018015002e54dca5d965d29720b0c03d800a8033000c13f801b0d66026445280fe802b110c001928d002a006c35586b30d720d4c0788018802b2fac6798ce919ae33ac2208c768017000c13881e92d3e0bc4003804b08da08fc00681c70016005400e80348017001404294350042002c80090072fae1494190815f05964bf46f893ed1a610086021870d0e62000c6c882bb00c90076001801505ea027cc268d91008200fca9b812505e61e8c35386b100aa04fc3aa8a2d1a610056007810901c205fc05d85bf2b11001e007823f01c60bc42368271001a000c0f48bb916a22f2c010810900f65a7c02580e1173a2f04be684610efa2e4c287928d0c7e001c5b740018052004c0848001002a2eaa000c07b003a004c6e7802504221fac0004025800a003c04281a51b76) (q (ReplayFast.packedGroup 1 0x8d4292875b23261cdc7a2942100f600e2001c00511f2001400180131b76064422496e72bda356a001c0110003000c0008005001e08bc063836501ce) (ReplayFast.packedGroup 0 0x80130006322464980110322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37137 : (runProg 6 (evenMask 217) (s37137,get4 s37137 0) p37137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h63 h64 h72 h80 h88 h102 h103 h104 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s37137 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3324,(R (R Z6786 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z721 u80 80),(R (R Z4357 u60 60) u124 124),Z7735,(R Z721 u80 80)⟩,⟨(R Z1465 u124 124),Z5104,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2283,Z5966,Z2283,Z2283⟩⟩,⟨⟨Z156,Z3581,(R Z7021 u64 64),Z156⟩,⟨(R u24 Z990 24),(R (R Z4682 u60 60) u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1655 u80 80),Z5258,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2435,Z6142,Z2435,Z2435⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3793,(R (R Z7293 u16 16) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨(R u24 Z1154 24),(R Z4814 u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1859,Z5432,Z1859,Z1859⟩,⟨(R u49 Z2589 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z543,Z4055,(R (R (R Z7473 u16 16) u64 64) u80 80),Z543⟩,⟨Z1349,Z4964,Z1349,Z1349⟩,⟨Z2176,(R Z5626 u103 103),Z2176,Z2176⟩,⟨(R u113 Z2934 113),(R Z6566 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3366,Z6815,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4439 u103 103),Z7764,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1494 93),Z5136,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6006,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z183,Z3635,(R (R (R Z7081 u16 16) u64 64) u80 80),Z183⟩,⟨(R u24 Z1006 24),(R Z4739 u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1735 u38 38),Z5314,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2496 49),Z6196,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z455,Z3866,Z7386,Z455⟩,⟨(R u24 Z1202 24),(R Z4842 u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u102 Z1957 102),(R Z5465 u103 103),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u56 Z2647 56),Z6374,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z563,Z4138,Z7496,Z563⟩,⟨Z1377,Z5002,Z1377,Z1377⟩,⟨Z2205,(R Z5680 u103 103),Z2205,Z2205⟩,⟨(R Z2994 u124 124),Z6638,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3430,Z6865,(R u65 Z65 65)⟩,⟨Z921,Z4515,(R Z7796 u64 64),Z921⟩,⟨(R u29 Z1510 29),(R (R Z5184 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,(R (R Z6042 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z233 65),Z3707,(R Z7157 u64 64),(R u65 Z233 65)⟩,⟨(R Z1038 u88 88),(R (R (R Z4765 u60 60) u72 72) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1812 u103 103),(R (R Z5337 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2519 113),Z6254,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z496,(R (R Z3963 u60 60) u124 124),(R (R Z7418 u16 16) u80 80),Z496⟩,⟨(R u24 Z1218 24),Z4905,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R Z1999 u40 40),(R (R Z5518 u60 60) u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2734,Z6434,Z2734,Z2734⟩⟩,⟨⟨(R Z591 u16 16),Z4211,Z7553,(R Z591 u16 16)⟩,⟨Z1407,(R (R Z5039 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2231,Z5733,Z2231,Z2231⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6688 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3493,(R (R Z6886 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z960,(R (R Z4580 u60 60) u124 124),(R Z7841 u64 64),Z960⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5217,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2365 109),Z6094,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3737,(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z294 u72 72)⟩,⟨(R u24 Z1107 24),(R Z4789 u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1840 u40 40),Z5376,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2551 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z512,(R Z4008 u72 72),(R (R Z7449 u16 16) u80 80),Z512⟩,⟨Z1321,Z4935,Z1321,Z1321⟩,⟨Z2150,(R (R Z5574 u60 60) u124 124),Z2150,Z2150⟩,⟨(R u63 Z2807 63),Z6524,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z617 u80 80),Z4288,Z7690,(R Z617 u80 80)⟩,⟨(R Z1437 u60 60),Z5074,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2251,(R Z5821 u103 103),Z2251,Z2251⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6743,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3328,(R (R Z6790 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),Z4361,Z7748,(R Z746 u16 16)⟩,⟨(R u29 Z1475 29),(R (R Z5112 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2291 u124 124),Z5974,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z161,Z3591,(R (R Z7038 u16 16) u80 80),Z161⟩,⟨(R u24 Z994 24),(R (R Z4699 u60 60) u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1659,(R (R Z5265 u60 60) u124 124),Z1659,Z1659⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6156,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R Z352 u103 103),Z3823,(R (R Z7301 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1186,(R Z4819 u72 72),Z1186,Z1186⟩,⟨(R u104 Z1863 104),(R (R Z5440 u60 60) u124 124),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2603 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z547,Z4083,(R (R (R Z7478 u16 16) u64 64) u80 80),Z547⟩,⟨Z1354,(R (R Z4976 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2180,(R (R Z5635 u60 60) u124 124),Z2180,Z2180⟩,⟨Z2953,Z6578,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3378,Z6841,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4458 u60 60) u124 124),Z7778,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1498 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),Z6016,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3642,(R Z7106 u64 64),(R Z190 u72 72)⟩,⟨Z1017,(R Z4744 u72 72),Z1017,Z1017⟩,⟨Z1753,Z5320,Z1753,Z1753⟩,⟨(R u113 Z2507 113),Z6210,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z471,Z3875,(R (R Z7402 u16 16) u80 80),Z471⟩,⟨(R u24 Z1206 24),(R Z4852 u72 72),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5482 u103 103),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6388,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z568,Z4167,Z7525,Z568⟩,⟨Z1385,Z5007,Z1385,Z1385⟩,⟨Z2212,(R (R Z5690 u60 60) u124 124),Z2212,Z2212⟩,⟨(R Z2998 u124 124),(R Z6650 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3454,Z6870,(R u65 Z69 65)⟩,⟨Z926,Z4529,Z7821,Z926⟩,⟨(R u93 Z1530 93),Z5196,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2335 45),Z6062,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z261,Z3716,(R Z7169 u64 64),Z261⟩,⟨Z1042,(R Z4770 u72 72),Z1042,Z1042⟩,⟨(R Z1817 u103 103),(R (R Z5349 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2523 49),Z6266,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z500,(R Z3986 u72 72),(R (R (R Z7422 u16 16) u64 64) u80 80),Z500⟩,⟨(R u24 Z1222 24),Z4910,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R (R Z5529 u60 60) u124 124),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u102 Z2768 102),Z6442,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z599,Z4227,(R Z7566 u64 64),Z599⟩,⟨Z1411,Z5049,Z1411,Z1411⟩,⟨Z2236,(R (R Z5740 u60 60) u124 124),Z2236,Z2236⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6700 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R (R Z6940 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z969,(R Z4628 u103 103),(R Z7851 u64 64),Z969⟩,⟨(R u93 Z1580 93),Z5225,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6106,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z308,Z3756,Z7210,Z308⟩,⟨Z1127,(R (R (R Z4796 u60 60) u72 72) u124 124),Z1127,Z1127⟩,⟨Z1847,(R (R (R Z5394 u60 60) u103 103) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2555 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z519,(R (R Z4020 u72 72) u103 103),(R (R Z7454 u16 16) u80 80),Z519⟩,⟨Z1329,Z4945,Z1329,Z1329⟩,⟨Z2157,Z5587,Z2157,Z2157⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6536,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4314,Z7699,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1442,Z5081,Z1442,Z1442⟩,⟨Z2260,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2260,Z2260⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6750,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,Z6797,(R u65 Z24 65)⟩,⟨Z767,Z4378,Z7754,Z767⟩,⟨(R u93 Z1486 93),Z5120,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),Z5986,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z165,Z3613,(R (R Z7072 u16 16) u80 80),Z165⟩,⟨Z998,(R (R Z4723 u60 60) u124 124),Z998,Z998⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5285 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2467,Z6172,Z2467,Z2467⟩⟩,⟨⟨(R u24 Z365 24),Z3847,Z7346,(R u24 Z365 24)⟩,⟨Z1192,(R Z4826 u72 72),Z1192,Z1192⟩,⟨(R u45 Z1886 45),Z5447,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2613 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z554,(R (R Z4110 u60 60) u124 124),(R (R Z7484 u16 16) u80 80),Z554⟩,⟨Z1358,Z4986,Z1358,Z1358⟩,⟨Z2185,Z5645,Z2185,Z2185⟩,⟨(R Z2970 u60 60),Z6588,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3392,Z6849,(R u1 Z41 1)⟩,⟨Z883,Z4475,Z7783,Z883⟩,⟨(R u29 Z1502 29),(R Z5166 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z6024,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z194,Z3649,Z7133,Z194⟩,⟨Z1024,(R Z4752 u72 72),Z1024,Z1024⟩,⟨Z1765,Z5327,Z1765,Z1765⟩,⟨(R u113 Z2511 113),Z6224,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z478,Z3880,(R (R Z7407 u16 16) u80 80),Z478⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z4876 u72 72) u103 103),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u102 Z1968 102),(R (R Z5491 u60 60) u124 124),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2679 u120 120) u124 124),Z6412,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z575,(R (R Z4180 u60 60) u124 124),Z7534,Z575⟩,⟨Z1391,(R (R Z5018 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2219,(R (R Z5699 u60 60) u124 124),Z2219,Z2219⟩,⟨(R u63 Z3018 63),Z6660,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨Z88,Z3462,Z6874,Z88⟩,⟨Z932,(R (R Z4543 u60 60) u124 124),Z7828,Z932⟩,⟨(R u93 Z1534 93),Z5203,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6074,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨(R Z270 u38 38),Z3722,(R (R Z7188 u16 16) u80 80),(R Z270 u38 38)⟩,⟨(R u93 Z1077 93),(R Z4777 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z5356,Z1822,Z1822⟩,⟨(R u49 Z2527 49),Z6276,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z504,(R Z3992 u72 72),(R (R Z7438 u16 16) u80 80),Z504⟩,⟨(R u93 Z1286 93),(R (R Z4918 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2107,(R Z5543 u103 103),Z2107,Z2107⟩,⟨(R u102 Z2779 102),Z6496,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z606,(R (R Z4244 u60 60) u124 124),Z7613,Z606⟩,⟨Z1415,Z5059,Z1415,Z1415⟩,⟨Z2240,(R (R (R Z5765 u60 60) u103 103) u124 124),Z2240,Z2240⟩,⟨(R Z3183 u61 61),Z6718,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z126 65)⟩,⟨Z979,(R Z4643 u103 103),Z979,Z979⟩,⟨(R u93 Z1591 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2395 45),Z6114,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z317,Z3761,Z7242,Z317⟩,⟨Z1140,(R Z4801 u72 72),Z1140,Z1140⟩,⟨(R u104 Z1851 104),(R (R Z5409 u60 60) u124 124),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2575,(R (R Z6313 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z528,(R (R (R Z4038 u60 60) u72 72) u124 124),(R (R Z7458 u16 16) u80 80),Z528⟩,⟨Z1336,Z4950,Z1336,Z1336⟩,⟨Z2162,Z5596,Z2162,Z2162⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6548,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R Z692 u16 16),Z4320,Z7713,(R Z692 u16 16)⟩,⟨Z1450,Z5090,Z1450,Z1450⟩,⟨Z2269,(R (R Z5850 u60 60) u124 124),Z2269,Z2269⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6760,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3352,Z6803,(R u65 Z28 65)⟩,⟨(R Z773 u80 80),(R (R Z4411 u60 60) u124 124),(R Z7758 u64 64),(R Z773 u80 80)⟩,⟨(R u93 Z1490 93),Z5127,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),Z5994,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z176,Z3619,(R (R Z7077 u16 16) u80 80),Z176⟩,⟨(R u24 Z1002 24),(R Z4735 u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5300 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u104 Z2478 104),Z6182,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R u65 Z440 65),Z3854,Z7377,(R u65 Z440 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z4835 u60 60) u72 72) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5457,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2617 113),Z6352,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z559,Z4116,(R (R (R Z7488 u16 16) u64 64) u80 80),Z559⟩,⟨Z1369,Z4995,Z1369,Z1369⟩,⟨Z2189,Z5658,Z2189,Z2189⟩,⟨Z2989,(R Z6600 u64 64),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3413,Z6854,(R u1 Z45 1)⟩,⟨Z906,Z4496,Z7788,Z906⟩,⟨(R u29 Z1506 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z6034,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3680,Z7141,(R u65 Z221 65)⟩,⟨Z1031,(R Z4756 u72 72),Z1031,Z1031⟩,⟨Z1789,(R Z5332 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2515 113),Z6238,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z489,Z3884,(R (R Z7413 u16 16) u80 80),Z489⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z4887 u72 72),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1990,(R (R Z5500 u60 60) u124 124),Z1990,Z1990⟩,⟨(R u113 Z2714 113),Z6424,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z585,Z4195,Z7547,Z585⟩,⟨Z1396,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1396,Z1396⟩,⟨Z2224,(R Z5727 u103 103),Z2224,Z2224⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6670 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,Z6879,(R u1 Z92 1)⟩,⟨Z941,(R Z4560 u103 103),Z7833,Z941⟩,⟨(R u29 Z1554 29),Z5212,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2361 109),Z6086,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z290,Z3729,(R (R Z7196 u16 16) u80 80),Z290⟩,⟨Z1095,(R Z4785 u72 72),Z1095,Z1095⟩,⟨Z1832,Z5361,Z1832,Z1832⟩,⟨(R u49 Z2531 49),Z6284,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z508,(R Z4000 u72 72),(R (R Z7444 u16 16) u80 80),Z508⟩,⟨(R u93 Z1299 93),Z4923,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),(R Z5561 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 Z2793 56),Z6512,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z613 u80 80),Z4258,(R Z7626 u64 64),(R Z613 u80 80)⟩,⟨Z1424,(R Z5065 u103 103),Z1424,Z1424⟩,⟨Z2244,(R (R Z5780 u60 60) u124 124),Z2244,Z2244⟩,⟨Z3207,(R (R Z6733 u16 16) u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,Z6965,(R u65 Z130 65)⟩,⟨Z985,(R (R Z4663 u60 60) u124 124),Z985,Z985⟩,⟨Z1639,(R (R Z5244 u60 60) u124 124),Z1639,Z1639⟩,⟨(R u109 Z2409 109),Z6130,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z323,Z3765,(R Z7277 u64 64),Z323⟩,⟨(R Z1145 u88 88),(R Z4806 u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1855 104),Z5424,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2579 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z538,(R Z4043 u72 72),(R (R Z7469 u16 16) u80 80),Z538⟩,⟨Z1345,(R Z4958 u103 103),Z1345,Z1345⟩,⟨Z2170,Z5603,Z2170,Z2170⟩,⟨(R u113 Z2921 113),Z6558,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z715,Z4332,(R Z7726 u64 64),Z715⟩,⟨(R Z1461 u124 124),Z5096,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2275,Z5954,Z2275,Z2275⟩,⟨Z3319,(R (R Z6780 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,(R (R Z6787 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z722,(R (R Z4358 u60 60) u124 124),Z7736,Z722⟩,⟨(R u29 Z1468 29),(R Z5107 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2286,Z5968,Z2286,Z2286⟩⟩,⟨⟨Z158,Z3582,Z7023,Z158⟩,⟨Z991,(R (R Z4683 u60 60) u124 124),Z991,Z991⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5260 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6146,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3794,(R (R Z7297 u16 16) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨(R u24 Z1155 24),(R Z4815 u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1860,(R Z5435 u103 103),Z1860,Z1860⟩,⟨(R u49 Z2590 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z544,Z4064,(R (R Z7474 u16 16) u80 80),Z544⟩,⟨Z1351,Z4966,Z1351,Z1351⟩,⟨Z2177,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2177,Z2177⟩,⟨(R u113 Z2939 113),(R Z6568 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3372,(R Z6817 u64 64),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4442,(R Z7765 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1495 93),(R Z5140 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z6008,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z187,Z3637,Z7082,Z187⟩,⟨(R u24 Z1007 24),(R Z4740 u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1736,Z5316,Z1736,Z1736⟩,⟨(R u49 Z2497 49),Z6198,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z459,Z3868,(R (R Z7398 u16 16) u80 80),Z459⟩,⟨(R u24 Z1203 24),(R (R (R Z4846 u60 60) u72 72) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5467,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2652 u60 60),Z6378,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z564,Z4151,(R Z7500 u64 64),Z564⟩,⟨Z1380,(R Z5004 u103 103),Z1380,Z1380⟩,⟨Z2209,(R Z5681 u103 103),Z2209,Z2209⟩,⟨(R Z2995 u124 124),Z6640,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3434,Z6867,(R u65 Z66 65)⟩,⟨Z922,Z4516,Z7818,Z922⟩,⟨(R u93 Z1527 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),(R (R Z6044 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z244,Z3708,Z7159,Z244⟩,⟨Z1039,(R Z4766 u72 72),Z1039,Z1039⟩,⟨(R Z1813 u103 103),Z5341,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2520 113),Z6256,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z497,(R Z3974 u72 72),(R (R Z7419 u16 16) u80 80),Z497⟩,⟨(R u56 (R u24 Z1219 24) 56),Z4907,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R Z2000 u40 40),Z5522,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u56 Z2736 56),Z6436,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z593,Z4215,(R Z7556 u64 64),Z593⟩,⟨Z1408,Z5040,Z1408,Z1408⟩,⟨Z2232,(R (R Z5735 u60 60) u124 124),Z2232,Z2232⟩,⟨(R Z3051 u127 127),Z6692,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,(R (R Z6932 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z962,Z4583,(R Z7842 u64 64),Z962⟩,⟨(R u29 Z1567 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2382,Z6096,Z2382,Z2382⟩⟩,⟨⟨Z300,Z3738,Z7205,Z300⟩,⟨(R u24 Z1108 24),(R (R Z4791 u72 72) u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1844 u40 40),(R (R Z5379 u60 60) u124 124),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2552 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z513,(R Z4010 u72 72),(R (R Z7450 u16 16) u80 80),Z513⟩,⟨Z1322,Z4937,Z1322,Z1322⟩,⟨Z2151,Z5575,Z2151,Z2151⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6528,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4302 u60 60) u124 124),Z7691,(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1439 u60 60),Z5075,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2253,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2253,Z2253⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6745,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R (R Z6791 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),Z4362,Z7749,(R Z747 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5113,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2292 u124 124),Z5976,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z162,Z3594,Z7064,Z162⟩,⟨(R u24 Z995 24),(R (R Z4700 u60 60) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5266,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6162,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z354,Z3830,(R (R Z7305 u16 16) u80 80),Z354⟩,⟨Z1187,(R Z4820 u72 72),Z1187,Z1187⟩,⟨Z1864,Z5441,Z1864,Z1864⟩,⟨(R u113 Z2604 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z548,(R Z4092 u103 103),(R (R Z7480 u16 16) u80 80),Z548⟩,⟨Z1355,Z4979,Z1355,Z1355⟩,⟨Z2182,Z5636,Z2182,Z2182⟩,⟨Z2956,Z6580,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,Z6842,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4459 u60 60) u124 124),Z7780,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1499 93),Z5146,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),Z6018,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z191,Z3644,Z7128,Z191⟩,⟨Z1018,(R Z4746 u72 72),Z1018,Z1018⟩,⟨(R u102 Z1755 102),Z5322,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2508 113),Z6212,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z472,Z3876,(R (R Z7404 u16 16) u80 80),Z472⟩,⟨(R u24 Z1207 24),(R (R (R Z4856 u60 60) u72 72) u124 124),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6406,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z569,Z4172,Z7527,Z569⟩,⟨Z1386,(R (R Z5009 u60 60) u124 124),Z1386,Z1386⟩,⟨Z2215,Z5691,Z2215,Z2215⟩,⟨Z2999,(R Z6652 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,Z6871,(R u65 Z70 65)⟩,⟨Z927,Z4534,(R Z7822 u64 64),Z927⟩,⟨(R u93 Z1531 93),Z5197,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),Z6064,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z264,Z3718,(R Z7172 u64 64),Z264⟩,⟨(R u29 Z1044 29),(R Z4771 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,Z5350,Z1818,Z1818⟩,⟨(R u49 Z2524 49),Z6268,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z501,(R Z3988 u72 72),(R (R Z7434 u16 16) u80 80),Z501⟩,⟨Z1254,(R Z4913 u103 103),Z1254,Z1254⟩,⟨(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),Z5535,(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120)⟩,⟨(R u102 Z2770 102),Z6444,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z600,Z4231,Z7582,Z600⟩,⟨Z1412,(R (R Z5054 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2237,(R (R Z5744 u60 60) u124 124),Z2237,Z2237⟩,⟨Z3158,Z6704,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,(R (R Z6941 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z970,(R Z4632 u103 103),(R Z7852 u64 64),Z970⟩,⟨(R u93 Z1581 93),(R Z5227 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),Z6108,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z309,Z3758,Z7238,Z309⟩,⟨Z1128,(R Z4797 u72 72),Z1128,Z1128⟩,⟨Z1848,(R (R Z5400 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u113 Z2556 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z522,(R Z4023 u72 72),(R (R Z7455 u16 16) u80 80),Z522⟩,⟨Z1330,Z4946,Z1330,Z1330⟩,⟨Z2158,Z5591,Z2158,Z2158⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6542,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4316,Z7700,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1444,(R (R Z5085 u60 60) u124 124),Z1444,Z1444⟩,⟨(R Z2263 u60 60),(R (R Z5840 u60 60) u124 124),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6751,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,Z6799,(R u65 Z25 65)⟩,⟨Z768,(R Z4392 u103 103),Z7755,Z768⟩,⟨(R u93 Z1487 93),Z5122,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),Z5988,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z166,Z3614,(R (R Z7073 u16 16) u80 80),Z166⟩,⟨Z999,(R (R Z4724 u60 60) u124 124),Z999,Z999⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u104 Z2469 104),(R (R Z6173 u16 16) u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3848,Z7351,(R (R Z375 u16 16) u40 40)⟩,⟨Z1193,(R Z4827 u72 72),Z1193,Z1193⟩,⟨(R Z1894 u38 38),(R (R Z5451 u60 60) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2614 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z555,(R (R Z4111 u60 60) u124 124),(R (R (R Z7485 u16 16) u64 64) u80 80),Z555⟩,⟨Z1359,(R (R Z4988 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2186,(R (R Z5650 u60 60) u124 124),Z2186,Z2186⟩,⟨Z2978,Z6592,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,Z6850,(R u1 Z42 1)⟩,⟨Z894,Z4476,Z7785,Z894⟩,⟨(R u29 Z1503 29),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2321 109),(R Z6026 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3651,(R Z7136 u64 64),(R u1 Z195 1)⟩,⟨Z1025,(R Z4753 u72 72),Z1025,Z1025⟩,⟨Z1770,Z5328,Z1770,Z1770⟩,⟨(R u113 Z2512 113),Z6228,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z483,Z3881,(R (R Z7409 u16 16) u80 80),Z483⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R (R (R Z4880 u60 60) u72 72) u103 103) u124 124),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u102 Z1969 102),Z5492,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2680 u120 120) u124 124),Z6414,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z579,Z4182,Z7536,Z579⟩,⟨Z1393,Z5019,Z1393,Z1393⟩,⟨Z2220,(R (R Z5705 u60 60) u124 124),Z2220,Z2220⟩,⟨(R Z3023 u60 60),Z6664,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,Z6875,(R u1 Z89 1)⟩,⟨Z933,(R (R Z4544 u60 60) u124 124),(R Z7829 u64 64),Z933⟩,⟨(R u93 Z1535 93),(R (R Z5205 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),Z6078,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z281,Z3724,(R (R Z7192 u16 16) u80 80),Z281⟩,⟨(R u93 Z1082 93),(R (R (R Z4781 u60 60) u72 72) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1826,Z5357,Z1826,Z1826⟩,⟨(R u49 Z2528 49),Z6278,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z505,(R Z3994 u72 72),(R (R Z7439 u16 16) u80 80),Z505⟩,⟨(R u93 Z1287 93),Z4919,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),(R (R Z5548 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u102 Z2780 102),Z6500,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z607,Z4247,(R Z7617 u64 64),Z607⟩,⟨Z1416,Z5060,Z1416,Z1416⟩,⟨Z2241,Z5768,Z2241,Z2241⟩,⟨Z3195,Z6725,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3547,Z6950,(R u65 Z127 65)⟩,⟨Z980,Z4651,Z980,Z980⟩,⟨(R u93 Z1593 93),Z5235,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6118,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩⟩,⟨⟨Z318,Z3762,Z7258,Z318⟩,⟨(R Z1142 u88 88),(R Z4802 u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1852,(R (R Z5415 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u49 Z2576 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z530,(R (R (R Z4039 u60 60) u72 72) u124 124),(R (R Z7459 u16 16) u80 80),Z530⟩,⟨Z1337,Z4953,Z1337,Z1337⟩,⟨Z2164,Z5598,Z2164,Z2164⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6552,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R Z693 u16 16),Z4321,Z7714,(R Z693 u16 16)⟩,⟨Z1451,Z5091,Z1451,Z1451⟩,⟨Z2270,(R (R Z5854 u60 60) u124 124),Z2270,Z2270⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z6764 u16 16) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3353,(R Z6805 u64 64),(R u65 Z29 65)⟩,⟨(R Z774 u80 80),(R (R Z4412 u60 60) u124 124),Z7759,(R Z774 u80 80)⟩,⟨(R u93 Z1491 93),Z5131,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2303 45),Z5996,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z177,Z3620,(R (R Z7078 u16 16) u80 80),Z177⟩,⟨Z1003,(R Z4736 u72 72),Z1003,Z1003⟩,⟨Z1712,(R (R Z5304 u60 60) u124 124),Z1712,Z1712⟩,⟨(R Z2484 u80 80),Z6184,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z441 65),Z3855,Z7378,(R u65 Z441 65)⟩,⟨(R Z1198 u88 88),(R Z4836 u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5459,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2626,Z6362,Z2626,Z2626⟩⟩,⟨⟨Z560,Z4126,Z7490,Z560⟩,⟨Z1370,Z4997,Z1370,Z1370⟩,⟨Z2197,(R (R Z5660 u60 60) u124 124),Z2197,Z2197⟩,⟨Z2990,Z6630,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3417,(R Z6855 u64 64),(R u65 Z62 65)⟩,⟨Z907,(R (R Z4502 u60 60) u124 124),(R Z7790 u64 64),Z907⟩,⟨(R u29 Z1507 29),Z5176,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),Z6036,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3682,Z7152,(R u65 Z226 65)⟩,⟨Z1035,(R Z4757 u72 72),Z1035,Z1035⟩,⟨Z1799,Z5333,Z1799,Z1799⟩,⟨(R u113 Z2516 113),Z6242,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z491,Z3885,(R (R Z7414 u16 16) u80 80),Z491⟩,⟨(R u24 Z1215 24),(R (R (R Z4891 u60 60) u72 72) u124 124),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1993,(R (R Z5506 u60 60) u124 124),Z1993,Z1993⟩,⟨(R u113 Z2719 113),Z6426,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4203,Z7548,(R Z587 u16 16)⟩,⟨Z1401,(R Z5034 u103 103),Z1401,Z1401⟩,⟨Z2225,(R (R (R Z5729 u60 60) u103 103) u124 124),Z2225,Z2225⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6672 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3488,(R Z6880 u64 64),(R u1 Z99 1)⟩,⟨Z957,Z4568,Z7834,Z957⟩,⟨(R u29 Z1556 29),(R Z5214 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2362 109),Z6088,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u102 Z291 102),Z3732,(R (R Z7198 u16 16) u80 80),(R u102 Z291 102)⟩,⟨(R u24 Z1096 24),(R Z4786 u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1833,Z5368,Z1833,Z1833⟩,⟨(R u49 Z2532 49),Z6286,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z509,(R Z4001 u72 72),(R (R Z7446 u16 16) u80 80),Z509⟩,⟨Z1304,Z4926,Z1304,Z1304⟩,⟨(R u109 Z2122 109),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 (R u56 Z2795 56) 63),Z6516,(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨(R Z614 u80 80),Z4260,Z7627,(R Z614 u80 80)⟩,⟨Z1425,Z5066,Z1425,Z1425⟩,⟨Z2246,(R (R Z5786 u60 60) u124 124),Z2246,Z2246⟩,⟨Z3208,Z6734,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z139,Z3569,Z7004,Z139⟩,⟨Z986,(R (R Z4664 u60 60) u124 124),Z986,Z986⟩,⟨Z1645,Z5245,Z1645,Z1645⟩,⟨(R u109 Z2412 109),Z6132,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z340,Z3769,Z7278,Z340⟩,⟨Z1146,(R Z4808 u72 72),Z1146,Z1146⟩,⟨(R u104 Z1856 104),Z5426,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2586 49),(R (R Z6324 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z539,(R Z4044 u72 72),(R (R Z7470 u16 16) u80 80),Z539⟩,⟨Z1346,Z4959,Z1346,Z1346⟩,⟨Z2171,(R (R Z5605 u60 60) u124 124),Z2171,Z2171⟩,⟨(R u113 Z2927 113),Z6560,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4340 u103 103),(R Z7731 u64 64),(R Z718 u80 80)⟩,⟨(R Z1462 u124 124),(R (R Z5099 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2277,Z5958,Z2277,Z2277⟩,⟨Z3320,(R (R Z6782 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3326,(R (R Z6788 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z724,(R (R Z4359 u60 60) u124 124),Z7739,Z724⟩,⟨(R u29 Z1471 29),Z5108,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2289 u124 124),(R (R Z5970 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z159,Z3585,(R Z7026 u64 64),Z159⟩,⟨Z992,(R (R Z4684 u60 60) u124 124),Z992,Z992⟩,⟨(R (R Z1657 u80 80) u88 88),Z5261,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6148,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3797,(R (R Z7298 u16 16) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨(R u24 Z1158 24),(R Z4816 u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 Z1861 104),Z5436,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2591 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z545,Z4070,(R (R Z7476 u16 16) u80 80),Z545⟩,⟨Z1352,Z4968,Z1352,Z1352⟩,⟨Z2178,(R Z5630 u103 103),Z2178,Z2178⟩,⟨Z2942,Z6574,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z35,Z3373,(R Z6838 u64 64),Z35⟩,⟨(R u49 (R u1 Z849 1) 49),Z4444,Z7776,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1496 93),Z5141,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),Z6012,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z188 u72 72),Z3639,Z7091,(R Z188 u72 72)⟩,⟨(R u24 Z1008 24),(R Z4741 u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1737 u38 38),Z5317,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2505 49),Z6200,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z460,Z3873,(R (R Z7400 u16 16) u80 80),Z460⟩,⟨(R u24 Z1204 24),(R Z4847 u72 72),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5470 u60 60) u124 124),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2664,Z6382,Z2664,Z2664⟩⟩,⟨⟨Z565,Z4162,Z7516,Z565⟩,⟨Z1383,Z5005,Z1383,Z1383⟩,⟨Z2210,(R Z5682 u103 103),Z2210,Z2210⟩,⟨(R Z2996 u124 124),Z6644,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3451,(R Z6868 u64 64),(R u65 Z67 65)⟩,⟨Z923,(R Z4521 u103 103),Z7819,Z923⟩,⟨(R u93 Z1528 93),Z5193,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),Z6046,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z247,Z3710,Z7167,Z247⟩,⟨(R Z1040 u88 88),(R Z4768 u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1814 u103 103),Z5342,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2521 113),Z6258,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z498,(R Z3976 u72 72),(R (R Z7420 u16 16) u80 80),Z498⟩,⟨(R u56 (R u24 Z1220 24) 56),Z4908,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R Z2001 u40 40),(R Z5524 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u56 Z2745 56),Z6438,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z594,(R Z4223 u103 103),(R Z7560 u64 64),Z594⟩,⟨Z1409,(R (R Z5044 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2233,Z5736,Z2233,Z2233⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6694,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,(R (R Z6935 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z967,(R Z4623 u103 103),(R Z7845 u64 64),Z967⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5222,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2383 45),(R Z6100 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z302,Z3739,Z7208,Z302⟩,⟨(R u24 Z1111 24),(R Z4792 u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u104 Z1845 104),Z5380,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2553 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z515,(R Z4011 u72 72),(R (R Z7451 u16 16) u80 80),Z515⟩,⟨Z1323,Z4939,Z1323,Z1323⟩,⟨Z2152,(R (R Z5578 u60 60) u124 124),Z2152,Z2152⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6532 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4304 u60 60) u124 124),Z7692,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1440,Z5077,Z1440,Z1440⟩,⟨Z2255,(R Z5826 u103 103),Z2255,Z2255⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6747 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,(R (R (R Z6792 u16 16) u64 64) u80 80),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),Z4363,Z7752,(R Z748 u16 16)⟩,⟨(R u93 Z1484 93),Z5115,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2293 u124 124),Z5978,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z163,Z3595,(R (R Z7069 u16 16) u80 80),Z163⟩,⟨(R u24 Z996 24),Z4704,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5274 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6168 u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u24 Z356 24),Z3842,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u24 Z356 24)⟩,⟨Z1190,(R Z4821 u72 72),Z1190,Z1190⟩,⟨Z1868,Z5443,Z1868,Z1868⟩,⟨(R u113 Z2605 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z550,Z4094,(R (R Z7481 u16 16) u80 80),Z550⟩,⟨Z1356,Z4980,Z1356,Z1356⟩,⟨Z2183,(R (R Z5640 u60 60) u124 124),Z2183,Z2183⟩,⟨Z2964,Z6584,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3384,Z6843,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4462,(R Z7781 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1500,(R (R Z5154 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z6020,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3645,Z7130,(R Z192 u72 72)⟩,⟨Z1019,(R (R (R Z4748 u60 60) u72 72) u124 124),Z1019,Z1019⟩,⟨(R u102 Z1756 102),(R (R Z5324 u60 60) u124 124),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2509 113),Z6218,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z475,Z3878,(R (R Z7405 u16 16) u80 80),Z475⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z4862 u72 72),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5486 u103 103),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2677 u120 120),Z6408,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z573,(R (R Z4178 u60 60) u124 124),Z7532,Z573⟩,⟨Z1388,Z5010,Z1388,Z1388⟩,⟨Z2217,(R (R Z5695 u60 60) u124 124),Z2217,Z2217⟩,⟨(R u63 Z3011 63),Z6656,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3458,Z6872,(R u65 Z71 65)⟩,⟨Z930,Z4536,Z7823,Z930⟩,⟨(R u93 Z1532 93),(R Z5200 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2339 45),Z6066,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z268,Z3719,(R (R Z7173 u16 16) u80 80),Z268⟩,⟨(R u93 Z1070 93),(R Z4773 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,Z5352,Z1820,Z1820⟩,⟨(R u49 Z2525 49),Z6270,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z502,(R Z3989 u72 72),(R (R Z7435 u16 16) u80 80),Z502⟩,⟨(R u29 Z1255 29),Z4914,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,(R (R Z5539 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u102 Z2777 102),(R Z6446 u64 64),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z601,(R (R Z4242 u60 60) u124 124),(R Z7587 u64 64),Z601⟩,⟨Z1413,Z5057,Z1413,Z1413⟩,⟨Z2238,Z5745,Z2238,Z2238⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6712 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3503,(R (R Z6943 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z971,(R (R (R Z4639 u60 60) u103 103) u124 124),Z971,Z971⟩,⟨(R u93 Z1582 93),Z5228,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2393 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z310,Z3759,Z7239,Z310⟩,⟨Z1138,(R Z4799 u72 72),Z1138,Z1138⟩,⟨(R u104 Z1849 104),Z5401,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2557 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z524,(R Z4024 u72 72),(R (R Z7456 u16 16) u80 80),Z524⟩,⟨Z1333,Z4947,Z1333,Z1333⟩,⟨Z2159,Z5592,Z2159,Z2159⟩,⟨(R (R Z2839 u103 103) u127 127),Z6544,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4318,Z7703,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1445,Z5088,Z1445,Z1445⟩,⟨(R Z2265 u60 60),Z5841,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6755,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,Z6801,(R u65 Z26 65)⟩,⟨(R Z771 u80 80),Z4395,Z7756,(R Z771 u80 80)⟩,⟨(R u93 Z1488 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),Z5990,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z167,Z3615,(R (R Z7075 u16 16) u80 80),Z167⟩,⟨(R u24 Z1000 24),(R Z4733 u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5290 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u104 Z2472 104),(R (R Z6174 u16 16) u80 80),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R u1 Z408 1),Z3849,Z7364,(R u1 Z408 1)⟩,⟨(R Z1195 u88 88),(R (R Z4830 u72 72) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5452,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u113 Z2615 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z556,(R (R Z4112 u60 60) u124 124),(R (R Z7486 u16 16) u80 80),Z556⟩,⟨Z1360,Z4989,Z1360,Z1360⟩,⟨Z2187,(R Z5655 u103 103),Z2187,Z2187⟩,⟨Z2979,Z6594,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3399,Z6851,(R u1 Z43 1)⟩,⟨Z904,Z4487,(R Z7786 u64 64),Z904⟩,⟨(R u29 Z1504 29),(R Z5170 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),(R Z6028 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3656,Z7138,(R u1 Z207 1)⟩,⟨Z1029,(R Z4754 u72 72),Z1029,Z1029⟩,⟨Z1784,Z5329,Z1784,Z1784⟩,⟨(R u113 Z2513 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z486,Z3882,(R (R (R Z7410 u16 16) u64 64) u80 80),Z486⟩,⟨(R u24 Z1212 24),(R (R Z4881 u72 72) u103 103),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u102 Z1975 102),(R (R Z5496 u60 60) u124 124),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2682 49),Z6416,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z580,Z4184,(R Z7538 u64 64),Z580⟩,⟨Z1394,(R Z5029 u103 103),Z1394,Z1394⟩,⟨Z2222,(R (R Z5714 u60 60) u124 124),Z2222,Z2222⟩,⟨Z3041,Z6666,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3464,(R Z6877 u64 64),(R u1 Z90 1)⟩,⟨Z934,Z4547,(R Z7831 u64 64),Z934⟩,⟨(R u93 Z1536 93),Z5209,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2359 109),Z6080,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u102 Z282 102),Z3725,(R (R Z7193 u16 16) u80 80),(R u102 Z282 102)⟩,⟨(R u93 Z1083 93),(R Z4782 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1827,Z5358,Z1827,Z1827⟩,⟨(R u49 Z2529 49),Z6280,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z506,(R Z3996 u72 72),(R (R Z7442 u16 16) u80 80),Z506⟩,⟨(R u93 Z1292 93),Z4921,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),(R Z5559 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2782 u120 120),Z6508,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z611,Z4254,Z7618,Z611⟩,⟨Z1418,Z5061,Z1418,Z1418⟩,⟨Z2242,(R (R Z5771 u60 60) u124 124),Z2242,Z2242⟩,⟨Z3197,Z6726,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3563,Z6952,(R u65 Z128 65)⟩,⟨Z983,Z4656,Z983,Z983⟩,⟨Z1606,Z5236,Z1606,Z1606⟩,⟨(R u45 Z2397 45),Z6120,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z320,Z3763,Z7273,Z320⟩,⟨(R Z1143 u88 88),(R Z4803 u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1853,Z5418,Z1853,Z1853⟩,⟨(R u49 Z2577 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z531,(R (R (R Z4040 u60 60) u72 72) u124 124),(R (R (R Z7460 u16 16) u64 64) u80 80),Z531⟩,⟨Z1343,Z4954,Z1343,Z1343⟩,⟨Z2165,(R Z5600 u103 103),Z2165,Z2165⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6554,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R Z694 u16 16),Z4326,Z7716,(R Z694 u16 16)⟩,⟨Z1453,(R Z5094 u103 103),Z1453,Z1453⟩,⟨Z2272,(R (R Z5860 u60 60) u124 124),Z2272,Z2272⟩,⟨Z3317,Z6774,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3357,Z6811,(R u65 Z30 65)⟩,⟨Z776,Z4415,Z7760,Z776⟩,⟨(R u93 Z1492 93),Z5132,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2306 45),Z6002,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z181,Z3632,(R (R Z7079 u16 16) u80 80),Z181⟩,⟨Z1004,(R Z4737 u72 72),Z1004,Z1004⟩,⟨(R Z1733 u38 38),(R (R Z5310 u60 60) u124 124),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2490 49),Z6192,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3857,(R Z7382 u64 64),(R u65 Z446 65)⟩,⟨(R Z1199 u88 88),(R Z4838 u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5461 u60 60) u124 124),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2628,Z6366,Z2628,Z2628⟩⟩,⟨⟨Z561,Z4128,Z7494,Z561⟩,⟨Z1374,(R (R Z4999 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2198,Z5661,Z2198,Z2198⟩,⟨Z2991,Z6632,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3424,Z6863,(R u65 Z63 65)⟩,⟨Z908,(R (R Z4503 u60 60) u124 124),Z7792,Z908⟩,⟨(R u29 Z1508 29),(R (R Z5180 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z6038,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3684,Z7153,(R u65 Z227 65)⟩,⟨(R Z1036 u88 88),(R (R Z4760 u72 72) u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1800,Z5334,Z1800,Z1800⟩,⟨(R u113 Z2517 113),Z6244,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z492,Z3886,(R (R Z7416 u16 16) u80 80),Z492⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R (R Z4895 u60 60) u72 72) u124 124),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1996,(R Z5513 u103 103),Z1996,Z1996⟩,⟨(R u113 Z2720 113),Z6428,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4206,(R Z7551 u64 64),(R Z588 u16 16)⟩,⟨Z1404,Z5036,Z1404,Z1404⟩,⟨Z2229,(R Z5730 u103 103),Z2229,Z2229⟩,⟨(R (R Z3048 u124 124) u127 127),Z6676,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,(R Z6882 u64 64),(R u1 Z100 1)⟩,⟨Z958,(R (R Z4578 u60 60) u124 124),(R Z7836 u64 64),Z958⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5215,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6090,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩⟩,⟨⟨(R u102 Z292 102),Z3733,(R (R Z7199 u16 16) u80 80),(R u102 Z292 102)⟩,⟨(R u24 Z1098 24),(R Z4787 u72 72),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1834,(R (R Z5370 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2549 113),Z6288,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z510,(R Z4002 u72 72),(R (R Z7447 u16 16) u80 80),Z510⟩,⟨Z1307,(R Z4929 u103 103),Z1307,Z1307⟩,⟨Z2133,Z5566,Z2133,Z2133⟩,⟨(R u63 (R u56 Z2796 56) 63),Z6518,(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z615,Z4272,(R Z7629 u64 64),Z615⟩,⟨Z1427,(R (R Z5070 u60 60) u124 124),Z1427,Z1427⟩,⟨Z2247,(R Z5817 u103 103),Z2247,Z2247⟩,⟨Z3209,Z6735,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z141,Z3572,(R Z7008 u64 64),Z141⟩,⟨Z988,Z4667,Z988,Z988⟩,⟨(R (R Z1653 u80 80) u88 88),Z5247,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2421 109),Z6134,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z343,Z3771,Z7280,Z343⟩,⟨(R Z1147 u88 88),(R (R (R Z4810 u60 60) u72 72) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z1857 104),(R (R Z5428 u60 60) u124 124),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2587 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z541,Z4050,(R (R Z7471 u16 16) u80 80),Z541⟩,⟨Z1347,Z4961,Z1347,Z1347⟩,⟨Z2174,Z5606,Z2174,Z2174⟩,⟨(R u113 Z2928 113),Z6562,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z719 u80 80),Z4343,(R Z7732 u64 64),(R Z719 u80 80)⟩,⟨(R Z1463 u124 124),Z5100,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2279,Z5960,Z2279,Z2279⟩,⟨Z3321,(R (R Z6783 u16 16) u80 80),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3327,(R (R Z6789 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z745 u16 16),(R (R Z4360 u60 60) u124 124),(R Z7740 u64 64),(R Z745 u16 16)⟩,⟨(R u29 Z1473 29),Z5109,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2290,(R (R Z5972 u16 16) u80 80),Z2290,Z2290⟩⟩,⟨⟨Z160,Z3589,(R Z7036 u64 64),Z160⟩,⟨Z993,Z4687,Z993,Z993⟩,⟨(R (R Z1658 u80 80) u88 88),Z5263,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6154,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3799,(R (R Z7300 u16 16) u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1167,(R (R Z4818 u72 72) u103 103),Z1167,Z1167⟩,⟨(R u104 Z1862 104),Z5437,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2602 113),(R (R Z6337 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z546,Z4079,(R (R Z7477 u16 16) u80 80),Z546⟩,⟨Z1353,(R Z4971 u103 103),Z1353,Z1353⟩,⟨Z2179,Z5633,Z2179,Z2179⟩,⟨Z2946,Z6576,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3375,Z6839,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4452,Z7777,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1497 93),Z5143,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),Z6014,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3641,Z7101,(R Z189 u72 72)⟩,⟨Z1009,(R (R Z4743 u72 72) u103 103),Z1009,Z1009⟩,⟨(R u102 Z1749 102),(R Z5319 u103 103),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2506 113),Z6208,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z465,Z3874,(R (R Z7401 u16 16) u80 80),Z465⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4851 u72 72) u103 103),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5481 u103 103),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2670,Z6386,Z2670,Z2670⟩⟩,⟨⟨Z567,Z4164,(R Z7521 u64 64),Z567⟩,⟨Z1384,Z5006,Z1384,Z1384⟩,⟨Z2211,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2211,Z2211⟩,⟨Z2997,Z6648,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,Z6869,(R u65 Z68 65)⟩,⟨Z924,Z4527,Z7820,Z924⟩,⟨(R u93 Z1529 93),Z5194,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2333 45),Z6050,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z249,Z3712,Z7168,Z249⟩,⟨(R Z1041 u88 88),(R Z4769 u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1815,Z5345,Z1815,Z1815⟩,⟨Z2522,Z6260,Z2522,Z2522⟩⟩,⟨⟨Z499,(R Z3983 u72 72),(R (R Z7421 u16 16) u80 80),Z499⟩,⟨(R u56 (R u24 Z1221 24) 56),Z4909,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R Z2002 u40 40),Z5526,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u56 Z2749 56),Z6440,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z595,(R Z4224 u103 103),Z7564,Z595⟩,⟨Z1410,(R (R Z5048 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2235,Z5738,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6696,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,(R (R Z6939 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z968,(R Z4624 u103 103),(R Z7847 u64 64),Z968⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5223,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2384 45),Z6102,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z307,Z3741,Z7209,Z307⟩,⟨Z1114,(R Z4793 u72 72),Z1114,Z1114⟩,⟨Z1846,(R Z5390 u103 103),Z1846,Z1846⟩,⟨(R u113 Z2554 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z518,(R Z4012 u72 72),(R (R (R Z7452 u16 16) u64 64) u80 80),Z518⟩,⟨Z1327,Z4941,Z1327,Z1327⟩,⟨Z2156,(R (R Z5584 u60 60) u124 124),Z2156,Z2156⟩,⟨(R (R Z2836 u103 103) u120 120),Z6534,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4308,Z7698,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1441,Z5078,Z1441,Z1441⟩,⟨Z2257,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2257,Z2257⟩,⟨Z3306,(R (R Z6749 u16 16) u80 80),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,Z6793,(R u65 Z23 65)⟩,⟨Z750,Z4364,(R Z7753 u64 64),Z750⟩,⟨(R u93 Z1485 93),Z5116,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2294 u124 124),Z5980,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z164,Z3596,(R (R Z7071 u16 16) u80 80),Z164⟩,⟨Z997,(R (R Z4722 u60 60) u124 124),Z997,Z997⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5275,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u104 Z2466 104),Z6170,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R u24 Z359 24),Z3843,Z7344,(R u24 Z359 24)⟩,⟨Z1191,(R (R (R Z4823 u60 60) u72 72) u124 124),Z1191,Z1191⟩,⟨Z1871,(R Z5446 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2612 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z551,Z4104,(R (R (R Z7482 u16 16) u64 64) u80 80),Z551⟩,⟨Z1357,(R Z4983 u103 103),Z1357,Z1357⟩,⟨Z2184,(R (R Z5644 u60 60) u124 124),Z2184,Z2184⟩,⟨Z2965,Z6586,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3385,(R Z6847 u64 64),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4469,Z7782,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1501 29),(R Z5165 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z6022,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3647,Z7131,(R Z193 u72 72)⟩,⟨Z1023,(R Z4749 u72 72),Z1023,Z1023⟩,⟨Z1762,Z5325,Z1762,Z1762⟩,⟨(R u113 Z2510 113),Z6220,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z476,Z3879,(R (R Z7406 u16 16) u80 80),Z476⟩,⟨(R u24 Z1209 24),(R (R (R Z4865 u60 60) u72 72) u124 124),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u102 Z1967 102),Z5488,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2678 u124 124),Z6410,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z574,(R (R Z4179 u60 60) u124 124),Z7533,Z574⟩,⟨Z1389,Z5014,Z1389,Z1389⟩,⟨Z2218,Z5696,Z2218,Z2218⟩,⟨(R u63 Z3016 63),Z6658,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨Z87,Z3460,(R Z6873 u64 64),Z87⟩,⟨Z931,(R (R Z4542 u60 60) u124 124),Z7824,Z931⟩,⟨(R u93 Z1533 93),Z5201,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2356 109),Z6068,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z269 u38 38),Z3721,Z7183,(R Z269 u38 38)⟩,⟨(R u93 Z1076 93),(R Z4774 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,(R Z5355 u103 103),Z1821,Z1821⟩,⟨(R u49 Z2526 49),Z6272,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z503,(R Z3990 u72 72),(R (R Z7437 u16 16) u80 80),Z503⟩,⟨(R u93 Z1281 93),Z4916,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z5540,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2778,(R Z6448 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z605,(R (R Z4243 u60 60) u124 124),Z7598,Z605⟩,⟨Z1414,Z5058,Z1414,Z1414⟩,⟨Z2239,(R (R Z5750 u60 60) u124 124),Z2239,Z2239⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z6716 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3505,(R (R Z6944 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z972,(R (R (R Z4640 u60 60) u103 103) u124 124),Z972,Z972⟩,⟨(R u93 Z1590 93),Z5230,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6112 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z314,Z3760,Z7241,Z314⟩,⟨Z1139,(R Z4800 u72 72),Z1139,Z1139⟩,⟨(R u104 Z1850 104),(R (R Z5405 u60 60) u124 124),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2558 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z525,(R Z4032 u72 72),(R (R Z7457 u16 16) u80 80),Z525⟩,⟨Z1335,(R (R Z4949 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2160,(R (R Z5595 u60 60) u124 124),Z2160,Z2160⟩,⟨(R u56 Z2841 56),Z6546,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z671,Z4319,Z7712,Z671⟩,⟨Z1447,Z5089,Z1447,Z1447⟩,⟨(R Z2266 u60 60),(R (R Z5844 u60 60) u124 124),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R Z3314 u120 120) u127 127),Z6759,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,Z6802,(R u65 Z27 65)⟩,⟨(R Z772 u80 80),(R (R Z4410 u60 60) u124 124),Z7757,(R Z772 u80 80)⟩,⟨(R u93 Z1489 93),Z5125,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2301 45),Z5992,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z175,Z3618,(R (R Z7076 u16 16) u80 80),Z175⟩,⟨(R u24 Z1001 24),(R Z4734 u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5295 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u104 Z2475 104),(R (R Z6176 u16 16) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3850,(R Z7369 u64 64),(R u65 Z434 65)⟩,⟨(R Z1196 u88 88),(R Z4831 u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z5456 u103 103),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u113 Z2616 113),Z6350,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z557,Z4115,(R (R (R Z7487 u16 16) u64 64) u80 80),Z557⟩,⟨Z1368,Z4991,Z1368,Z1368⟩,⟨Z2188,Z5656,Z2188,Z2188⟩,⟨Z2982,Z6596,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3412,Z6853,(R u1 Z44 1)⟩,⟨Z905,Z4492,Z7787,Z905⟩,⟨(R u29 Z1505 29),Z5173,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),Z6030,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z218,Z3665,Z7139,Z218⟩,⟨Z1030,(R Z4755 u72 72),Z1030,Z1030⟩,⟨Z1788,Z5330,Z1788,Z1788⟩,⟨(R u113 Z2514 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z488,Z3883,(R (R Z7412 u16 16) u80 80),Z488⟩,⟨(R u24 Z1213 24),(R (R (R Z4886 u60 60) u72 72) u124 124),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1989,Z5497,Z1989,Z1989⟩,⟨(R u113 Z2708 113),Z6422,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z581,Z4191,Z7546,Z581⟩,⟨Z1395,(R Z5031 u103 103),Z1395,Z1395⟩,⟨Z2223,(R Z5725 u103 103),Z2223,Z2223⟩,⟨Z3045,Z6668,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,Z6878,(R u1 Z91 1)⟩,⟨Z936,(R Z4559 u103 103),(R Z7832 u64 64),Z936⟩,⟨Z1553,Z5211,Z1553,Z1553⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6082,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨(R u102 Z283 102),Z3726,(R (R Z7195 u16 16) u80 80),(R u102 Z283 102)⟩,⟨Z1091,(R Z4784 u72 72),Z1091,Z1091⟩,⟨Z1828,(R (R Z5360 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u49 Z2530 49),Z6282,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z507,(R Z3999 u72 72),(R (R (R Z7443 u16 16) u64 64) u80 80),Z507⟩,⟨(R u93 Z1293 93),Z4922,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),(R Z5560 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2787,Z6510,Z2787,Z2787⟩⟩,⟨⟨(R Z612 u80 80),Z4256,(R Z7622 u64 64),(R Z612 u80 80)⟩,⟨Z1419,Z5062,Z1419,Z1419⟩,⟨Z2243,(R (R Z5776 u60 60) u124 124),Z2243,Z2243⟩,⟨Z3205,Z6731,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,Z6956,(R u65 Z129 65)⟩,⟨Z984,(R (R Z4662 u60 60) u124 124),Z984,Z984⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5239 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6126,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z321,Z3764,Z7274,Z321⟩,⟨(R Z1144 u88 88),(R (R Z4805 u72 72) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1854,Z5420,Z1854,Z1854⟩,⟨(R u49 Z2578 49),(R (R Z6321 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z536,(R Z4042 u72 72),(R (R Z7468 u16 16) u80 80),Z536⟩,⟨Z1344,Z4955,Z1344,Z1344⟩,⟨Z2166,Z5601,Z2166,Z2166⟩,⟨(R u49 Z2895 49),Z6556,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z695 u16 16),Z4331,(R Z7722 u64 64),(R Z695 u16 16)⟩,⟨Z1456,Z5095,Z1456,Z1456⟩,⟨Z2273,(R (R Z5866 u60 60) u124 124),Z2273,Z2273⟩,⟨Z3318,(R (R Z6779 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3359,Z6813,(R u65 Z31 65)⟩,⟨Z830,Z4427,(R Z7762 u64 64),Z830⟩,⟨(R u93 Z1493 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2310 45),Z6004,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z182,Z3633,(R (R Z7080 u16 16) u80 80),Z182⟩,⟨Z1005,(R Z4738 u72 72),Z1005,Z1005⟩,⟨(R Z1734 u38 38),Z5313,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2494 49),Z6194,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3861,Z7383,(R u65 Z447 65)⟩,⟨Z1200,(R (R Z4841 u72 72) u103 103),Z1200,Z1200⟩,⟨(R u102 Z1956 102),Z5462,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2644,Z6368,Z2644,Z2644⟩⟩,⟨⟨Z562,Z4132,Z7495,Z562⟩,⟨Z1376,Z5000,Z1376,Z1376⟩,⟨Z2199,(R (R Z5669 u60 60) u124 124),Z2199,Z2199⟩,⟨(R Z2993 u124 124),Z6636,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3427,Z6864,(R u65 Z64 65)⟩,⟨Z920,(R (R Z4504 u60 60) u124 124),(R Z7793 u64 64),Z920⟩,⟨(R u29 Z1509 29),Z5181,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),Z6040,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3703,Z7154,(R u65 Z232 65)⟩,⟨(R Z1037 u88 88),(R Z4761 u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1811,Z5335,Z1811,Z1811⟩,⟨(R u113 Z2518 113),Z6252,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z495,Z3946,(R (R Z7417 u16 16) u80 80),Z495⟩,⟨(R u56 (R u24 Z1217 24) 56),(R (R (R Z4901 u60 60) u72 72) u124 124),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R Z1998 u40 40),Z5514,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2731,Z6432,Z2731,Z2731⟩⟩,⟨⟨(R Z590 u16 16),Z4207,Z7552,(R Z590 u16 16)⟩,⟨Z1406,Z5037,Z1406,Z1406⟩,⟨Z2230,Z5732,Z2230,Z2230⟩,⟨(R Z3049 u124 124),Z6680,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3491,(R Z6883 u64 64),(R u1 Z101 1)⟩,⟨Z959,(R (R Z4579 u60 60) u124 124),(R Z7839 u64 64),Z959⟩,⟨(R u29 Z1565 29),Z5216,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6092,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨(R u102 Z293 102),Z3735,(R (R Z7200 u16 16) u80 80),(R u102 Z293 102)⟩,⟨(R u24 Z1106 24),(R Z4788 u72 72),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1838,Z5375,Z1838,Z1838⟩,⟨(R u113 Z2550 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z511,(R Z4006 u72 72),(R (R Z7448 u16 16) u80 80),Z511⟩,⟨Z1310,(R (R Z4934 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2136,(R (R Z5569 u60 60) u124 124),Z2136,Z2136⟩,⟨(R u56 Z2797 56),Z6520,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z616 u80 80),Z4276,Z7688,(R Z616 u80 80)⟩,⟨Z1430,Z5073,Z1430,Z1430⟩,⟨Z2249,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2249,Z2249⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6742,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z150,Z3575,Z7017,Z150⟩,⟨Z989,Z4668,Z989,Z989⟩,⟨(R Z1654 u88 88),(R (R Z5255 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6136,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R Z347 u72 72),Z3774,(R Z7289 u64 64),(R Z347 u72 72)⟩,⟨Z1148,(R Z4811 u72 72),Z1148,Z1148⟩,⟨Z1858,Z5431,Z1858,Z1858⟩,⟨(R u49 Z2588 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z542,Z4052,(R (R Z7472 u16 16) u80 80),Z542⟩,⟨Z1348,(R (R Z4963 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2175,(R (R Z5614 u60 60) u124 124),Z2175,Z2175⟩,⟨(R u113 Z2933 113),Z6564,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z720 u80 80),Z4344,Z7734,(R Z720 u80 80)⟩,⟨(R Z1464 u124 124),Z5103,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2281,Z5962,Z2281,Z2281⟩,⟨Z3323,(R (R Z6784 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37137 ok37137)
