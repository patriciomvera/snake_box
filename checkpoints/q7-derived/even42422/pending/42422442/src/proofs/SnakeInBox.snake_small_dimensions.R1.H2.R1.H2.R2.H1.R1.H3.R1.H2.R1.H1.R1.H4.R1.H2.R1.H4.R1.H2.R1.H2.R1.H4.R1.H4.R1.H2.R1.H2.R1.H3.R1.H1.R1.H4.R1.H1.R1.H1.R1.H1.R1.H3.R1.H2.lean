import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s39317 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 101166210220070) (lf 57349)) (node (lf 59926672416781) (lf 112161729380396) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551710789) (lf 8265006135112823734324) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091565) (lf 1269840) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 4899282953) (lf 11677491246) (lf 108863999836230) (lf 4899282953)) (node (lf 11363464594523139899412) (lf 139651667968076) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12618104422856248672326) (lf 9371954913417183887446) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104664461493) (lf 1062950676256882696) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 98966046916740) (lf 819747502097350696) (lf 98966046916740) (lf 98966046916740)) (node (lf 516157) (lf 8264961087021922041886) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 118757658837006) (lf 1826911) (lf 1826911)) (node (lf 139104127525053) (lf 972867688995258382) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88255274414894044026257412) (lf 918841539252813888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702576) (lf 9150666016837537234984) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986864231) (lf 11141341222) (lf 7986864231) (lf 7986864231)) (node (lf 3457325) (lf 129752305074196) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3195235) (lf 891803991053746214) (lf 1335443)) (node (lf 1062952877763625100) (lf 131953073193006) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062962225558880396) (lf 9371954894725486215220) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735147) (lf 1099008061853302892) (lf 8523735147) (lf 8523735147))) (node (node (lf 42334217674763) (lf 13691543628) (lf 891820483728162884) (lf 42334217674763)) (node (lf 6936804533563976614036) (lf 136355548954736) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 138001058430984) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775538359) (lf 9127460872) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118208171532435) (lf 1144021519011135528) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 9298077834343338311710) (lf 1564851) (lf 1564851)) (node (lf 17114587295) (lf 1062934734143586324) (lf 17114587295) (lf 17114587295)) (node (lf 1148555359906676926) (lf 882783597659455502) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 30239724216359) (lf 117653516222531) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 9297978762848117375020) (lf 1613893) (lf 1613893)) (node (lf 16712081639) (lf 2056240) (lf 16712081639) (lf 16712081639)) (node (lf 3359031) (lf 10066722838) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 1507376) (lf 11074084997)) (node (lf 855780147877691534) (lf 109963377180726) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436448841) (lf 9371954895824997842998) (lf 5436448841) (lf 5436448841)) (node (lf 1974385) (lf 78074452492296) (lf 1974385) (lf 1974385))) (node (node (lf 3154239499) (lf 16644333688) (lf 1098987168514834502) (lf 3154239499)) (node (lf 135802102669491) (lf 9150341752166807830558) (lf 135802102669491) (lf 135802102669491)) (node (lf 1007709) (lf 16845438984) (lf 1007709) (lf 1007709)) (node (lf 9372063017957968232630) (lf 747674507178983436) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 18790662152) (lf 810743601377476654) (lf 18790662152) (lf 18790662152)) (node (lf 8389107757) (lf 7527046293573482151976) (lf 8389107757) (lf 8389107757)) (node (lf 1925349) (lf 1071941933532561430) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 738671705970737172) (lf 3211529) (lf 3211529))) (node (node (lf 8486322021408760414342) (lf 95668115193886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5839069255) (lf 819750795330633774) (lf 5839069255) (lf 5839069255)) (node (lf 1117024664420122824) (lf 1130512371275055172) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3522881) (lf 1098960780235767830) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764852231) (lf 3441023) (lf 129756868476976) (lf 4764852231)) (node (lf 91882494649641645491191848) (lf 138551351017536) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14430134419) (lf 9372026958916594040896) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 7305658325498614562824) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155209) (lf 878301993499017246) (lf 16376332404) (lf 1155209)) (node (lf 9076653868811560468630) (lf 7895990176750040891422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 1130533258238197772) (lf 2056403) (lf 2056403)) (node (lf 136905641107641) (lf 1062926485121794060) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8191210140077751713934) (lf 963877534721294388) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 900812290088566824) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 1107975678689460260) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 1071957876316946452) (lf 3440927) (lf 3440927))) (node (node (lf 828755251310133384) (lf 100066832859176) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490512069) (lf 9298077843139431333934) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930605) (lf 138003206422598) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359055) (lf 882806693040783396) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 1107976775717486630) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 131952938975276) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 9298059832039456702516) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 129756868599916) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11342520453) (lf 12080144436) (lf 129754720993360) (lf 11342520453)) (node (lf 101716973740197) (lf 16643981396) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 9298276029010826690656) (lf 119311441748167) (lf 119311441748167)) (node (lf 1117027414004498612) (lf 8707745983091911983112) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 98966046916740) (lf 918826688060915747) (lf 98966046916740) (lf 98966046916740)) (node (lf 1007677) (lf 9371765731446508404766) (lf 1007677) (lf 1007677)) (node (lf 6510338079) (lf 1130534357884059662) (lf 6510338079) (lf 6510338079)) (node (lf 1139548160517701820) (lf 747675608838094862) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 99517145063557) (lf 1135014321366990912) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926223011888) (lf 7527055302971760164908) (lf 175926223011888) (lf 175926223011888)) (node (lf 7986798631) (lf 107762541953072) (lf 7986798631) (lf 7986798631)) (node (lf 3506479) (lf 9076536757075279380502) (lf 3506479) (lf 3506479)))) (node (node (node (lf 872488965) (lf 3195245) (lf 11140726822) (lf 872488965)) (node (lf 26941189316623) (lf 100067638165556) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436432455) (lf 7527136373262611120182) (lf 5436432455) (lf 5436432455)) (node (lf 132507192090799) (lf 1099009161364930670) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9887797121270128132100) (lf 688195) (lf 118760409792580) (lf 9887797121270128132100)) (node (lf 9002857884217955877012) (lf 139654620758136) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509769) (lf 891787497707888648) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775440087) (lf 135249057988616) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 118209782210711) (lf 864785697394393132) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 8855401012569777553438) (lf 1466539) (lf 1466539)) (node (lf 193520556818524) (lf 9933119508) (lf 193520556818524) (lf 193520556818524)) (node (lf 3195139) (lf 108861181181966) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120682653817520134) (lf 136352529055828) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 7527172396562072010796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16711999657) (lf 12349300816) (lf 16711999657) (lf 16711999657)) (node (lf 3522871) (lf 118759605059606) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 1062957271447273520) (lf 13221601413)) (node (lf 1071961176664227982) (lf 123157516910646) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965257) (lf 7896125303430559924288) (lf 7583965257) (lf 7583965257)) (node (lf 62129722499121) (lf 7305577260705321746440) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9961448981879698046982) (lf 16912449603) (lf 129755660517446) (lf 9961448981879698046982)) (node (lf 101717107859607) (lf 6715389548831227346974) (lf 101717107859607) (lf 101717107859607)) (node (lf 778267) (lf 698140415009931276) (lf 778267) (lf 778267)) (node (lf 2039929) (lf 118756651433996) (lf 2039929) (lf 2039929))) (node (node (lf 1269907) (lf 900815593925050414) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 7527055300772736909352) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 747687708499165220) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 91269397528596) (lf 3178765) (lf 3178765))) (node (node (lf 22542605918217) (lf 109961766567966) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575462789314) (lf 9371765740242601426990) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1117024664419893416) (lf 118760410406980) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3227973) (lf 14496743446) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597689991) (lf 10940039198) (lf 1071986461069115440) (lf 9597689991)) (node (lf 3691421747) (lf 117661166649416) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 1135019264605585484) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329415221) (lf 91268592222216) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10134659219) (lf 900827138461597726) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719529) (lf 9371729702649489375262) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956932425629850) (lf 1130537656284774412) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 14496661516) (lf 1024123) (lf 1024123))) (node (node (lf 15033958558) (lf 864791194952532022) (lf 15033958558) (lf 15033958558)) (node (lf 12953575599) (lf 9298059825442386935848) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 137999849750566) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 882786896194338836) (lf 3178789) (lf 3178789))) (node (node (lf 7181017131) (lf 11274977320) (lf 7181017131) (lf 7181017131)) (node (lf 13490512009) (lf 9371909855430677545006) (lf 13490512009) (lf 13490512009)) (node (lf 68726792233005) (lf 1130534361642156102) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342673) (lf 1098979475154960420) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 101166210482214) (lf 1597573)) (node (lf 103915460010125) (lf 98967723868206) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 1080962874132299828) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 138004682965102) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 900812293645844612) (lf 12214362166) (lf 129756869099628) (lf 900812293645844612)) (node (lf 134702322573461) (lf 131955757547606) (lf 134702322573461) (lf 134702322573461)) (node (lf 122610110881943) (lf 698134917183275016) (lf 122610110881943) (lf 122610110881943)) (node (lf 69827109511283) (lf 891787498379329544) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 3691175955) (lf 963877533915988008) (lf 3691175955) (lf 3691175955)) (node (lf 1007679) (lf 9150449838557864919070) (lf 1007679) (lf 1007679)) (node (lf 1040479) (lf 85222083657748) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902529086) (lf 891790796242944014) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125905692565637) (lf 1080973874818842696) (lf 125905692565637) (lf 125905692565637)) (node (lf 565315) (lf 7084360466799689891884) (lf 565315) (lf 565315)) (node (lf 1892551) (lf 16844980272) (lf 1892551) (lf 1892551)) (node (lf 3244337) (lf 7305658333195195957270) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409392645) (lf 3408241) (lf 130853024677926) (lf 1409392645)) (node (lf 61026049777679) (lf 12080283700) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449747471) (lf 7896125297933001785398) (lf 7449747471) (lf 7449747471)) (node (lf 140203773485231) (lf 16846323828) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11610988677) (lf 14362894422) (lf 13153992772) (lf 11610988677)) (node (lf 65424633159703) (lf 6641584558137745408030) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866687688) (lf 137997836746760) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310421687) (lf 7231790286609372577804) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870386419851410) (lf 963864889196724268) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056363) (lf 8855446048566051340318) (lf 2056363) (lf 2056363)) (node (lf 15101321433) (lf 85222217875478) (lf 15101321433) (lf 15101321433)) (node (lf 3326211) (lf 14496677902) (lf 3326211) (lf 3326211))) (node (node (lf 127005338443943) (lf 1135024762163740739) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713432342661) (lf 9371864818334892130348) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175112361) (lf 138004548485228) (lf 16175112361) (lf 16175112361)) (node (lf 3506491) (lf 12349259798) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 118760543928368) (lf 7231862348606289805445)) (node (lf 62125695688749) (lf 139650191573046) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192781) (lf 9371864829330008408128) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792661942320) (lf 828744803935240200) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 11745222791) (lf 17047249022) (lf 1769552) (lf 11745222791)) (node (lf 135801968418983) (lf 8855211861385427648542) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810635) (lf 101165472776204) (lf 1810635) (lf 1810635)) (node (lf 25233924212) (lf 1062950676525318156) (lf 25233924212) (lf 25233924212))) (node (node (lf 10551960965571011592206) (lf 1080959579020197934) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564735) (lf 810740297540993064) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 101166076878884) (lf 1990891) (lf 1990891)) (node (lf 3211535) (lf 118757188304916) (lf 3211535) (lf 3211535))) (node (node (lf 92919941079177) (lf 123155906297886) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575395639430) (lf 7527172397661583638574) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 13153894427) (lf 15906726091) (lf 15906726091)) (node (lf 3211591) (lf 972868789983297572) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134610055) (lf 11274838056) (lf 16509747248) (lf 10134610055)) (node (lf 12282388627) (lf 138551887888456) (lf 12282388627) (lf 12282388627)) (node (lf 12544200348022960848916) (lf 1117015860944044116) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727329300533) (lf 118756382998536) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14161207443) (lf 1116982328389730334) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184565) (lf 7896017198347805163550) (lf 136902151184565) (lf 136902151184565)) (node (lf 8389402717) (lf 747682759824424974) (lf 8389402717) (lf 8389402717)) (node (lf 2056435) (lf 828744804337893390) (lf 2056435) (lf 2056435))) (node (node (lf 1351843) (lf 100061195821110) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 9150503887250951602216) (lf 12819292319) (lf 12819292319)) (node (lf 1876133) (lf 891803996086911014) (lf 1876133) (lf 1876133)) (node (lf 3326245) (lf 891794095449096212) (lf 3326245) (lf 3326245))) (node (node (lf 11745452171) (lf 136350717116456) (lf 11745452171) (lf 11745452171)) (node (lf 14564270217) (lf 9372080992216517935150) (lf 14564270217) (lf 14564270217)) (node (lf 132507057873069) (lf 16845946950) (lf 132507057873069) (lf 132507057873069)) (node (lf 3375445) (lf 972886382169604132) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1107986674543935526) (lf 1597575)) (node (lf 1062952877763674276) (lf 112161863598126) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121509793800333) (lf 8265105214304626065460) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1769595) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 13087801408) (lf 15839199340) (lf 11476787339)) (node (lf 134702591025317) (lf 131956428636256) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 1130494775062216712) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975031351) (lf 118756383260680) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5838921751) (lf 1116999921246863400) (lf 5838921751) (lf 5838921751)) (node (lf 1548467) (lf 7896125284738862252062) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 882790749048438804) (lf 17114603743) (lf 17114603743)) (node (lf 140204310388927) (lf 891813890819145742) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8412490009117514285188) (lf 1144024269602144328) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 8855247897879028072492) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 130852286480432) (lf 16040911015) (lf 16040911015)) (node (lf 3424565) (lf 101165136478230) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 14497022000) (lf 4630683653)) (node (lf 96218744414351) (lf 136351522422836) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920488879407054918) (lf 8265105215404137693238) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1080995317913796782) (lf 630578719991365640) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 918828891447050372) (lf 15033983072) (lf 129755526299716) (lf 918828891447050372)) (node (lf 11437512780695877238806) (lf 7527028273677414498334) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354476007624) (lf 1130533257969762312) (lf 136354476007624) (lf 136354476007624)) (node (lf 140204310192311) (lf 738667307924226060) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 153933104447496) (lf 1116987276527599660) (lf 153933104447496) (lf 153933104447496)) (node (lf 4362575917) (lf 9372026940224896368670) (lf 4362575917) (lf 4362575917)) (node (lf 876647) (lf 891797948437413910) (lf 876647) (lf 876647)) (node (lf 3482023) (lf 828744804740546580) (lf 3482023) (lf 3482023))) (node (node (lf 127005338427527) (lf 1144050655733727352) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412634141899923931268) (lf 8264952088618760306734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712081609) (lf 1507451) (lf 16712081609) (lf 16712081609)) (node (lf 3408193) (lf 972886381230080022) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 14496170032) (lf 2617319431)) (node (lf 35737416605737) (lf 117660629778496) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 1144019866924777536) (lf 5839167571) (lf 5839167571)) (node (lf 7986896979) (lf 7305649318299359805448) (lf 7986896979) (lf 7986896979))) (node (node (lf 783713206178758790) (lf 783713201077731358) (lf 16509747280) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 7084333437505344225310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 85221547048972) (lf 1827019) (lf 1827019)) (node (lf 16712130745) (lf 891789697402585100) (lf 16712130745) (lf 16712130745))) (node (node (lf 10671546511) (lf 878301994975412276) (lf 10671546511) (lf 10671546511)) (node (lf 8523358271) (lf 7379517376979811090472) (lf 8523358271) (lf 8523358271)) (node (lf 1990819) (lf 118758262923300) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 891813891221798932) (lf 3490073) (lf 3490073))) (node (node (lf 101716168319113) (lf 139648580960286) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453641) (lf 918829987132964910) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234301610) (lf 108862053679174) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539273) (lf 891802890870849572) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13355901063) (lf 11543273516) (lf 1062957276547874884) (lf 13355901063)) (node (lf 1482805) (lf 123158993305676) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1135039055815114836) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 882806691161735176) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5704425491) (lf 1144021518340046878) (lf 5704425491) (lf 5704425491)) (node (lf 1116998273120780468) (lf 9297969747952281223198) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101305037) (lf 891797947900542990) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347516) (lf 738668407435853838) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351717) (lf 1135014320695902262) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 1116985074618368040) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 1062940781927301158) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 1107966880113098772) (lf 3309863) (lf 3309863))) (node (node (lf 26941055131685) (lf 98967589650476) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980235) (lf 8264961099116549947444) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091621) (lf 138004547862608) (lf 139104396091621) (lf 139104396091621)) (node (lf 3539285) (lf 1071975469576732708) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 90119) (lf 3539287) (lf 91264834207782) (lf 90119)) (node (lf 59926403915789) (lf 11543412780) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 8855301945472603127860) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057627309) (lf 1007696) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9740205152082650513412) (lf 13087653934) (lf 1071965575314260038) (lf 9740205152082650513412)) (node (lf 11363716799950764785700) (lf 14362001492) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12617996332616565440534) (lf 9150666042126304673878) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1135043461982863588) (lf 1071957875511640072) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10000416900) (lf 878301994170105896) (lf 10000416900) (lf 10000416900)) (node (lf 499763) (lf 8855256897381701435422) (lf 499763) (lf 499763)) (node (lf 6510338135) (lf 118756786266126) (lf 6510338135) (lf 6510338135)) (node (lf 1139548161054703836) (lf 8707601871202370748430) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 99517413531813) (lf 963877535526600768) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223028284) (lf 9372026945722454507560) (lf 175926223028284) (lf 175926223028284)) (node (lf 7449927751) (lf 16845684774) (lf 7449927751) (lf 7449927751)) (node (lf 3359023) (lf 134150351650836) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3260771) (lf 108862791794726) (lf 1597587)) (node (lf 1433647) (lf 136351119769646) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 9150666023434607001652) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8523735143) (lf 1130537662727225452) (lf 8523735143) (lf 8523735143))) (node (node (lf 42334217674757) (lf 13690830915) (lf 8707755023276515573828) (lf 42334217674757)) (node (lf 9002857885867424759972) (lf 138554572243056) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 882780298318929928) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204444672231) (lf 14496628744) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 118209782145171) (lf 783720904101576748) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 9371864810638310735902) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 1071941933398343700) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 8781532962685419290638) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 30239321546759) (lf 117660831105108) (lf 30239321546759) (lf 30239321546759)) (node (lf 46734412161093) (lf 7527136367765052981292) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175128777) (lf 107764488822852) (lf 16175128777) (lf 16175128777)) (node (lf 3408183) (lf 882806692101259286) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221568645) (lf 3473785) (lf 891820483057057840) (lf 13221568645)) (node (lf 1071961176664260774) (lf 112162400469046) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510223437) (lf 9372026953419035902006) (lf 6510223437) (lf 6510223437)) (node (lf 62129856946257) (lf 666607514862911496) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2080497671) (lf 16643981379) (lf 13288210502) (lf 2080497671)) (node (lf 105015777091751) (lf 9297915704756752678942) (lf 105015777091751) (lf 105015777091751)) (node (lf 761883) (lf 698136016963354636) (lf 761883) (lf 761883)) (node (lf 9150697582724241866934) (lf 101164465389580) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 18790645768) (lf 819750800632234030) (lf 18790645768) (lf 18790645768)) (node (lf 12953559221) (lf 8264916056523206393896) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 1107970730551590934) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 90169885884436) (lf 3227913) (lf 3227913))) (node (node (lf 8486322024707295297670) (lf 98966650126366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 7896026214343152943150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664420122792) (lf 107762542051396) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3547567) (lf 10066984982) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 3473791) (lf 130856380121136) (lf 2617434119)) (node (lf 11216124826914795126824) (lf 139650862661696) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16309182611) (lf 9298276011418640646208) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 747672310303211528) (lf 16577880243) (lf 16577880243))) (node (node (lf 9530605704) (lf 864780749256523806) (lf 16510550134) (lf 9530605704)) (node (lf 106115288719541) (lf 8855220868584682405918) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 1071941932861472780) (lf 1728667) (lf 1728667)) (node (lf 16711884985) (lf 1071933684510752780) (lf 16711884985) (lf 16711884985))) (node (node (lf 1581215) (lf 1080962877555081268) (lf 1581215) (lf 1581215)) (node (lf 8523341871) (lf 7896107275837910876200) (lf 8523341871) (lf 8523341871)) (node (lf 7315693605) (lf 11007123492) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 1098979474081218580) (lf 3473695) (lf 3473695))) (node (node (lf 1400875) (lf 105564391079976) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 9371864819434403758126) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722466349) (lf 1062958374113345606) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457359) (lf 891813892295540772) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 11140464678) (lf 1138821)) (node (lf 95119232770189) (lf 136350985551916) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 7896125296833490157620) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127393965) (lf 138004548747372) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13490004101) (lf 13087703092) (lf 130854232637520) (lf 13490004101)) (node (lf 134702591025331) (lf 16912449620) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415315) (lf 9372063005305799114848) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041812513980596) (lf 8781532959386884407304) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12080816260) (lf 918841537642201128) (lf 12080816260) (lf 12080816260)) (node (lf 516147) (lf 7527136360068471586846) (lf 516147) (lf 516147)) (node (lf 778327) (lf 16845488142) (lf 778327) (lf 778327)) (node (lf 9335178535360133824700) (lf 8781397854696597929998) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229469349) (lf 1144019869408149568) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575609) (lf 8264925065921484406828) (lf 12953575609) (lf 12953575609)) (node (lf 6912794663) (lf 108862053597232) (lf 6912794663) (lf 6912794663)) (node (lf 3522863) (lf 90170020102166) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1071975469710950438) (lf 1409359877)) (node (lf 61026184060967) (lf 105565196386356) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436432399) (lf 7896071254737473241142) (lf 5436432399) (lf 5436432399)) (node (lf 140203907735783) (lf 1130538762373087342) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1207006484530044932) (lf 1597524) (lf 1062957271447371844) (lf 1207006484530044932)) (node (lf 9002857885867424645268) (lf 139654889193596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136904298930391) (lf 891797947497889800) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775440055) (lf 6051171644292049518604) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 118209782145159) (lf 900814494413422636) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466523) (lf 9150548917749667250206) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 16845537300) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3219847) (lf 1071934784022380558) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120685952352403462) (lf 138549404860500) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 918828887621337132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503794345) (lf 16845832272) (lf 15503794345) (lf 15503794345)) (node (lf 3359035) (lf 1062950677196406806) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 1071964470836232240) (lf 11074183301)) (node (lf 8781505959233624260750) (lf 131953610063926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7584096337) (lf 8855355995265201438784) (lf 7584096337) (lf 7584096337)) (node (lf 1657386792662171728) (lf 666607517010395144) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10671480971) (lf 16913031292) (lf 130855172161606) (lf 10671480971)) (node (lf 135802102669479) (lf 7527046288075924013086) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608356753915930) (lf 738675560435449868) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 206716307161204) (lf 9395634188) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1269899) (lf 900827139535339566) (lf 1269899) (lf 1269899)) (node (lf 16980091061) (lf 7895990182247599030312) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 1130494776941264932) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 101165002260500) (lf 3195149) (lf 3195149))) (node (node (lf 26940786663433) (lf 112160789856286) (lf 26940786663433) (lf 26940786663433)) (node (lf 963880284776317062) (lf 8265006131814288850990) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1117024664285675688) (lf 138003206406212) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3293509) (lf 129752439291926) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134560903) (lf 10603749406) (lf 15838576688) (lf 10134560903)) (node (lf 12282405043) (lf 123158724870216) (lf 12282405043) (lf 12282405043)) (node (lf 64327135158293) (lf 8855401037858544992332) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 882780298319101960) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 918841536971112478) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 6715425577628246376478) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 10403020812) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 129751768203276) (lf 1040507) (lf 1040507))) (node (node (lf 303139) (lf 878307492667850806) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 9371846801737359360040) (lf 12953575583) (lf 12953575583)) (node (lf 1941733) (lf 101166211096614) (lf 1941733) (lf 1941733)) (node (lf 3195173) (lf 972885281584218132) (lf 3195173) (lf 3195173))) (node (node (lf 11745468587) (lf 117659019165736) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 8855446057362144362542) (lf 14564270277) (lf 14564270277)) (node (lf 110016382146554406048989228) (lf 1098987171132375110) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3277139) (lf 1107986674409717796) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 118759605190694) (lf 1138823)) (node (lf 130304812884133) (lf 100067235512366) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 1116991671688134708) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368015970476) (lf 135254427000950) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1006739467) (lf 13087719478) (lf 135254427238518) (lf 1006739467)) (node (lf 103916265447589) (lf 136353804124246) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 738675560167014408) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827109511255) (lf 8707754990291166740488) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 2080563207) (lf 1008898686447255592) (lf 2080563207) (lf 2080563207)) (node (lf 417835) (lf 9371810767442782191646) (lf 417835) (lf 417835)) (node (lf 778271) (lf 101165002088468) (lf 778271) (lf 778271)) (node (lf 14093884496544902398014) (lf 78070694674446) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125906229436549) (lf 1117002669690388552) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 7527082324569524437036) (lf 581699) (lf 581699)) (node (lf 1892519) (lf 14496784432) (lf 1892519) (lf 1892519)) (node (lf 3309873) (lf 747680006884605974) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 107764488110128) (lf 2483134469)) (node (lf 91277957943850287122169894) (lf 117659824472116) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5033746447) (lf 8855355989767643299894) (lf 5033746447) (lf 5033746447)) (node (lf 140203773452463) (lf 16846340214) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13758472325) (lf 15033172003) (lf 1062968272469459012) (lf 13758472325)) (node (lf 11437260579116744491030) (lf 6715371534432717832222) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136354476007638) (lf 118756382826504) (lf 136354476007638) (lf 136354476007638)) (node (lf 135805995245751) (lf 81373255860236) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 963870385950048390) (lf 963877534184423468) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150015983770) (lf 9371954882630858309662) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305049) (lf 101165472858134) (lf 15101305049) (lf 15101305049)) (node (lf 3350935) (lf 129751902421006) (lf 3350935) (lf 3350935))) (node (node (lf 127005875314855) (lf 1135024766928781398) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840311429) (lf 9150548925446248644652) (lf 125907840311429) (lf 125907840311429)) (node (lf 16711983305) (lf 130854233006190) (lf 16711983305) (lf 16711983305)) (node (lf 3522875) (lf 882787995705966614) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3441021) (lf 1062958370958917680) (lf 1105927)) (node (lf 35737416622121) (lf 109964048269376) (lf 35737416622121) (lf 35737416622121)) (node (lf 62128917192777) (lf 963875879145603136) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792527724592) (lf 7305586267904576503816) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 11745353871) (lf 756694358199435294) (lf 15838576720) (lf 11745353871)) (node (lf 135802505322663) (lf 9150359766565317345310) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056413) (lf 138001058463756) (lf 2056413) (lf 2056413)) (node (lf 16712130805) (lf 12349177868) (lf 16712130805) (lf 16712130805))) (node (node (lf 10551960982613777399830) (lf 1116988376039227438) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592311) (lf 7896017203845363302440) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 882795697320525860) (lf 1925315) (lf 1925315)) (node (lf 3244303) (lf 1098959680723877908) (lf 3244303) (lf 3244303))) (node (node (lf 11342766245) (lf 131951999451166) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 7896107279136445759534) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 13154607172) (lf 15906726059) (lf 15906726059)) (node (lf 3342663) (lf 9002758795676143108132) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208351879) (lf 13087604776) (lf 891820490707484740) (lf 11208351879)) (node (lf 16308953267) (lf 139651399532616) (lf 16308953267) (lf 16308953267)) (node (lf 12544308438262509879316) (lf 1135030259721961556) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727329169461) (lf 1071931485487235080) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7748434236364146507923) (lf 1134993975838007326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614280873) (lf 8264952079822667284510) (lf 136901614280873) (lf 136901614280873)) (node (lf 6241820749) (lf 85221681004558) (lf 6241820749) (lf 6241820749)) (node (lf 2056427) (lf 7305586271203111387150) (lf 2056427) (lf 2056427))) (node (node (lf 1368227) (lf 963870386754863158) (lf 1368227) (lf 1368227)) (node (lf 17114325175) (lf 9298077839840896450600) (lf 17114325175) (lf 17114325175)) (node (lf 16443613413) (lf 1130512369261789222) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 108861583835156) (lf 3162407) (lf 3162407))) (node (node (lf 15772016811) (lf 138549740404776) (lf 15772016811) (lf 15772016811)) (node (lf 972888033719779464) (lf 7084369478396991160372) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104127639757) (lf 14496784464) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391829) (lf 8707755005684329529380) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 12349390886) (lf 1204363)) (node (lf 1062944631225090188) (lf 11677630510) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 9298122882434240004148) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523751535) (lf 2056408) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624270987) (lf 13423108168) (lf 15973417070) (lf 13624270987)) (node (lf 134702591025301) (lf 136354475212896) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 85221278351368) (lf 135804116066455) (lf 135804116066455)) (node (lf 113038991888536552793096246) (lf 1062924286098538504) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 30238650327059) (lf 1134999476013858856) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548459) (lf 8265060166213724373022) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 891797948303196180) (lf 15101321375) (lf 15101321375)) (node (lf 1148555360443678942) (lf 101164599869454) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8412526037914533249156) (lf 112163272949836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630403) (lf 9297969755648862617644) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 138004682096688) (lf 16577781959) (lf 16577781959)) (node (lf 3473717) (lf 82468741185558) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630814725) (lf 3309943) (lf 129754720993328) (lf 4630814725)) (node (lf 131403384971431) (lf 138550545711156) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322848423588385046542) (lf 8855401025763917086774) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1144046262788374702) (lf 828740405888663560) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1171471) (lf 16107462768) (lf 130855037943876) (lf 1171471)) (node (lf 11437512784544503480342) (lf 7895963155152276619294) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 778333) (lf 1071941932593037320) (lf 778333) (lf 778333)) (node (lf 135805189939383) (lf 828752500785184780) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 153933104447496) (lf 1135001675037114412) (lf 153933104447496) (lf 153933104447496)) (node (lf 8389140541) (lf 9298275992726942973982) (lf 8389140541) (lf 8389140541)) (node (lf 843843) (lf 85222218137622) (lf 843843) (lf 843843)) (node (lf 3547567) (lf 7231799298206673846292) (lf 3547567) (lf 3547567))) (node (node (lf 6715398561535624495238) (lf 1144052856904466556) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026930679425286276) (lf 7084369475098456277038) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712081577) (lf 2056376) (lf 16712081577) (lf 16712081577)) (node (lf 3440961) (lf 108861718052886) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 129749620490288) (lf 4764803079)) (node (lf 62125695672361) (lf 123158187999296) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839151123) (lf 9371909865326282195008) (lf 5839151123) (lf 5839151123)) (node (lf 16577896691) (lf 972867688592605192) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722761) (lf 810737553727979550) (lf 1071986468182671468) (lf 9597722761)) (node (lf 9076653869361651925142) (lf 7379481342685233922078) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 137998105182220) (lf 2056415) (lf 2056415)) (node (lf 136905775325369) (lf 8707754992490189996044) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12819095703) (lf 864790095440904244) (lf 12819095703) (lf 12819095703)) (node (lf 4228309039) (lf 7896026211044618059816) (lf 4228309039) (lf 4228309039)) (node (lf 1597603) (lf 1062939682415673380) (lf 1597603) (lf 1597603)) (node (lf 3522841) (lf 101165002522644) (lf 3522841) (lf 3522841))) (node (node (lf 12416524453) (lf 94569274638376) (lf 12416524453) (lf 12416524453)) (node (lf 44535120437257) (lf 8265060175009817395246) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 138001997496390) (lf 1941613) (lf 1941613)) (node (lf 3375437) (lf 118758262046756) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13356032135) (lf 13087637548) (lf 1098986073566904388) (lf 13356032135)) (node (lf 64324987412517) (lf 131955086458956) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003847) (lf 1144052852273938516) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028069) (lf 891813890416492552) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3556941829) (lf 774711505823563816) (lf 3556941829) (lf 3556941829)) (node (lf 1116994424628740264) (lf 7084369466302363254814) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 16980386013) (lf 1130512367651176462) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675216444) (lf 828752500919402510) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 29140078370853) (lf 1144014371850010678) (lf 29140078370853) (lf 29140078370853)) (node (lf 9371810785588483047582) (lf 1134999473396285480) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443547813) (lf 1071947981182058534) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 9932767252) (lf 3326247) (lf 3326247))) (node (node (lf 33538393350181) (lf 100067101294636) (lf 33538393350181) (lf 33538393350181)) (node (lf 15772246155) (lf 9297978767246163886132) (lf 15772246155) (lf 15772246155)) (node (lf 132507057823949) (lf 130852286480464) (lf 132507057823949) (lf 132507057823949)) (node (lf 3359063) (lf 14496858148) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 548871) (lf 3359067) (lf 118758396264486) (lf 548871)) (node (lf 90671650296583557193433100) (lf 117659287601196) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388872717) (lf 9150449850652492824628) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 2056272) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11342520455) (lf 12080021539) (lf 13289062470) (lf 11342520455)) (node (lf 11363716799950764785684) (lf 15033172052) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12618104422856248672278) (lf 9372026971011221946454) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040563618513076) (lf 12349145096) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12080816274) (lf 900812295390167080) (lf 12080816274) (lf 12080816274)) (node (lf 499755) (lf 9150404802561591132190) (lf 499755) (lf 499755)) (node (lf 794719) (lf 1062934733740933134) (lf 794719) (lf 794719)) (node (lf 1139548161054703804) (lf 8781388847497343172622) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 95119098552453) (lf 1008911880586788928) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702576) (lf 9298275998224501112872) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449927719) (lf 12349300784) (lf 7449927719) (lf 7449927719)) (node (lf 3408175) (lf 738672805482364950) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 118758396526630) (lf 7158066364012550996100)) (node (lf 26941189349415) (lf 138550143057966) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854107422429315212) (lf 9298239976024551850036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735087) (lf 15838961772) (lf 8523735087) (lf 8523735087))) (node (node (lf 1206988890263601156) (lf 13691805772) (lf 9002902928456405270596) (lf 1206988890263601156)) (node (lf 9002857885867424759956) (lf 139654083887216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 882790748243132424) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204444672215) (lf 129751499767816) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 100615985488007) (lf 810742501865848876) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 1134993975838146590) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348688) (lf 9932333076) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162371) (lf 107761669537806) (lf 3162371) (lf 3162371))) (node (node (lf 88858040197222780681601030) (lf 136350381572180) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042086981) (lf 8265006130714777223212) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175128745) (lf 108864000450630) (lf 16175128745) (lf 16175128745)) (node (lf 3424567) (lf 891813891356016662) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 107757508788272) (lf 10000375941)) (node (lf 1071952929991475342) (lf 12214501430) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7583965261) (lf 7527172407557188288576) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946225) (lf 828743704423596040) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3154239495) (lf 16644595832) (lf 1062968272603676742) (lf 3154239495)) (node (lf 105015777091735) (lf 9371702681051725103134) (lf 105015777091735) (lf 105015777091735)) (node (lf 778323) (lf 698139315498287116) (lf 778323) (lf 778323)) (node (lf 9372063017957162926262) (lf 891789696731316236) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 253979) (lf 864786796906020910) (lf 253979) (lf 253979)) (node (lf 12953559213) (lf 6715398561528040243240) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 10067337238) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 828753600833699860) (lf 3293449) (lf 3293449))) (node (node (lf 1384489) (lf 100066161770526) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 8264961095818015064110) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080990369708572840) (lf 138001863278660) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3178821) (lf 1071975468637208598) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764917767) (lf 3506559) (lf 134154915053616) (lf 4764917767)) (node (lf 11216124835161333678124) (lf 112163608428616) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1089988771729391762) (lf 9372026963314640552008) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9224480056519836713138) (lf 972868788104249352) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 878307491057238046) (lf 135255768875116) (lf 1204243)) (node (lf 101717107974313) (lf 9150368773764572102686) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056395) (lf 1130534357749841932) (lf 2056395) (lf 2056395)) (node (lf 1121531563521802424) (lf 9395896332) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1843359) (lf 1116991674574110772) (lf 1843359) (lf 1843359)) (node (lf 8523341855) (lf 8855337967672552390696) (lf 8523341855) (lf 8523341855)) (node (lf 7852564549) (lf 16845668388) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 12349243412) (lf 3490079) (lf 3490079))) (node (node (lf 3154485291) (lf 109962437656616) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 1135002771931168814) (lf 14564270279) (lf 14564270279)) (node (lf 68726792429613) (lf 1130533262130511942) (lf 68726792429613) (lf 68726792429613)) (node (lf 3539279) (lf 1062950678135930916) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 882806693175001126) (lf 1204357)) (node (lf 130303739125925) (lf 138550008840236) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 9371864822732938641460) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368016167116) (lf 130856380489838) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 110512261111941) (lf 12214255651) (lf 134152767570000) (lf 110512261111941)) (node (lf 99517816152213) (lf 17046683732) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 9298276037806919712880) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135043461982748852) (lf 9002893888271801679880) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1237015) (lf 92364614426664) (lf 1237015) (lf 1237015)) (node (lf 516139) (lf 7896071241543333707806) (lf 516139) (lf 516139)) (node (lf 8523604055) (lf 738675560972320788) (lf 8523604055) (lf 8523604055)) (node (lf 2089087) (lf 91268994875406) (lf 2089087) (lf 2089087))) (node (node (lf 99517413499013) (lf 918844288233209928) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559225) (lf 9371729710346070769708) (lf 12953559225) (lf 12953559225)) (node (lf 1958119) (lf 138001997414448) (lf 1958119) (lf 1958119)) (node (lf 3178801) (lf 747680004737122326) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 14496874534) (lf 2483101701)) (node (lf 61026184060943) (lf 109963242962996) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449747527) (lf 8855301946572114755638) (lf 7449747527) (lf 7449747527)) (node (lf 132507192058031) (lf 16846274670) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11610988683) (lf 14362632278) (lf 1071964470836330564) (lf 11610988683)) (node (lf 1499191) (lf 6346436652957855711262) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 1130512367248523272) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775308983) (lf 78074720927756) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 819742003734659206) (lf 918828892922937388) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056371) (lf 9298122870339612098590) (lf 2056371) (lf 2056371)) (node (lf 193520556818512) (lf 738675561106538518) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227907) (lf 9530114062) (lf 3227907) (lf 3227907))) (node (node (lf 100617059377319) (lf 138551552344148) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115943859833552900) (lf 9150503889449974857772) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712081637) (lf 14497022107) (lf 16712081637) (lf 16712081637)) (node (lf 3391803) (lf 1071957876451164182) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13153894448) (lf 13221666949)) (node (lf 26941189365801) (lf 136351656640566) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750395977) (lf 9150503900445091135552) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510795824) (lf 81372987424776) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11745222795) (lf 17046986878) (lf 129756868477008) (lf 11745222795)) (node (lf 135802102669463) (lf 7895981169550786134046) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827037) (lf 747682759690207244) (lf 1827037) (lf 1827037)) (node (lf 206716307161204) (lf 882806691430170636) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302559) (lf 918841538044854318) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 8264925063722461151272) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 90170355744804) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 882786895388868628) (lf 3244301) (lf 3244301))) (node (node (lf 26940786647049) (lf 10603888670) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035937878814244998) (lf 8855301942174068244526) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449976939) (lf 1062957274601717828) (lf 7449976939) (lf 7449976939)) (node (lf 3342661) (lf 130851950936086) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208302727) (lf 13087522846) (lf 15972810800) (lf 11208302727)) (node (lf 12148170899) (lf 131954818023496) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 8855446073854818779212) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867061) (lf 891787497708060680) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161191059) (lf 86867056287774) (lf 14161191059) (lf 14161191059)) (node (lf 136901614297257) (lf 7084360459103108497438) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321749) (lf 698140415144149006) (lf 6510321749) (lf 6510321749)) (node (lf 2072827) (lf 828743704826249230) (lf 2072827) (lf 2072827))) (node (node (lf 319523) (lf 900819991971561526) (lf 319523) (lf 319523)) (node (lf 17114341567) (lf 8265060171711282511912) (lf 17114341567) (lf 17114341567)) (node (lf 2007269) (lf 138001058676774) (lf 2007269) (lf 2007269)) (node (lf 3227941) (lf 8707745989688981749780) (lf 3227941) (lf 3227941))) (node (node (lf 11611234443) (lf 123156577386536) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 9371954891426951331886) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091627) (lf 13288824902) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293523) (lf 12349374500) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1062950678270148646) (lf 1204359)) (node (lf 130303739076749) (lf 105564793733166) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 1135006070466052148) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298226494919463764140) (lf 1769499) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9597722763) (lf 12886237248) (lf 1769656) (lf 9597722763)) (node (lf 134702859493557) (lf 138552827412566) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441649815) (lf 1130493675550572552) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827109511223) (lf 9002902895471056437256) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3691241495) (lf 1080971124227833896) (lf 3691241495) (lf 3691241495)) (node (lf 94905178124558540946620442) (lf 9150485867354883948574) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523603999) (lf 101165472841748) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544365527102) (lf 118756785651726) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6641602578041397330052) (lf 1117002671837872200) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 614467) (lf 810742496564248620) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 14496522288) (lf 16577847527) (lf 16577847527)) (node (lf 3375413) (lf 9076545764274534137878) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 108863999754288) (lf 4630618117)) (node (lf 91277957943850287122169870) (lf 123157382692916) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449698319) (lf 9371864823832450269238) (lf 7449698319) (lf 7449698319)) (node (lf 1144046262788374758) (lf 6051162634893771505672) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 13758734477) (lf 15033720928) (lf 1098997069488488516) (lf 13758734477)) (node (lf 11437512784544503578662) (lf 7084306415907579953182) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354006221000) (lf 118757658787848) (lf 136354006221000) (lf 136354006221000)) (node (lf 140204310323415) (lf 828744804203675660) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963870386419851398) (lf 1080958479508570156) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548349) (lf 9150666011339979096094) (lf 1548349) (lf 1548349)) (node (lf 123709958095064) (lf 101165137092630) (lf 123709958095064) (lf 123709958095064)) (node (lf 3416479) (lf 130851414065166) (lf 3416479) (lf 3416479))) (node (node (lf 100617059360903) (lf 1135039060579942512) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026932878649893058) (lf 9298239971626505338924) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16711983273) (lf 138004682702958) (lf 16711983273) (lf 16711983273)) (node (lf 3350935) (lf 8707745990788493377558) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3473789) (lf 1071965570347876400) (lf 1006706695)) (node (lf 62125695688745) (lf 112163071557696) (lf 62125695688745) (lf 62125695688745)) (node (lf 12396716473473078755400) (lf 1116998268757901376) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175194349) (lf 82472499068936) (lf 16175194349) (lf 16175194349))) (node (node (lf 96217938911371) (lf 774708756708950046) (lf 15972810832) (lf 96217938911371)) (node (lf 135801968320663) (lf 9297933719155262193694) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 882790748511567884) (lf 1810587) (lf 1810587)) (node (lf 136905775554745) (lf 972885281047347212) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10551960982613777399822) (lf 1144009973803499566) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592303) (lf 9150395800859894513704) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 891802896575283236) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 9932505108) (lf 3375385) (lf 3375385))) (node (node (lf 12416524455) (lf 136350046027806) (lf 12416524455) (lf 12416524455)) (node (lf 44535120453701) (lf 8855337970971087274030) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943819) (lf 13154345028) (lf 16040943819) (lf 16040943819)) (node (lf 3375433) (lf 91270471270436) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13355835527) (lf 11543085091) (lf 107764488208452) (lf 13355835527)) (node (lf 16308920467) (lf 13690896460) (lf 16308920467) (lf 16308920467)) (node (lf 12544308434414017740820) (lf 1144037459110920276) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 139104933028083) (lf 1098953083654111240) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 1135014319085289502) (lf 1220629) (lf 1220629)) (node (lf 136902151184553) (lf 8855247890182446678046) (lf 136902151184553) (lf 136902151184553)) (node (lf 8389369941) (lf 101165472792590) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 972859992413749262) (lf 2072701) (lf 2072701))) (node (node (lf 1400995) (lf 963877534855512118) (lf 1400995) (lf 1400995)) (node (lf 12819226783) (lf 9371864816135868874792) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 91269867634726) (lf 15906676933) (lf 15906676933)) (node (lf 3211559) (lf 118757188567060) (lf 3211559) (lf 3211559))) (node (node (lf 8633859947400709554314) (lf 139649252048936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 630859) (lf 7379517383576880857140) (lf 630859) (lf 630859)) (node (lf 139104127639725) (lf 16846094416) (lf 139104127639725) (lf 139104127639725)) (node (lf 3424597) (lf 108862657576996) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 7305793449980110340134) (lf 1335435)) (node (lf 1062952877763674252) (lf 117659421818926) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464516) (lf 9150593965840568942644) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826572574767) (lf 1071986464089030764) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7453250302387237781643) (lf 13422362691) (lf 16376070260) (lf 7453250302387237781643)) (node (lf 103915996881045) (lf 138553498501216) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571270) (lf 137997836484616) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204444672243) (lf 1071931485487497224) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 47832447049751) (lf 1135014319756378152) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548443) (lf 8855355976573503766558) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 1130512368053829652) (lf 17114587351) (lf 17114587351)) (node (lf 1148555360443678910) (lf 1071957875914293262) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 8412526040113556504708) (lf 1080976073842098252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 7527091331768779194412) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 134150821412912) (lf 16577781927) (lf 16577781927)) (node (lf 3506485) (lf 118757322522646) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 130854232637488) (lf 9463472261)) (node (lf 131404458746023) (lf 139650057355316) (lf 131404458746023) (lf 131404458746023)) (node (lf 12322920488879407054862) (lf 9150548930943806783542) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1144046262788341934) (lf 7305550239107557474312) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 25840603750411) (lf 16107044931) (lf 1062958370958999622) (lf 25840603750411)) (node (lf 101717107957927) (lf 8264898036627138740254) (lf 101717107957927) (lf 101717107957927)) (node (lf 761939) (lf 1130534357481406472) (lf 761939) (lf 761939)) (node (lf 9372063017957968363734) (lf 7305649320498383061004) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 18790662164) (lf 1135014320024813612) (lf 18790662164) (lf 18790662164)) (node (lf 4094074925) (lf 9372080983420424912926) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 118757323137046) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3383707) (lf 675621313334919188) (lf 3383707) (lf 3383707))) (node (node (lf 8486322024707362447522) (lf 92369580261406) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1026932878448541828) (lf 7379517380278345973806) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16174882985) (lf 891820483057057819) (lf 16174882985) (lf 16174882985)) (node (lf 3473729) (lf 118757322784790) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1543626759) (lf 3383707) (lf 130849266335792) (lf 1543626759)) (node (lf 62126769446957) (lf 131954281152576) (lf 62126769446957) (lf 62126769446957)) (node (lf 102158438002440724053245970) (lf 8855446067257749012544) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 9002749773083725561864) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171597) (lf 878300893987373086) (lf 15839461484) (lf 1171597)) (node (lf 9076626847213796245654) (lf 7527055295275178770462) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826971) (lf 118757658820620) (lf 1826971) (lf 1826971)) (node (lf 16712114393) (lf 108861046964236) (lf 16712114393) (lf 16712114393))) (node (node (lf 12819095695) (lf 98966985932852) (lf 12819095695) (lf 12819095695)) (node (lf 4228309023) (lf 8265006128515753967656) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 1071946881670430756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 118759605043220) (lf 3359007) (lf 3359007))) (node (node (lf 11342749833) (lf 95668786282536) (lf 11342749833) (lf 11342749833)) (node (lf 1477224663142154308) (lf 8855355985369596788782) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 68727060930667) (lf 118760543928347) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391821) (lf 1098968476816900132) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7305658333200028598407) (lf 11677319203) (lf 1107993272821661764) (lf 7305658333200028598407)) (node (lf 33538661720085) (lf 136353133035596) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426781003799) (lf 8855446079352376918102) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028021) (lf 101164197216264) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5704425477) (lf 783718705078321192) (lf 5704425477) (lf 5704425477)) (node (lf 1116998273120780456) (lf 7527091324072197799966) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16980353229) (lf 85221681266702) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050138345532) (lf 7231862345302922264590) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274378863047984037892) (lf 900825489529700416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 8855401018067335692328) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 1130534359494672422) (lf 15369543845) (lf 15369543845)) (node (lf 3375405) (lf 1098997066267262996) (lf 3375405) (lf 3375405))) (node (node (lf 26941055082509) (lf 105564659515436) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053954476615417994) (lf 864790090139303988) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057823917) (lf 138004682096720) (lf 132507057823917) (lf 132507057823917)) (node (lf 3408215) (lf 130852890460196) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 1098969576328527910) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 123156845821996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162573) (lf 9298023803242437673012) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 129756868862060) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13490004103) (lf 12080930868) (lf 14497022032) (lf 13490004103)) (node (lf 11363716799950764670996) (lf 16107044948) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 12618104422856248573974) (lf 9298240000213807661152) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135043461982863540) (lf 882780299124572168) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 98966046916740) (lf 900827139132686376) (lf 98966046916740) (lf 98966046916740)) (node (lf 499739) (lf 9297978755151535980574) (lf 499739) (lf 499739)) (node (lf 8523620447) (lf 1071941932995690510) (lf 8523620447) (lf 8523620447)) (node (lf 1139548161054572732) (lf 90169483231246) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 125905692598437) (lf 1080969474624847936) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028272) (lf 7379481350381815316524) (lf 175926223028272) (lf 175926223028272)) (node (lf 7986798663) (lf 16845832240) (lf 7986798663) (lf 7986798663)) (node (lf 3457327) (lf 828752501456273430) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3342691) (lf 1071947978161913894) (lf 1089541)) (node (lf 26941189349391) (lf 139649654702126) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062970472097415308) (lf 9372080995515052818484) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735787) (lf 16846258284) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1207006482449645572) (lf 1335380) (lf 108864805060676) (lf 1207006482449645572)) (node (lf 9002839869819446395028) (lf 138555109113976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 1130511267736879112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204444672183) (lf 130851011411976) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 118208171532423) (lf 819749701120606252) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056383) (lf 8265105202209998159902) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348688) (lf 10403086356) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3187075) (lf 891790796914212878) (lf 3187075) (lf 3187075))) (node (node (lf 88859811084653856798556166) (lf 136347495596099) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412128261) (lf 8855301941074556616748) (lf 46734412128261) (lf 46734412128261)) (node (lf 16711999689) (lf 138001998348358) (lf 16711999689) (lf 16711999689)) (node (lf 3506487) (lf 101165136740374) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 118760409694256) (lf 11074117765)) (node (lf 1071961176664260750) (lf 117659958689846) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223433) (lf 9371846814931498893376) (lf 6510223433) (lf 6510223433)) (node (lf 62129856716849) (lf 7231790284410349322248) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3154370575) (lf 16912769148) (lf 14497136710) (lf 3154370575)) (node (lf 135802505339063) (lf 6641602572536254922782) (lf 135802505339063) (lf 135802505339063)) (node (lf 1007711) (lf 1130484879725854732) (lf 1007711) (lf 1007711)) (node (lf 9372058511608756486326) (lf 76971183046668) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1302683) (lf 878307492130979886) (lf 1302683) (lf 1302683)) (node (lf 16980123837) (lf 7379481348182792060968) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 16845553686) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 747678907372978196) (lf 3326217) (lf 3326217))) (node (node (lf 26940786663461) (lf 105563719991326) (lf 26940786663461) (lf 26940786663461)) (node (lf 118210990497927) (lf 8855256906177794457646) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117019166727536808) (lf 118760409694235) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3195205) (lf 1098997066401480726) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 3539327) (lf 1769520) (lf 4765048839)) (node (lf 1466419) (lf 13422461000) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 963882476215369804) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 9002758780282980319240) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 900809546275553310) (lf 135255903092846) (lf 1543675923)) (node (lf 136901614297269) (lf 9297942726354516951070) (lf 136901614297269) (lf 136901614297269)) (node (lf 1663131) (lf 1098963530625744908) (lf 1663131) (lf 1663131)) (node (lf 2056315) (lf 1062968268711362572) (lf 2056315) (lf 2056315))) (node (node (lf 1843393) (lf 1135006073083625524) (lf 1843393) (lf 1843393)) (node (lf 12953575607) (lf 9150485872852442087464) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 91269867372582) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 7305793440084505690132) (lf 3522847) (lf 3522847))) (node (node (lf 3020251147) (lf 112161460944936) (lf 3020251147) (lf 3020251147)) (node (lf 119310502125705) (lf 8855401021365870575662) (lf 119310502125705) (lf 119310502125705)) (node (lf 59930162339885) (lf 1071965573368102982) (lf 59930162339885) (lf 59930162339885)) (node (lf 3244369) (lf 1071957877390688292) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 891813892429758502) (lf 1335429)) (node (lf 130303739125901) (lf 139649520484396) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 1008905279020630068) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167084) (lf 130856380227694) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13490266249) (lf 12215148598) (lf 1507408) (lf 13490266249)) (node (lf 134702322573477) (lf 123159664394326) (lf 134702322573477) (lf 134702322573477)) (node (lf 122610110881991) (lf 2056219) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 107761266884616) (lf 2023543) (lf 2023543))) (node (node (lf 2080563219) (lf 107213658685480) (lf 2080563219) (lf 2080563219)) (node (lf 516123) (lf 8855301933377975222302) (lf 516123) (lf 516123)) (node (lf 6376054815) (lf 747682760227078164) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902529118) (lf 101164599607310) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125906229502117) (lf 109956800512067) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624304824) (lf 6715425585324827770924) (lf 106115624304824) (lf 106115624304824)) (node (lf 2023655) (lf 10402529328) (lf 2023655) (lf 2023655)) (node (lf 3211569) (lf 828753600967917590) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 3375473) (lf 129753513033766) (lf 4630585349)) (node (lf 25841409253391) (lf 112162266251316) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436399631) (lf 9371846809433940754486) (lf 5436399631) (lf 5436399631)) (node (lf 140203907735727) (lf 16375832692) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13758472331) (lf 14362001475) (lf 1098986069003206724) (lf 13758472331)) (node (lf 65424633258023) (lf 6420223629252828135454) (lf 65424633258023) (lf 65424633258023)) (node (lf 136904298930377) (lf 85221278613512) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204310421719) (lf 5534689831825006821388) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963857191810515078) (lf 918841537910636588) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1400987) (lf 9371909846634584522782) (lf 1400987) (lf 1400987)) (node (lf 193520556802128) (lf 747682760361295894) (lf 193520556802128) (lf 193520556802128)) (node (lf 3293443) (lf 1098997065864609806) (lf 3293443) (lf 3293443))) (node (node (lf 96218610196615) (lf 139651063988308) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907840344261) (lf 9298077842039919706156) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175112393) (lf 129754721378412) (lf 16175112393) (lf 16175112393)) (node (lf 3440955) (lf 1107986673470193686) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 108857020432432) (lf 13221798021)) (node (lf 35737416622125) (lf 138550679928886) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843418185) (lf 9298077853035035983936) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 6124994647185017716744) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671480967) (lf 17046683715) (lf 135254426697808) (lf 10671480967)) (node (lf 100617327796375) (lf 8264916051025648255006) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810643) (lf 85221546786828) (lf 1810643) (lf 1810643)) (node (lf 25233924214) (lf 101164465651724) (lf 25233924214) (lf 25233924214))) (node (node (lf 10551816850382935736334) (lf 95663149309998) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1135012671898681516) (lf 9371729708147047514152) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892515) (lf 137999715532836) (lf 1892515) (lf 1892515)) (node (lf 3162383) (lf 81369229557780) (lf 3162383) (lf 3162383))) (node (node (lf 101716168335525) (lf 117658348077086) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486466154191170060422) (lf 9371810776238875213870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 1071964473856475204) (lf 16040960235) (lf 16040960235)) (node (lf 3162439) (lf 828753601907441700) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355786375) (lf 11275624488) (lf 16375513136) (lf 13355786375)) (node (lf 16308936883) (lf 136352864600136) (lf 16308936883) (lf 16308936883)) (node (lf 12544308438262509879364) (lf 9150666036628746534988) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 66528305913909) (lf 74772159791112) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013723795) (lf 963877533244899358) (lf 12013723795) (lf 12013723795)) (node (lf 106115288703145) (lf 810734799982854174) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321741) (lf 738675560569667598) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 81373390077966) (lf 2089211) (lf 2089211))) (node (node (lf 417827) (lf 900827140072210486) (lf 417827) (lf 417827)) (node (lf 12819292335) (lf 8855355982071061905448) (lf 12819292335) (lf 12819292335)) (node (lf 1876165) (lf 882796796832153638) (lf 1876165) (lf 1876165)) (node (lf 3309861) (lf 107762072190996) (lf 3309861) (lf 3309861))) (node (node (lf 15772000427) (lf 131952670539816) (lf 15772000427) (lf 15772000427)) (node (lf 13490495625) (lf 9372026949020989390894) (lf 13490495625) (lf 13490495625)) (node (lf 132507057873101) (lf 13288562758) (lf 132507057873101) (lf 132507057873101)) (node (lf 3342675) (lf 107763145932836) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1071957877524906022) (lf 1335431)) (node (lf 846771849111306380) (lf 109962840309806) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629957) (lf 1144013269855010868) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007367613317292) (lf 1769627) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13624254603) (lf 12885450816) (lf 1071986466035187820) (lf 13624254603)) (node (lf 101716973625493) (lf 139652339056726) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 747682759421771784) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440148023) (lf 108860778528776) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5838725143) (lf 1116985077504344104) (lf 5838725143) (lf 5838725143)) (node (lf 1564861) (lf 9371846796239801221150) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 101165002874900) (lf 15101321431) (lf 15101321431)) (node (lf 115457101795695841518534718) (lf 9529851918) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412526040113757855906) (lf 1144024267454660680) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 680003) (lf 7896017206044386557996) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 129752774836272) (lf 16040911047) (lf 16040911047)) (node (lf 3391797) (lf 91269531746326) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483200005) (lf 3211639) (lf 12348686384) (lf 2483200005)) (node (lf 91277957943849737030778894) (lf 131953475846196) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7449665551) (lf 1135007169977679926) (lf 7449665551) (lf 7449665551)) (node (lf 9372026984762366017710) (lf 630578717843881992) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 112711552835717) (lf 15033172035) (lf 14497120324) (lf 112711552835717)) (node (lf 11437512784544503578646) (lf 7379454321087469649950) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454570696) (lf 1062934733338279944) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140204310323383) (lf 82472767504396) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1543675913) (lf 1080971124496269356) (lf 1543675913) (lf 1543675913)) (node (lf 4362575925) (lf 9298239963929923944478) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 882790749182656534) (lf 843877) (lf 843877)) (node (lf 3449251) (lf 6124994653782087483412) (lf 3449251) (lf 3449251))) (node (node (lf 127005875364007) (lf 1135043456478969976) (lf 127005875364007) (lf 127005875364007)) (node (lf 918844288368394372) (lf 7527082325669036064814) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15369576617) (lf 1507483) (lf 15369576617) (lf 15369576617)) (node (lf 3375425) (lf 107762206408726) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1543577607) (lf 3506557) (lf 13288128560) (lf 1543577607)) (node (lf 62126769446959) (lf 12885590080) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 1135012667535818816) (lf 1728595) (lf 1728595)) (node (lf 16175186156) (lf 828752500516749320) (lf 16175186156) (lf 16175186156))) (node (node (lf 96217938911367) (lf 783715955963707422) (lf 16375513168) (lf 96217938911367)) (node (lf 7010591510958326464662) (lf 6715398556030482104350) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 891797947766325260) (lf 1827027) (lf 1827027)) (node (lf 16712130777) (lf 107761535320076) (lf 16712130777) (lf 16712130777))) (node (node (lf 86441664369572064459407374) (lf 819754099167117364) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 9297969753449839362088) (lf 4362592287) (lf 4362592287)) (node (lf 1990851) (lf 1130512369127571492) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 882806691967041556) (lf 3424537) (lf 3424537))) (node (node (lf 11342766217) (lf 138549069316126) (lf 11342766217) (lf 11342766217)) (node (lf 40136939708425) (lf 9371846805035894243374) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 16845930564) (lf 16040943787) (lf 16040943787)) (node (lf 3457353) (lf 101166076002340) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208417415) (lf 11544059948) (lf 118760410644548) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 117661435084876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262509764628) (lf 1117024657037197396) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136905641320629) (lf 9127198728) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3556941843) (lf 1144003926154002462) (lf 3556941843) (lf 3556941843)) (node (lf 864792845495992488) (lf 9150395795362336374814) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389369933) (lf 882790748645785614) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347548) (lf 82472901722126) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1466531) (lf 1116992774085738550) (lf 1466531) (lf 1466531)) (node (lf 17114325167) (lf 1080956277062533160) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 118758397141030) (lf 15906676901) (lf 15906676901)) (node (lf 3227943) (lf 1062930883168305172) (lf 3227943) (lf 3227943))) (node (node (lf 1417261) (lf 95669054717996) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 819754093865517108) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 129752774836304) (lf 130307900154029) (lf 130307900154029)) (node (lf 3490133) (lf 11006509092) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 882796791798988838) (lf 1597579)) (node (lf 8707709974640019669132) (lf 123156980039726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990904631520952460) (lf 9298167918430513791028) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584210991) (lf 1130534364192292972) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 13423370312) (lf 16510287990) (lf 1155085)) (node (lf 134702322458773) (lf 139653010145376) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 101165472743432) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775538391) (lf 1098953083654373384) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100615985488019) (lf 1144006675268616232) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056381) (lf 9150503881753393463326) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 85222083919892) (lf 14967038111) (lf 14967038111)) (node (lf 1148555360443547838) (lf 12349194254) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1368103) (lf 1135019269370642508) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 8855256905078282829868) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 1269808) (lf 15503777959) (lf 15503777959)) (node (lf 3522869) (lf 1107967979624464406) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 135252279214128) (lf 10000343173)) (node (lf 131403384938639) (lf 105565330604086) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879004368910) (lf 9150593966940080570422) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1144045712696983726) (lf 639585919246123016) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 2080497675) (lf 16107724912) (lf 1071965570347958342) (lf 2080497675)) (node (lf 101717107957911) (lf 8855193846986918133790) (lf 101717107957911) (lf 101717107957911)) (node (lf 761931) (lf 10402988040) (lf 761931) (lf 761931)) (node (lf 9372063017957968363702) (lf 90169349013516) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 153933104447496) (lf 1144008874291871788) (lf 153933104447496) (lf 153933104447496)) (node (lf 8389107765) (lf 6420241649148895789096) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 1062934734277804054) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 82473304375316) (lf 3178761) (lf 3178761))) (node (node (lf 8486285992611741450374) (lf 94568603549726) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 7527091332868290822190) (lf 1630279) (lf 1630279)) (node (lf 16711753897) (lf 891820488761327684) (lf 16711753897) (lf 16711753897)) (node (lf 3506497) (lf 1062931982679932950) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617368583) (lf 3408255) (lf 655408) (lf 2617368583)) (node (lf 62126769446953) (lf 136352327729216) (lf 62126769446953) (lf 62126769446953)) (node (lf 16309215443) (lf 9298239982621621616704) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 90169080578056) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171593) (lf 819744752982736926) (lf 15973679214) (lf 1171593)) (node (lf 9076653869361651826838) (lf 783713202218582046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 1062934733606715404) (lf 1728715) (lf 1728715)) (node (lf 16712114361) (lf 118756651696140) (lf 16712114361) (lf 16712114361))) (node (node (lf 14966579343) (lf 107214463991860) (lf 14966579343) (lf 14966579343)) (node (lf 8523341879) (lf 7527172394363048755240) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 1130534359360454692) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 1062950677062189076) (lf 3408159) (lf 3408159))) (node (node (lf 12416524425) (lf 98967321215016) (lf 12416524425) (lf 12416524425)) (node (lf 119310502125765) (lf 9150503890549486485550) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930637) (lf 118760544624710) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490125) (lf 11006246948) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122313) (lf 11678277678) (lf 13154844740) (lf 1122313)) (node (lf 64324987297813) (lf 138552156323916) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 9150593984532266614870) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641205941) (lf 118759604944904) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5704687637) (lf 810740302842593320) (lf 5704687637) (lf 5704687637)) (node (lf 1116998273120764072) (lf 819741999237611550) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 138553499295948) (lf 137998239399950) (lf 138553499295948) (lf 138553499295948)) (node (lf 114852565098911132447113276) (lf 7305649321597894688782) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414891845003001860) (lf 918839888039215168) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702576) (lf 8855446054063609479208) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892455) (lf 1098969578946330662) (lf 1892455) (lf 1892455)) (node (lf 3391789) (lf 14496727060) (lf 3391789) (lf 3391789))) (node (node (lf 59926672416805) (lf 109962706092076) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 7896071253637961613364) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 655387) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424599) (lf 134151425392676) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p39317 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x495a92cc16d0b1606a28cec5932339495e1f583baa4ab08a40d35253835a18ea928c22301b1493e00480150205493626c841c8923154431f448d89221234274524b8456069a924c5510d0547de35f86310ab912961cd83e323ed128e25184d7094945d603d9174a2230e6488852478b0e11fc1e15245901e1d1216fc06b01210b7616e832105bd490e2b686dd0b8d49062b686df0b8d48fe02e8093000d1d4e064877710721d4a91ec495079d48ee0068009025948e6004812ea46f196c36a86c287930e6c1e442ab80ea0f32153c2ab06320a9a002c07b000948d624983c8a46748cc6038341172148ce19d833706722e6a09ac4d3099a0dcc38f4131826a0054098468d8d4e466a343c171008e065230bc68d0a861a1a309c6170a82184a3c0c8350f0148c6336866f18ad48be0f28234a45b15f40ce522b8cb61a12163c2c705820cca914c36f05ad489e074812e82fb05ac019820302f948962e786148d8b196c34446c18d82152c36241c38b3a070a911c36922d548861cc84f907791ece43383150f861eca3d2c8410f49487e3498c40a43b1afc35e82d5093d486e166849ea43305d40f68024a42f088c31c5215802e1572903c02d240d484e1c98067078548461358332a41f0c741978216a41b05cc2cc855ca417443439f520981e2123423247cf87b21f3a903c16b07b2072402c817d240b020c3b5c76b2407212c3a0479190721e42900c8490f191f3e3e7808310921cfa8ffc1eb048147f623791fb90a61fd642087f490631ba441851f987320fb48fbc04307751f3e1c9816d0ee61f3c0d48697078547d61f585c0a3e716342e151f1889627b28f7c3150f6e21743d551ed82d6453c0c0484f86aa0e0239ac84f0e6a204c29451eb86aa0e0a41fc8530d961cde39b883ea3d30cec37c51e789e21bda1d4c39107513ac6019803b1d61479642487cea3c71354273841ea3c305ac0be46f98dd21be28efc2410c71477625384b4a3b71ba419f86f8a3ab1bc48ea51d98e9a1db28ebc63903d60cca8eac65d09d1474e0748102a3a30fd4277840ca39f14841bc8720a383470429451cd8dde147435c871ea3971c741658248a39305141ae811502a5471e0a28361018e05528c9c355232547161a085e90df9470e29591c1870a46fe40c881b0f7d1c26377836d0a321c7c2ca834709f61c242e7810aa37b14648dc51bb89ee177c41851b98dde0db439051b7890a46d63ff8760a36713f438451b1889646be30d90d482171bb438387090cb615cc2ae4105820a003408541d982e201042bd829903b2066a395c0070e561ca28d6c5d507f90f4603c83d0a3571bbc34e871f09ae19928d4c52b0e2a469e87e8810a34b20543abc8410ead0f461cd849b0b360f428d1c3770e4546862b783b4a33f15c40e985c4a33b05cc16481d50381466e1b9871ca33315b42e1519784e60cca8cac26b05b1464e19d8384a323006c097518f86960d340ce47238dde1c8a8c6c39902e2013c012518b87c2460a8c4c575082e0ef2683cd091a0e13a28c3c57d009e0ee23e5c80f0f954616425876aa30716448c0477181d60cca399c7330ee102760a5809c87970e6c1e5518187360f328bfc5970b3e090a8b6c17322d945d61cd9174a2db164c0e0475da2da1d728bec619048d45ee21d910b8e721d8a39ec73d0eb91bde37486f68fc7442c3f151798b9e18d28bbc6ef038616642ce8722a2eb167c1e651738b3a07028b8c173038545be074812ca2db2174408516b83d6091a8b4c39b07a1459e8a8852aa2cb0e6c2cf83d0a2c705cc2cf81c2a2c307ac300821c8e9b20e43a647e190ba1f82415c8391055457e27d8a7ea2bb196c341479f89f2107a39dc73b0f3d456e27d91598696455e3768708a2ab212c3e340058b3e0702000c005000215842f583a9105620e43e4515390221fee42e87fa8e731ce43f1477f90a21dfa39ec73d102214aa8a8d1071025200640d88008fff1cdc3ff514f8f96203c3b7514d89fa10928a5c34522611c76377871ca29319b419f86faa28f173c307482f905e193a8a2c7991082214a8a1c5950c6945060f582428b97163c2e045c98b9214fc2e5513f8a96154431a513d8a7e150431a485b8b2a1afa417c85b10ba20ba419c739106544ee87e884ca2731bac288861b0e1d44de18182b6a26b0b84194824aa26705d40bb8332a26307ac10e50f78dd6186c87b512f8dda0d34305870aa25b0d4c889512ba22e0e0a894d1170701449e0c18349042d1e5e4288796a24b0e741cf84e8a247116424251218512446288fc39b0b2e01e41e6511d84d6446288dc33b14e144660f583490665445e88387b8a22b1cf43fd8484a22709a415b51118af20eea887c769221b21243b9463da1e60e1a31dc63b0a9218f240fc3810f831cec3e0478b8e761e2a393c727103e14f2885c83510c51e1e41a87868f0721743c1510981d20092418c64f0dfa20c4883c851109d44063759100a20b1edc881c85d0eb9440628981450c360d9438a815521ff21943b2c81b0ec943f642e885aa1f70c6416c50f98692086287bc3590a221c5487ac38521e7216c42e87b69dc73b8476386451dc543c622583898a0a14aa1c3c38906020e1a877c1450a120d5c0a950ed84ae187c3284c6f87ee1072297c44b088631ba296c52f097614b2875c353070d43a62ec832f09d1) (ReplayFast.packedGroup 6 0x4602980c04101214bfe1a49130a5fb02d421052fb80da024297cc57103314bde0ef8090a5eb019c2c5924aa5e7164c2b881c1037e066c88e8198a5e315f40cd52ef86460872976c57d03310f3603783cc884f01040ca44218842134421352eb847e16648b8484b847e212a974c37105b54b9e13c8104a5cb19d42ae52e3829a05a2970c367071d4b7e29487eb10254b7613582a0a5b716740df52d983e6157296bc5490c1921464288f069e0b1654782485190a24b562178ff690a321441f48ff4a5a70534968c52302d14b3e89e91f2a4ff16342b586550b85489e2b585c2a39715b42c786d30b853c0e1b983329e0344fc3634efd89f61c0a77dc06b244d3be62cb91689d5713e420e4851a3963fdc93d92cf1dfe3be4428858d25a203847558efd1df63c0437185c9096e49fc32a85331e06086c213820117513bf61ff840525963bf2964c56507554b1e11481a6a3974b3c9638ff724f63bfc8e592c91fda1b8c93f858d10a14b460ef8efaa59f3fdc93d91d0a59b0c5c17052cb80860eda964c1df1fd94b1e7808ff724f610bc7f852c58b1e1b642e352c3977a04745e9528f8b1e1b4c9474fe98cda3fa2960c27101e54afe3f387c8a57b097487b527b80de0f2a92ac52102c1491e1fc809c9aaf35546ab84e8a26b0dbc89a521d86520b828fbc72f0ef147d620283a8a3a310bc7fa51cb9dfe0f5477e51c59df610bc7f151bda206054a8ddc167096d43ee87d838ea2ef15d41dc51498b6a1b5c36e86650ab943a61b782d89e0b44fc35e485d8b1a45e2428c42f085a3c12425c599037d1f3e2c487ce909316548fb48418b3a487241cc069230120d637491ba905b0dcc8e5482782e645da412c6f321d1208e322927a9037016492a48198726491a407c6e923891c2638491bc901b110c8e8480b8ade47d20a7c145029d05560a281548dff1ba437f418182d606020bfc16b02fd0eb61c883ac82af05140ab4153828a054a0a8c14502a106ae0b681aa834b05b40d243c387260f0a0d3c16d034d1c4637587108e2f1bac38b47138dd61c4a387c6eb0e1d1f0e37491488df71ba437d46fd8dd21bf238ac6eb0e291ea63e187a88ecf1f0c3b3475b8f861d6a3f6c81b0fd91fde40d88188fbf206c3fb47b590361f7a3acc81b0eb11cc63da87308e8f1ed43a347b1901e1ec2397c80f0e5d1f5e41a87d68f3321043cc47eb90a21faa396c8510e591f7642887dc8fdf21743f747a190ba1e823d7c82d0f5d1f9e41c87e68e97212c3a5472590921c9229ec8270a792026412853c900f208c29e44cb901a132a402c80909951fbe40284ca8fdb202c26547eb900e132a22ec7ef08b91ec63f6845c8f5f1fac22e43158f620c523d6c7af06291cb63d68314800f1cb400347258e4a001a397c72f000d1cc63988006a4b3019c92c42ab87360aaa916c171245905f62b1817ca4130e7c9044eb1806e3ac28d6c39d235946ce37691b2a38f144c8e3518f82e2463a8c4c399231146861cc91a0a33f164c8cf515f89f2457a079c14901e51996378866483eb05d40fa471b8dde1c6a38fc6ef0e3d1c863778720837f05cc0df41bd82e606f21fec39d07f906760b8819c833705c40cd419782e2065a0ccc171033106ee0b981ba876f0e641db43bd87320ef22ecc6f30bb11c1e37687068e0b1bb438247038dda1c0a1e7c39b079d09de0bb827688cb0e7c232419582e206520b0c14702c11c2e376870a87730e641dc43b587320ed28b9c07722e5467603b919ca5770dcc8e651cf8dde473a8b1c07b22c5461e1cc9186a25f13f489752b986520c8c16c52b7847e18ea110c2cd246d086e10d831b04414ad60379180a56701bc958c59723014abe2e7860ca4eb15d493a511d86de4472956c0ef02651dee3da877aa5570fe421152a9857a0cca953c04307da0b7a952c51d234545ce0b982d522e54a8e0b982cb0b3a06f2934c17324d148d62cd9234a543204c3f9c8510fe50eae1c883aa835305b40d441c380ee05cc16a81c2800b05cc002524b82da492a94fc53f253b493c8c040058592001294dc07522d149a62ce92688e8b203c3a28082a53301ec8b252978e8a098c4078792a47b01e491e529587a6460a8d4c507235120a642588288e9f21243a7527b84021584204927aa5271dcc1315291807e0242935c159025d1eae42e87ab06291ca62c8926a8063039c0188728a4ab05b40e59254a51f196c35e528d8ad6173c32a8610a517154431c43cd873616441f483cca51305cc0025265868a085a91fd26524751ca62c5806702da0e4c0498229247e1cc439787290f6a203c42587d30ef21d441e181ab023a03221ddc39907754a1e2a08638a50b163c2e1528386520902900c5c30aba07cc31482468ee748043b952818ada171a93fc3ef24dd49d61cc804924e949f616682fca4f717342f5523d8b220e6c1f2923ca4f315342a78024a4ef0e6c2b5804907c249d620d83b8a4d715bc935465f8d3a1572169c65f06650b4616882d3066549ce32a92669043212c410853c838305cc0e052718b220f84937c56f0b8d495e2b79256a4db006c05c526b87c21702934c2cb0381499e2e78638a4cb058c17e52638caa163431c52618caa45e292bc39924ad497e32a8638a40707cc19947c7a4061f1a362c56d0d8949760b68589056206a292dc59107360f941e65257809a)) (q (ReplayFast.packedGroup 6 0x21dc012549387de523ea4781c7039a325aa47cd490396324aa45c31d065e0874a4584e7029213540a58cdf1af2524c01281710a8e356c0fe81c711f6523c6e6949508460ee2a4ac31d065e087427384d5292a108c49654958b7a24d42228df6a91f0c74197821d02e2356c66f81fd09ce13541d08425291e24b2a49c31d065e0874a458d7919be052c0a38399073637346f180350b16019ca4a8d5b03fa15a40e391e129261da2a4acd790736378c033858b0732373401a85450296051c0cc81c503ba32dc1eb80830e7e524e88692c72923069c9288d04a917139c0a484d5029605cc01283990a8a1094a458cdf2922356c0cc81cf1b5d52461cc8dcd03fa24bca47c4051bed523602d8082a91713542738399084a522c26a84e7073210940ff892f291a33542018cd8a91b0e64a46548b8a8a0e64a458201125e523620484071b85522e6658199039e3342a44c1ff1995521e08b8150a90b0a640cb54838bde17ec2ae548189e244ac37e547f86a60acc1c1947d8f4a1eeaa3dc6f30baa13a2a3cc17502e60902a3bc121024e0092a3ac4b9094551ce1cc839d083951c6277840ea8df17e42f6855ca8db19e4340855ca8d7141c9c191a70a51316e281850718b551a62a5853f0d11519e1f9859122d14e0e1af9382a8cb1d74296546389be1364250546182aa517e3ae8528a8bb0f541ed8e7aa8b706b412251fb89ea19cc37f91fb28b31164239415786ca055aa2bc37728ab1a94124c51d0e3d091612483230489203e2779167101d514e2ff841ca8a311643f7544f835a0b72a26c62f10a5512e0d69449a572090aa23c57103394ed6389938f276920be222882e90ab1464429c3770e411e6633683410bc21be442988550f321e04a0c544589f6455aa21c59d0379510627887c2a87f1184079543d868e455aa1dc4cf0941509e28a83650d32509a11ac1e5018e08d2a02d40510a550e630e943786ca145438a5407a80e1b42a1ac51d237150ce19e817b050d50c6063878b846a1e2c21e542f89ee1bf23d9c6eb0d2a09a43d98712a85b1984232542b83f20a02a14c6cb271e1c4aa13c11d284b1c5c0abd0ff02ad45f605d917ca8471eac3be82068f131e2411a542186060acaa0fc077037550762bb8196a8371a9c38f47a38e5a1e8c15947898eca1e22a0cc25b02f6081c1898282a82f18743885415835a090aa09c269050550462768524a81f065c2bd85770e154e0e2839382a81b17a427b86fea81713dc407440f87ea103aa04c67d0e0d20be1ac861b0a2220baa03c73b108d50163fa8472a80717f4a00c5f10ab94eee28693baa7ff0d6438953bd8a224ef29fec33f0ce61bea9fdc80109094fe63fb8844a79b0d349e653ed81624fb29fbc1eb06ee091a9fac51306ca4ef29f9c18305414fc62c985c0a7df187438a53ed815a00929f5c18303c14fa613582a4a7cf136421153e583d603629f1c57507751fb63f68856a25344a437d53e18a2a4e129bdc4f50d964dec37d53df8bbe4f761c093dba22e1bf29ecc4df08454f5e1a684fb0e0d4f563da840aa7a70fd420553d1833e0ad28a2c33f228a1bea9e7c7a50ec14f3627d93aea79716640de53c98c5e0ddc12193c780e6091a9e2c44521d94f0e87e8714a78306d40688240a77f1f0442353bd8c361c529ddc6930e254ee628980c702ad4ede0c182a2a76b19bc36553b387ea10f29d8c07300494dc62a19370a75f18048ab53ad8fee14929d5c603275302d410e516f80f245ba417c82f0e294e9e885843c9e03165478053a586c60d9456d53a386ca1c4c9d0d0ff02a91f8e3f18438a73f4754344539d8c4a1c52641c6950d32320a8a2d14505094e6e88387c2a7331c543f1843ca72f0c8c10c539589ea19ac37d53938bd22a8a9c8c6cb271f1cdc430538d8fea11ba9c5c369048d4e2634c8712a70f046415b538586be4e0e34a8712a703034c123537fa27a16342e2537d8b2606f23c5c78b0fc94dee39b88529003200443247b58f6a215a9bcc57b032d4dde42993758e6e1b429b9c3fd09d14dc62a8860ca6df043434782daa6db06b41204f918ae2065a729c0790795393e7c88e5300ce01947274e539f2239840318e529f23015c02c805b1f214dae2b4930ca6d315c49b3c04103314d961f4927aa21301c488453638b16069a9b0d20526194bae03992eaa4d701c4935535f823249629aec5190e3d4d6e03a92b0a6b310144f352c988da4b223a2c7450ef1212e039884aa517152c94553578ae247ca247c57d091d4d563bc83d30e894d4e3b5817ea66b012c99a52e7a5ce05fa9a8c04701c54d3e004819aa69b074c0cd4109808a04229a5c077059207029a4c04b0af60a7c0cd53478af20ef29a2c57d009e0ef29a1c489235b025c8d653418f22098a99fc5510a821a2299ec029267701540415339839e0012247c04f07751226247848909d14cde14b8100a5e7074c979524b8b0a492a99ac1db0ae24cce14b819aa66301e48c1532f87fe4cb62b483a8a3eb15a48fa532b87ee1762994c26b05b54c9e1d593258f9a1d1c041532380924c862b783baa63f01d48c1531d8b220f84920531b81064c6690581a6a62f1644371931587ca171a989c6e30b854c462cf81bea61f171c2c68656a61b00cc0fe91e0a6170fc402081dd05bd4c262bd819aa60f09ac1b782daa60b133425053038a7e) (q (ReplayFast.packedGroup 6 0xf646fb4d0d839a1d048c291e10abe139c26a8423076920961f58e068b9b024c0544001863a0cbc10e948b000220942e684e709aa34342118caf0402101c5004d0d8b9a139c26a8043084a010c6864ce7a93228022e6cc910086010401f94890b1a173466e83f12486077c66845cd998a332c66a831d0656339c15485cc9aff15b436e85c0904b20946754d5380b6052c0a380d9047e33345d5c1cb0b164c6a412c001291620940e68563261a1db43a68201004e2eac054800326c20f4c03f80e326b638041ec8dec9993377c1ec8df2975707342b18027080e52645d583d307c24d8402d8dd897570ffc8d0482584020c74197821d09ce052426a814b104a358c8c681db084a28042048da290574c941d44825904a358c100948b063a0cbc10e84e7029213540a5918d009615c4212882b290a2ec40e58d6f1a1e35fc204846d17552ec6a4c8b40905708046b58da3039652da412c82503a652f2412c001109605f603f80e2817b0cac271926917610006a45800f00220c74197821d09ce137419284d509c6209405e8243000207140be81cd10560cac2718ccb19a215c42c99269199120ae26a84e729160cbc19280bd048600040be81cd1056109418e821d1a1b5264a594cc98aba2ec6a4286649057013c415417d800207141978325017a090c12384d509ba139c27188252916003c008832b02fa2ec46648c9f0b2615bc934855d0cca4c74655842d195d33265d88c9104020c74197821d09ce135421294a519492ec61978325017a208e06f82468b9b11b413f8b9482fb037c65d4001865e02f4111948b063a087400080270b9a19140be8c910086010466a94891996158413191e1230a1e3a0bec6450402098c3c78829230a208c0be8bb1009e010c6494bb1994a01046a945cd89ce13546718cbb0402010c21294a91b9d00061978325017a090c111948b004e0004a448bb10ac647843b6879104c619143248dfa80030cbc19280bd0486091ca45831d043a139c0a484d502964634212804b029605248c68223004e051c00085cd0c8a3324686820104c61e3c41488231a3204dc69b8da3059248ea686ccd507ae52aa664c645029605248c680830e821d0c8aa879104c6080466a856129320ea22e6cce31b9e08042048b41039e36ca000c14b02924634686805700b6052c0a4918d028e528c000812d0b9a0b246d245cd80ae000499c94b4800319142e68cc9000234daa5ac6450b9a33446d180018402102400054a380ae016c6f38d41267236ca686c05b07a652aca518d0d1bcd52ae1e98d0d19ad528e322820104c61e3c41488231b7e34362cf82aa976352246658d5d0c8a098c3c788291046354c415c04d1a1a05240a381371aa234b4164812c817b522c18e832f043a528ca4480bd0c8a2ec44158c93294252d4a558d48a96b528c5d8882b29420c74197821d291602f4a4494b5297b07546a854bb8a125182a5ac14b028e2cfc11680d919dd20ae5d894a3105652860e294af291d20aea50831d065e0874a4594a3017a1734a4486450ac605f43b6882b0bd6101c3c894b90296051c06c8cfca9432ec418e832f043a522ca5180bd2912009c6658c910ac607348f08769221a5284a5a8ccd00b2492aa5ac1d519a152c666281371991528618e832f043a052c0a394a1167d2ec618e832f043a522ca5180bd29122ec466594b1038a071ca5a54b18ac6010c32285cd004e52ec8f04bb189aa139ca458043084a0c74197821d294602f432285cd29122ec4a58856302fa52ee3b6882b293217aaa5cc22d04c552c60218d53295310240448b409763010c0e294a91aa610245c4822b17623522a54c1c50086071c5008409296102f6a4484e709aa338c6ae80bd297232ec02184251b9e10245a081c7295152e605e81cd13b552de2048b40817b338c01384e709aa07140be876d0e9a108c6fd840709ce137426a84e30296051c5c48acb015202f4a53c0d91a0d528e18e832f043a139c0a484d50296463421294a31b9e529c67154b384022802a54d4af1af5528e26a84e7029605248c684252916010418e832f043a52a4a5994a2a96b52bc66654b38296051c10094b308122e245d880d929392ec65c484dd064a06fc2ce87230c4a2ec2a59c201194a52b4a58cd6f295f164c0df54ad8456072c59f54a98c8a01040a58149231a0714a518201294e3294a548d6f295708ac2c2805904c61dcc0d354a9829605248c681cf1b45529e10094a588122802a51c14b028e0364661843119b1528611680d919855226a4f948919bd527e0fe82011ab55276a4e822d045235eaa4ec4e709ba13542718cf10456341aa46c14b028e0362a45c31d065e087427384d52916365c667948d08463534101892d080e363aa46cccf1b2e0c74197821d09ce052426a814b02e24634a4b8025084a36240e2839b0812158401a8d8b293a26341d4808f0f9a326c3a3948ca93b0f5c0ee8c9aa92f05240a5949ca917522c18e832f043a139c0a484d50296525c0ff8201199605c48c68025084a33541cd854519ae0664a4c8cd90c920f544ce85bd13194c6e0a5814701b2088c98d549d833205c42a28024a92f0c74197821d2916525c26a84e7084a5264496549b86ae0e0a496c149029624b44978024a9335264203840319a9526666c84091b85525e18e832f043a05240a58399292b) (ReplayFast.packedGroup 6 0x13540a5918d083e17346528cb583b63692652c9e70396348c6b845cd903200a42e687d101571d2c05545cd89ce13540a58149231a107c40c8d9f000a00040148ca50b9a32d426e8325085a10bc68d85cf0b1a49fc36c871f0caa18d268dc4e7065e137419284d509c6052c0a38243294d32d60a58149231a15ac8ce842d0f921954a608cb48f93164c8cf85c30dc60fca2e6c02913ce072c6b58d1b0f921d342e64d1b829605248c68da3028e0ea429b8d931b1211e468a812f026e34ca2e6c5cd19ea212c2168db2994b016c0e281d303b635ac217858b263633d240cc0291b3e0004002856b09ce052426a814b03ee07f465287410e7e45548f28819231a107c9468d1b038a076c6d2805b2315346e0a58149231a525c0258d2d085a36946df8d1b290a4b246f54d2d9b9e32d46d992c9290a38a240cc4e709ba13542718d571aa2016c94a81d5233a49a469688191ac14a5602d948f1a9210bc2c5931b19dd48061cc858d02920c7426a814b02e6483401283b126d617028c5c42d22aa07dc01484e70292137426a84e30296463420f928d1b9e0ea429b842f1a0e4c6c6bd81d313cd32960028ca500b6016402b8d711a7246746d24ca59b3e07f401480050106072c6528d711aaa348e6d2919d266a337669c81371a3532966cf825b04b209340e581fd0292052c216842f194a46346a48d5d294208fc6774ca59b3e07f40fb800109ce135420f928d194a32d66ae8db3266a348a652c32f063a0c9409b8a1914aa29ec32a838f048646746a04c9787b652f490041cf82e607546974005800215ac0e784dd09c6462c64b81d5000a4c5c93484a128ce0f2a64fcdc907b637ca64bd18307ca324e18e8325071e135426e8c918a6a2f460a38168970f074c2e141cfa52a33742c8839b09ce052426a814b170e073c8c6841f296e0f9465a41cf80022e1c32a85cf0ad6139c197831d09aa085ca5981ce970f327c66e8c97195e32446cf832f02920c74192814b048632ec115864717a246341f08217192607f45c34bd1995e324427384d5083e32942028b4917a216f45ee4c9f99ba00042b581c5193e4c5c65a4d2f8ad60cac27185cf24fe157436f86d90cc93376000856b1b3e33740e281cb1ad64c5c6bb4cdd9b3e16441cd84e709aa34bc66680592962530c20f949101061cfc886924b19c652dc1f28cdca98752c46978ccd00b2367c0a4814b231a0f8469b930d19c6020c905924aa96334bc66c83db19aa337492b923d296134be94a8d2ea98304dc6a054bf9bf60f6c6e754b7800215ac1978149063a052c2e786550c22171410b818502e20092697cd9f0b2200042b5839b09ce0cbc0a4831d09aa052c8c5841f1a5e173c32a86110c1a085c0b880250aba061493f936b8cea1c1a697c0291a5e0164041873f221a492c92d8e0c9a5f4dac0a58149073605c4012804b1a1f343c09b8d2f247a35da9b5c029296e35d46b78d4926d652f68a791f4a96f00a402c80830e821cfc8c2910d249635749b58dcea96b35d46b78d49080a07f45d454b387c234daa55cd7b1ae252a621b8cf0a94b36941eb8da2a91b090ca4654a38ad60c7426a85c50b92152436e87070c195246014802f19a9522e36f81d50b8547668ec80a8a6730c74195859303a6170c7c89497038219f402582e705494c7636f8706996f0c7426a8cb6a61b00b40148ccaa4f3506c31a5201839a4daa710c69d0c6934de9ad80e29a6334c409b8d369b3b154430a4d9380b60f0a6c4c1491aff012c0814d3f8b9e4832698c149028e12540974d21831a085a688c46d115534360a48102996f35fc383483987de0eea412c149029649e240dc5490c29073e20f8610817b0fac37185c6809b164c2e34001800201346c48d9307d6139c26a8423234101360008ccf1b2e522c18e832f043a139c26a83a10ac2102421280bd040635346c9804b1a22010464d8027103601341d487c5221a073c0cb857b1b3a11b453a41cf809634440208c9b0292051c0e281371a62361491d812f039e0ab424a8d6724b2362a026c3d307ae013240dc0411936012c18e832b0312064c41283d71b16164498b881b05492096532804b1a22010464d8149028e04dc6988d85247604bc17184a902d1206e1e992431b2502f626a84e7074210940008ccf1b2e102418e832f043a2802026d1831b150006a45831d065e087427384d50002337c02684251b9a02f465b80412912206c0458de31bee10141ea8ba890370004a4580bd196e206c04592b090370004a4580bd196e01046ad804d1b9a337c40d80271049206e1978325038a071c6bc8593037e0fa441c8246817b000418e832f043a522c0268dcd19be009c00780111a1a356c0258dcd1a1a356c05e881b07a60f5c8c18de2817b15c4273832f064a07140e581971af236bc2c981bf017a07042ae82e70bb2212c900481b9b9a34346ad85711a424c343a0873f22aa44349648e211a7e4c746f1881b1af2074ca428dae9037052c0a3858b1036524298ec5710b22381c36e83e50b8e076c6d74d3f80b6016402b8de31af234fc2c881d3269636ba986c1370106381c69f805b247a378a686c1cd26d61dbc9228d0d1bc6016c1eb80829a1b0734412d36b0ede1f2c94a91f51bed0136013804f00860134a448d5b196e34840e688251a1a381c01381371a7e48f46f1805b0106)))) (q (q (ReplayFast.packedGroup 6 0x246238ab725f2527a55bcd9704062ada623c4e709aa108c65f800300122ab46cb8d67080e311c55bd2f91a9902ae3f38641065e0c7455b80ab043a0024034807525f232fc6668d431b2e35e46528e1c999b333c66681cb2912338a6a1cd432912080c6a64d43863a0cbc10e8aad1a863662652d49f0456329266ad2bf0751311e10181c916812ade0a5814700e603623f3ccd5000601a465f807100e601d4192832b0fce0f4c6238cc88fcf335432a800300e601d40348cbf00e202ec3208ab717a636242b585a30b721f9a68dcd8f1bf625369258d748fcf000c029800902920c7426e832509aa0cac0a3816905fa0bfc291853505c202f42548103251e5244154808325f21d0c0fb87e7129a363c6fd8cb71ae9253668d894d080a11526c4c4dd1ac30c943904d2d9a86072c6964d439b1e10b46c54bd39b3e072c6c04bb1823a350a55bc4dd065e0c94121832b09c6051c2b592c50e420b842538ab71762356c3128adb177a2f4c9618d438d32350a6adcd99039635ea55bcb47156e2dac5ac8b630c4a509a6a9d1050705354666f8d2f8862347e2178de699d71b8425b4ce780f64c4266fc4e709ba13542718cfd1a0e10b467c4cd58006335403680e299ab038c26e84d51922000c03583250656021c623c56b0dc64b1417082fc97632f5c62382531ace06846174ba98a2a4f8487f91c8955b000c0048aad19aa2d0e03980e2955b2ea43208cbf0006014c0048ce725f2038c986807500e62ab466f8d5b1af233ac6f1858d1bee381c64b92071b9a157c05e4aad828e339c55680e30006144c0688b3f00e601d405d8ba9197e139c26e84d51a3e18642c6842316822ec41fa91c70ade02f43b185350e722d0c221843c9a3f000c00492f91a3e52b4696cd71085a35d268fcd7b1aba379c2b192071bf533ae6bc8cb71c39339e65f8ba903b64c342d885bd0006002427384d508460ee46738cdf1ab637dc64b8dcc99cf16f400180090b62139c26a84230772339a5d4c0e3000601cc65f800919aa2ea2671c00300a6333465b8ce29753000c03a800909ce13542118daf19d62ea45a084071b512ea62de85b107725264a528ba899ab071497c948e9997005c00c858d1a5d32de11592932495329697c948f167d2eae2b585c496931a9424e4823829200ac98693371989000e00180ab03ae000405588230b3207042cc85cf09ba0c9432a927924fd1db69a0876c929b32946df4823800602ac197832503ae164c41181be925b03fc8fd40ab97560cbc6cf8001064a0904055949d104b173c93140ab864a0cbc120887f1c02367c192832f048224b468f800309ce052426a814b1692107c41280ab07a6009427384dd09aa138c4a69183196d2d260a4814b0732010c01248259c02367c4128325065e0904496831d1a3e085c00184e70292137426a84e30296107c05580251692332c1f48cb7996e35c2665c4e709ba13542719183296a32de0e38d569693022c0448b46904b0c941978241125a347c70080031b3e335c6668cc31996071c114839b0292052c4a68825004a460404788fc929b139c26a8043083e022c0448b4708822d22496ce01175632dc1978bab09ce253418e8d1f042e38040018d9f000213546968d51083e3354202892d1aa607f40458ba8925b35844964d51864a0cbc1208d2d0292052c0218825004a15546a8925f293935860fe8d53885e33ba6a8c949011e524c47e4d2d87aa335402183d327c5348e1978325291925365d5831d065e347c10b800109ce13541cc841f1c02367c1928241196e2534946949c9a3f38040018d9f0002139c1978149064a13540a58171231a010420f8825004a02ac5d58241196e2534939949c929b25342028cd5885e33da65bc42f19852eae06f800290330fc42e340ab8736000c6cf8cd71b7e101406f839b1ae20cbc192824119f208a44a6400380063802002cd1f026e34ea001ccbf196e02ac6cf8005000211040018793080a335c66a8d1a8f2736fc02d842d085e373c67b85cf0caa163431c823f175635ba001c0ab197e32dc22284411b3e0ffc002800109ce0cbc0a4831d09ba1354271814b231a085c9468d1b1a46355c6f381cd03fa20643c787930e96491404180030149348e27384dd09aa138c0a5814700b610b42178d5d1a0e07340fe80d90106088c94b4d1b9a36335a65bc14902964c348c69490815702ac65f45cd8ad632da055c0011b3e00142b584e7065e052418e84dd09aa138c0a585cd07a60f641ed8cc919ae36fc8c682171aae07340fe80ab1032379c65bc5cf0caa163465b860e9033052c0a386472972098c9288cf8815700a4055878e8b9b367c00080050ad605240a585cd19ae20640e281cb039a33346658cd1231a1f2432a8d1b885a338a40ccd9f0292052c40c8ccb231a52442168ce319ab10bc6a98cc29033016c000856b065e0c740bc802d042e020c3a09155265a33542168ce30b9e1954946860f24023334217858b2636330a2e6cd9f000a0004273832f063a135401485cd02f2325c10b8819083e36fc9468ca5885a373a40cc8190b9a0c741978179042e28041cc831d065e05e410b81490296525418e832f02f2085c1d889fe8b9b367c002800109ce0cbc18e84dd09aa138c2e682171aae00a42b5842d1aba173c32a928d0c1e478c90092948b9b367c00284e70292) (q (ReplayFast.packedGroup 6 0x1e4c0298017003238942b5807f19ae00a4041873f221a038c0398d712496379c2e786550b1a253208dc05300323764556807900ea046c6d44793800601fc66288230006014c2738d9f0fce389466b8d0f0052020c39f910d0f2533168f184e707c237b23c9c0531bce492c6b880731aa1139e273802900561e4c9868cc5266a33423c9ce25039e139c016802f0f263fdc06e842f19b1253631a894d0c191e4e71281cf09ce00bc0a582150172106c68a842f01ba33da273c79309ce0efc06e8cdf1aa210dc6fd4bd383a600c23c9c4e71c4a15ac2e786550f26183405a860e8f27163471286550b9e139c02d81cf0ad61f9c197832502962f4c66580830e82455431c80dd048248343c980b926720ffc67e932d25aa33ba67ec3991ba51e4e71284e703ee08541cc8d9f1ac6016c3f383bf1c4a14ec3c98dc29997006490a4bd38b1a19542e785570ab2347a4a6c5cf063a135466544e7800638940e784e7129a01cc2c685cf0caa016c3f380830e7e443431c822326c636024a6c58d0b9e1954197832523be000c00b856b0b1a00642e7855d0caa0cac271894d24fe2f4c33286770cea4d34907860e97a7005c2b5858d0032173c2ae86551c4125362c686550b9e2f4c00144e78fce367c4a684e709ba13542718cfd1a0e10bc6fd4cfd885a10dc67e494d80b6020c39f910d000601cc696842d129934b602d80830e7e479400180731a5a0f0c038910d1af64d7c6a04d2d8b06162c6bd4d0f802e00642b585cf0caa16342ae85c10c6a1374192869d0e3d34361d4914f23c133d61ff8d2c839f367c004832f064a073c68685931a1e34c412381bf03aa36946d9843719e934c60048d1981ba000a687cd0d0b2600240018e250ad6173c32a8d0e9a1b34340e78009000638942b58d31001235c46bd8d23295134360e78009000638942b587e71a1a3464698c5cf0caa1634687cd0f0b9e003c0088d1f863a135466586349a33067c01380091a46337c02c819f01061cfc886924b1a3e346a686c0090006012464fcc9f07ae0f6c6ec4c9f9b7e0f646e141cf8012000c0e7925b0b22011402480091a1a012464f8059008e009c3f38e2501061d0439f9155221a492c68c83a91ab238341ff853b03ee4a3268cc0470fce389429b8569034e3574111800f002215ac18e84d50b9e195431b8ccb1a1f183405b860e9a1b34c468c41cf9a1e350c6d684e3001216440088e2509ba07548ce81cf1a1a12848b24d438012496a687c009000601146874d3b83aa4c5a698cd311b9134e60b88047004934be2ba80491a5d34ce02a80dd19f134be20d83bc9a5b07dc05c4d158836370a66cc14b19ee33bc20d82150171332e08584dd064a1c7a5e9c1af0c71208e03a80e2823733f469d8cd91aea208c01480930452046a411c083267a208a5a1d1670df91f9e7128001838a34540188003000232fc3f38b431a651f9e5e981c50ad6345401880030012066c0008cbf09ba0c946658ce30db24b146868d5b0fce1c8417186c1078e34b25e9cbd30002071468a8031197e000c03b807900e234cc6658d5b2956072c67984371b15324e173813097a7000465f8c930b262f4a649cd15038a00c4001800925f215ac0cd8019000232fc0b8832b09c634bc6498ccb053219942ae85f10b860b9c5e9832f064a01cc12381bc9a6735ac0e58d849a5f34540e280310006002497c856b033600640008cbf064a0cac69782db17a600642b5832f064a0cac2718073037a091c2e7927f241a1b743324d2f82e215ac19584e305321b8c33294010b8500c602380309a2b000465f8d63039a367a686c32f064a4a8c9e392689a0b523c6b38d4d0392326a667c6b905c100c62bb821503310006000806b156d0006000803f1a1900062b58001038a333c68283f1012201a4036806f01c247e41328d151b5233d46b58da519a2368c1ea80311a6534160008dac99db036c0014001838a000455b806900de01ac6768d39199610dc6a04ce38db24a12000c001199f002401e8002999b05240a585530aaa0092000c001021a071426e83250656138c55b806900da01bc2b58ccd199e0fc437192c505c2129c8dd82fc999f043426e84e3093e35dc0e38850999b332c6664c9180d2330a55bc0e1000500060e285770336066410a80010006021c9f141d98b2a18e2000c215000607642bb8171038a021c0004265800601a40378ab68003139c26a841f09c6000c037806d00d2014c00c81f7021a13741958ccb258a129c3328c910c8200042f8837d02ce1574258857f1aee333ca4e82650f1a44340d582b11c25333e0018ccd80d201bc661cd8f1a5e33ca648c4dd09aa528c2e482f11921329601f8102988f1d048c292e68237046c39f4b41a416069259fd10f23c12ab60a4814b02e601ec012453b8ad200ec90291e0823705b43a7910d034e0694064853b02361c92000c0010fce0cbc18e83250006087400480e300da01bc1208aad156f33cc6c7842f1b152ab627384d508462ab46fb8cd919fa35d41008229167e2e240e3949925da3fda556caad198610bc66b4aad955a34142178de2955b101c1008b411746094c5c440018002034400140ab8a2a0552000c7e7065e0c74000821d01550006034800081571f9c0558df719b2363c1008aac815702ac42587e70006002455b8ccf155a4be4a444ab78006) (ReplayFast.packedGroup 6 0x79410340d7829209b488c40d581ae035290ac66b26f5483e50f81a113d9482e03b81bea40f1a0c15252058a264722900c6670d9547ee1ab8d53196947e62e78218904f070c4138073129947d62df92f8a3c714fc94351dfa5d6209c03b8160a37704647d851b786520c6c1978e1ca3530ca418d82a281ab03540124b019872045c580519f84de19928c6c2a3054a012c0cc518b8eb21efa8b2c4f714f1453e35292a4a24309b401250ef86924464899826f0ab91e268e383610f11369635b8da49c53090c70382469c430fdc1fc81f49c3b44cc96c83329c27011c97c4bc586aa2f12706c10d033e0ae2703c07303811d6e3ad8846978b0d4c5e24df784de0cca6f9c5430a7e1b0a6f5c333226607bc2ae4dbf869236fa6f3c18f0435378e6a991c89bbf44141bf4dd9803604ca330c6610ab9373e0d0900a9b9b01b40dd4dc983d60d240299121042d026604c81f49b87063410d4dbf843236ce14483329b5f14841bc87229b5b18cc2ae4da58d6215726d1c7c1070536661ab81549b2f18c49954d8f86e20cca6c5c18317560a826c2c7671921360608e850f02a535ee26f841c9af3177ca174d778aba1aac0db82d89aeb09ac69846ab8d421aac2ae4d7184d64ba26b7c349031e35ae0f582189acf18a4316855c9abb07349b04d5b8dd646a26acc33b2901355627684729a9b0d8c9f74d498a06448a64bc02d192d350e2c9948a925b0cfc4964d41888651c269cc50f290d02f62b780bc9a6714549d14d3186924eda696c03323e9348e02f92c68f630e5c3d847af872e1eba22ec39708b91c4e28a871299af0d7c66b4bb186962ec268fc03b2659346e03393629a2b13d49fe4d0f80724b22686c3412819341e2b8934c9a030e6c91a4cfd809e4bb267cc347288933de0ee936899eb0fbc9654cf3809e48b2677c365220643f46774cf1a7ea469c8784cef8a2a1c4c0a9868f021a1282676c4ef08a214aa66ec515109a216488190fd0f820554a1b822d23251c4e1b2871299b306b49144cd78a1a4e22668c51906e61c7a666c4f90a69332e2838528999306c43169140998b04548774cc38c5e473a388d1b702a5132687e87150e22132415787aa99770c8c18b8218996b143c08b8152995f1424375852b2352204430c9103244602ec0aa4cab8a52469c3894c9f86de4db264dc52106f21c7a648c3f509e6132a5e8d1bf0a552ec633e870497570ca418c8183043102561218247012a4ec25a7c33b27292d2e19183170c0608725a2c60b23652ade1bb862f0e392abe23d87ea8cbf1a8c32f4aad86f214848e7871f0c56197a4a6c37924a9208e1a9837e882f104420b84e8857715cc69f42b985760c2c15c4109808a49b408447938b1e1b5c2e34745822e046458247438292052c69c45cd8b9e165c31a453788da09fc5a8411b80e20362029c053197e046c0348cec8237046c55b806f1bbe34042178df289c715a4271411b8e86046c0378ab689c700ec686411b89c6046a0d3c58b00ce443490b81a689c7014c1f88cbe84cb164c0ea9312823738942b58053023609942c985c503ae32fa132c11b1c4a15ac132858d1a1e17342e285c100060854371841b81c20782132c11b1c4a014c3f3832f09ba0c9419584e30486099420d874300d201aca4e8085175617242c786e30e460b6425385368e87014c65f44e7807615a48f0441b80a6106a132cc9b1b1636646488d2309cd046e02987e71c4a0cbc26e83250656138c32a87210236164c2c785a5048609940018cbf00d201ac25382e10a6e52746614537828e2abc5a78b4b17622d12132ce250caa014c132411b9c4a1954029811b0835139e21b8cf288370994001411b9c4a1954029811b04cb03846558caf085a32ea08dce250caa0c9426e87210ad6014c3f38cbf00d201b4132949d064a01b41978069048201ac04285c7169e1b5c3718147064a0cbc1208aaf063a0cac16b838f17a22d142558bb11695014e029811b19923894029811b07a601fc64f927524ae000c0718071000a0f6466e41cf886e376208dc07f0236208c001411b81ba38941cd81cf155a0cbc19282410f26014c1e98e2524ea52fc70083db086233da029c4e71b3e073c3f38e25023614dc6ec8cb517a63554016894d1bce191c02987451b7d014e0b987e71c4a05240a583990836009405c805300e607dc0418cf90e8608b49a0494d8a6e139c712811b196a2f4c6aa859302e6073c2b587e70b9e19543a28dbf0732106c4a647459a661d1265ac4e70a6e046c7128cc5196a00c2662c53709ce35c402c8d9f023638943f38d55005a020c39f910d2496379c2e786550b1a0374197832523bd1d1601680830e8245540a5853b19ea4cb229bc11b01ba0e6c0e78aad0a6e016402a8cf08a6f0c941cd81cf155a0cbc1208d9f0296052429b802502e2333408d8e2524ee16443f3925f0e8914de08d8e2524ee0e6c0e78aad1b3e1f9c19783250296014c03a82410f2652743a28031042a076c05c83ff1b4600bc04187410e7e455488683a90a6e069c6c047938b2249ca3a2ccc50f26370c68d802f0e8933160a58d5d1b9e00b429d808303ee1d0405c9155265d1e4e0a586470f2607dc05c83ff198a492c3bc9245010610c40178cf6998b35246b7802d264a4cb23c9ccb71a9214ec6b7411b80fe000c41187e7039e367c27380030236))) (q (ReplayFast.packedGroup 6 0x5636989947d05710ad61348353262651f415a536b869a4daaac5c34d0665562617682d8ab0f061c10d54018b625002ac2c2170b9e15dc306558381360ff2639c66f18e556061b69558aaff545c38254fd86ca53f2abec27305b155ee0d6836f26c155e60d6836f228153a61ac94e8a8ff09a4a3f557788c603caabac3750a9e155431a94e6aae73a847bd81371f8509d63788275066555c688190fd22f9451633984f501fe4512ab7c3372ac51c5e2868716aadb03fc542556b867e35e2ab4c2eb071d550618982672a81559e0c280b7043555968868d1aaac70d641c155618bfe1c0aaafc7b721fa4eea3d9c6950f6547de1c991f6aaaf0d4c1ac8c40a7a3045c09e513589fa555a699c10d0d1e186489a47b386be09a40a285150e2634cc3d988610176078c3d293d1048155762ed943caab70da4aacc2f5071d555e30295558cf61c0a976c37325d94b9627e91b30e0e17cc30292e4aaa70d9c174838eaaa319bc142554f8b221572141c6670505553618c82daa9570dc4a55554b835a44d28fbc06723ee346aaa4c36f035a0ba4aa4876510ca1c4ca1b868f0c325122aa4c2e906ca1454055815301760434aa1d543193d43ee1b386a721f5551e1ae95458f42440c159814f033e02ec120554386523362aa0c2d9033e08ca3acc7590f3954fe1ab837eaa7b085ca98c5772a6154ee0da8240859f0b3c120553984e20ccaa9bc1eb22620864a9ac0472a6715c40cd55318082066aa97d10321fa498c194917c850705e4141552d8ae2086aa95c6670dc954a6896947d06fd45f61b2917c9b030d746c05527909a1f0aa92d44327961c8a84ec66d2139548e35185c4aa430d7c9de551f809e4bc2a8ec11d0a1e0adc9e78152aa3705ec7f6551986d20e3aa8bc21d0432011c9845515808e0114150548598fe52146204c7f98fe322c34b8c8098ff1a5434c8c7eaa270d649de4dad8c6236b2a88d1d329bd543e1a5801128da5436152804b0545542e01f81e0aa131b0484f55078a2a0d940a940ab86ca02aaa82c0430841540ea6f8041054154061e98d1ea317462c0a054fba9f64e52a7fc54b0b8553f61c19105263553ee3359376a9f320cc3b154f78ae215b415354f583c6092aa79c42f20ad4e161ac8511070643cc9c24b278232045459354f18c3202ec12254ef8aa2152436154ed8ae6183aa75c59d0d8553a693b8714a9cf05d40b98242a9cb147439154e3a0763f5c1018ec2a9c34f3c15953a1a86e0d9428a93a0a9bf0a84a628198836306c412254dd8c321c3a38bc6990e2d480e3799202a9b715ac2e185490c1d5366092811f0049535ea6894d580ee09026fbc6f11bed534e0228047054d534612382410b320702a67c34b28114a5627e91b30be64a529c3c697270d533623084e8870b0ce41c254cb8ec21d5c09e54c98cce03d4a2c533786e24cda949c6672525531e42686fca4c714541b2910321fa498aa0dc37328355316150857b0549363e1358d8ea9870794a5454c1854615dc8c654bf86824e5209cc7610eae04e2a5ec8650e2d52e627e85ff0e1552de4328765196913261b18783099152d60949480a9670d641c254b180e204b2942c363250952b628f8160a65f09ac997413b80fe04eaa55c51f02520582a54c61f0f11529e1b6838ea94b18ac38e52c98c4e4b22a51c5212249528634b949f88b21c462878710a73314449cc549d80d201b4120549986520a3c10c52958dda326c8e785210b2a4a529cbd397071d36fe37683491b7e086426a82990e154b561ad92d4a92f39dc80581c91fbd505e1a48289282d52561de93450092085aa49c54d0aa618d29c4c349031a4e22a48c0110046040aa47c5990c6d52361a486810c0e1c12a45c5930b8549ce347810d24e5522627a86f6a90f117c34f8677233d49a61b2851524d250daa42cc3f0d2630e29b0c36526c1520613582d6a8e31a3c12454459cee50be7aa81371f41505e1068332a81b1a0c15154018b4a15729fec329042d4fbe0d0901aa7cf170c8f9858f0e394f862c786bea52f186494b53c788ca13a29dbc50f06ca335c08e9268a7630d8c9dd428d851a0cca9d1c26b0d4e0b62074c0e9273b01ac0995389807a085a9b0c1eb0482450405d861926c202aa9bdd3cb28861c729b6c1b704854da612382410b324d8e03681c0a6c343fca1b535f8f421d52877c37721dd4d363538c9aa68339dc6e6900aa67b14346a6533986ea44626b7c5fd1add4cde356932f82520b6a996c115056d4c6e28a91c8a59709ac916911d0de24b2a989c35307054c4608c86990571209e2908379104d03a613680e905414c3619d86faa5db1ae439152eb833e0912974c1eb06961804385829904314b9e19c8a06a5b318045d852d58d2a505a5d5c60117554b2e135911d06de1bcc6bb52c98bde4caa963c68f0c321c5a961c183043543be319863121dd4a9635381350e0d4a8e301821a955b473c3138aaca52f1a3c3915295a24a042a949c1790545477e1bb8633048616746d74827904e477c6d752878bfe46ca942c511273949e60d682d8a4ef368c4335275a2ea128a939c71324d343fc0a952638e264dbc0a9525f82ee448292dc1eb06ee18bc55b8e290b3a45028bed43722fa02aa92ac40920e9494626693e6a48b0c8415052358de607bc199522d8692063c33f82a28993132411952178bc2) (q (ReplayFast.packedGroup 6 0x553e37986f102e20e6c2b8954ead5b125472956ab8cce176c37b56a98de61bc40b883990afa1572b53c2230c7d3356201856119aa1152887c58b038e348c88784e6ad4b0d1c38356a383fe4782b50c2f12a315a7e228969d8bbe2d0a915c6d324555a6e1ab833704d20dfcae287b6a97b14541b191c70c4a1d94a5e42cf86520b3ab4ccccb2d2f46fc989569586b213c4b3156938c3a356ab48c6030cad530e06394c2ad1f0d042f08b42a1df1bbc877568d8a1213c4a62568b8a122d0aafac36f2be950261a584fb28115a2608a94cb239147b62b491ecad0f0d2488c92350c715a1603592908ee71dcc86356839d46431c1ec90d0ad035a0486347739d460f5c85b426180ce08ac925877304c15a0685b83d521a159fe1fb84229073010c41c567d80b2072c04152138b16484a846cff7211a09fc7ad41818076060293bd27727fd59ee28393ad27fd469e284852b234e1c4ab3cc4d70a6940567408fe503924052b3bce81207607347f2567581c210828f6d1ed07594e5e1a29396ace702d410d56718dae1b6484a566f868658ac1c7566d89f2493429a566b868e1c12b34c11506ba57dab33c25d070959961ac8da30a55598e19d8ccb1b47368c40e5411907e4c32200c66b09ee1ba422c85032822204440987f3220e11bc37d86f7060e10043f753db867609742f093db07095986327965f9066205ab2ec25d07015776aee8382acb70d1c94355ddabba1efab2cc3770e39595e2c883c8acab46fcab15653a34e14b2995c5f3265559461b293baac9f0cdc1c1564d818e4e9ab25c5030a5152a606394a8a80b34543399404ac9301cca57534f86c632aa0dec1bd037614fc9a74197832a065c004853f03814e8e17393a28cf70d3433d4d9783e6365a8b2c4f122c9350e2b68d42865f0cbc02985db063a0872b23c02d1fed32be1b28cae8f9307543e44095a9ce0252a0cc33d283145262d491488f9f019c3e74b4389e22d0a9dac359276909d60a48274ac8713b49e14cdd86aa33729e1c507278614a2b19c4952c655796b2180b8a0570d641aa83531791401681595e5200959161a086faac87006c0815641867249dab1fd40b13f9004e0098009017158f673781c9200558ee45588cb0cd62312b1cd00d039639e2b1bc5070a12140c597563586ae32d2b19c079079d1d763ae852aac6314fc1e7562f86961c2a9d6d3ad10c958b62838ccb06b24f0e9e18810ac570c8418b82a2ac5314b48df838681db03b40815627838e0734731562182e25882b12c3591ab5588e04081409b1f051c6c7562182ea0862b0fc4ef09da2f624d6c4f109da26b2a59c33b296558762478420ac37176c029524986ca52ea770c1ff03fa3b822b9c57324921852b0cc56d0ae20a8a62bc4f109da315ab0bc7df0f7d585627784ed14e9584e34a8a46a9330d24a4c499b89de13b44cd53c7869651b43854cab8a0e32aa7e8c4fd083939961368e649b3b150c6ce4e65865a09bc9e34e5b9fa239940e38e5a9fa307340e58fd0ac0b05c4b0256118a121cf40a8560f81660092b06c4f113e54d9e2bb9366903714fc40d545f8a12517c0a8560b86520c6ca815609854e0a941a481989bd70d246f5560789e213b45455255a4aa4222b02c17303c1580e2ba83b4ac030c8418b82a8abff00fc15455fd86e61ac4abe55fb86760e0aafcc339067628323aec75d02a557de284945f02a557d66d287229b670a4c6d94f038dde09ac78155f38af21a0aaf8c32906360aa2af7c3cf0a9611928f3c66b23cd57b62b892c4a90301c40399480abd713c42778c4eabd3440c8e45121a266448419955e7a22e0e1a815c22d045240aaaf2c23120c5578e2a5853f0d0550360b88177281944a619d9128a81b15642a3940ca2572d3c19d912aabc3441ca0555df8a120d5ca62c52b0eba0552634c4f109de13b463454618a120d5ca305207854a196ca6292069ce33e7473881371ea157763fb852cabb7093c81c55d98a0612026ecc0131bb1575e2ab854d0d8545f687e910303d60dbc8be55c586c20514ae255d586b243d49dd55d38aae1514344529586f24a52ae8cd81183108ce1268232ab9f15cc308423383ca08caae6c17b04b63d02ae5ccfd283a1a1c210555d89aa55743f355c982f6096c7ef55c7822e532c65a55c5a2061e843d5814f045e0acaad7d13b0df956761349596857b0ccc15e824096032c9c580514786ba5672639c56b228d307ead78c73183d56be33695aeab870bb40d692b9193d57061bc934d28aa04caadfc2cd05f154a61a99528ab7b066c00a854304ed56ee2b893e6ab7314743904661a24a1984274467b8c0e19ec38255b7a6f250743815295828e1bbc8999294aa3b0d74a8e55b5828a2742ad9d117109d4cf699e8693271f4e3c3675547822a551aad8c2ff20811c5e1af8716aa5f0dbca9755af8cd6303aad6d379283a1c1209cc13902a556ae356812eab530d1cab4c3672ad1564e2f09592ab4f08c48054285866e0a12ad2c33b0df9568e11282b2ab4303fca2c559fa6361a54acec7610f4a4cb2acdd5970ebd56661ae83651881565e0f2833d0e59565627b87c2ab2719b437c532d84d24cb2248c54b092156461768cd8a96f0d94a5b93baab1f441c6bc4d33817634ca939c36f035a0d9428a8cd924e60b6213dd1070df2081e3bf872d04f6081a5a2c34d1689) (ReplayFast.packedGroup 6 0x1f348f2873302fe07149098d830b3a4d2c25349a393521bbc4d7854d0aae268c35e89949c470e6c6f883991c23375c1ea8e049c1700a418f832d1bda257c37182a29bdb00a46b28023002209e413f81071a5532f622588be96930dcc9d149bb997a204209cc13902ce226209ccde9027226ec4bc85b9169126ee4dd88d09693155c2a286832c7643824ddc359027214444dd88670f820e0c19d833911964f3443d49bb827237a42dc88c506b20e6c1cf93ff27761a3c4ce88b09367455c381834b0d1123d61ce839928a5146e0ee819a827333ec00c839d07320e7c47a86ed09f6146c4d9940913762dbc27485010a2e227ca33807f11a221b445883651156222c08b80ff027126ee26e8534936715342a2839b073237b228dc4fb0dda0e741cf851a9313262421b842d1e112626813842f1e1525e627d891d8a3214d247accfb113e05940b389bb0a3214d427c88bf0a9a15141cd802307320fcc04785c328362d249ce8e0b133e262447a891d12f226cc222825f023a3e6a705c5530a8a183445f88a50bbe11148664ded8b822dd62e1808f07e526ee67d889f117e37b41cd839907e6154c2a6863516ea267c4dd8445235d2dd60b385530a8a18342a6863516ea16fc46888a5113221cc30d85df04be41a25bac5450a9a2dd26f6cd090a8a154c307839909f20e7405a841e9bd333ec44f499d8a2e127228dc1470a3524de6f4899d0bd224da6f4c5df0bc224ba6e5d0531fb2080c7624dc186d247fa6dac5632d4536c627d8dab8a2e14d26d3c1ff09cd366e0ff910e8a37146c2744d87822a04644774d7d8686529a6b9c03b23d92d2628e8b489adb0d9c1c795a90686232c68a888a9a4714241ae875c9a3b15f443d4d0ba34a04f2684c4f928e533a6674839b073a0e7c67d8cb90a6214cc1ea8ded1be213a267dc39b07325a02674c39b07325a041cc85310a66375c6e9912499cb09ac1a493f299c30d14ac04cd386865a82663c257232532f623487ee997314c42998e011c0a44925a4c39b073e2d22656c2550ca13286282852896eb023c2e14b738886112c4ce4b718a662dbe377851922492d96b1c903296c31b7c342491981c23b7c7fb81fd20b1243e16192a89217173c2e982468bd714fc2a486108a73348c29c85ea921303fc4f445dd80da4a422cfd16d06de52ba2bec3410bc213c437e44e5a2ae13ec0b4406980760eaa014ce05005213941f78918805313942be96b10052167c6fa89092a9e1394b54857f00d234742c68593005636346f485dd1ae52426014954f1959167e650802909ca5aa4484859f1b4d2426014890f2d6236c40188da709ca5aa42bf80690b2e242c6c38db50bba35b2014c4e52d52164c01484e51b42191c4848e1107d6123a484c4e50b1a5aa2014c4e52d5200a42c687cf885a366a014c4e52d522d842c68029085a35f2014c90f09ca5aa42be96b119fa01a437986f102e2072c2168e1f0062163c6728e2b00521f3c48491870c062d925b0c58d085a32f2485c4e50afa5ac4014890b198d2d7e2178d089233123c272490f89ca176cb588cfd06620c7c10e96b109ca33f405a93448bbb08ac2ee44e589ca553c6f845dd8396016498c967c89cb38142ee84e52d621bcc3788171121e15c42c6855d00224be448a8331063e08742178d0b1096370406d8cc0922b1bcc37686550c19243e2168e2c921737d466945dd8bba375a484c727122a33ec5c047278b72168c48c855c8bbb13941c980692d621bcc37886ed0dde05c46d58039121e15842b88e0508062d7c5b9890b12122dd41d4855d0f8a15fc2d3858d0b1e168c5b88b6f0c86177471586910e4d243e70284e500d25ac40b88cb9121e15ec6e586f30de21bb4705860d0b4216e4483855c921f36ac65c84e5077e01a4b588e2319c211b45b0890f07e647749804cb99b56139403496b119d2388c670856508da2d8448791dd260232e28eec6f30de21bb40b885770aba168c3064e23ad624d62674c6f10dda15ec36e868299c35ac4711803119d132e603496b119c200c465c805b005e4c9a6d5d1dd1a564cd46d551dd9a5647dc8ee53018ae201a4b5886f30de205c4980855d0b1a10b470f5301920e0fc47054ce18ae21bcc3768ce10c1a1954672c42d19c947de2028403266a334cb5880311b61477627296b113cd372e2bd8dca8b3b1bc4377859d05961afa6fac04b2665372e37886ed0d0537066c181cb1b41319630f862518c92d1e1158b4699f7169c2ae406987a601a467d91871b82329e65383d907ae3712653ccb107aa329a6e0c06907a633ec8c3954f195a37041ed8dda99f70f4c24784e5ad621394269841f00621072034cdf500d2553c00c86f30de205c46e58ddb19f615c42ae858d2601372e6fa954f2d7a372c035806d00d200641e996b10de61bc426d84e102e215c42ae91f70a7e1e4c2d091dcad7b37d4aa783d32d6233f48c38327066201a40368241063e1bbc9d5863b23ee5aee6ed8cfb260310c46f451f7864e0cc412086ef0c7647dc67f8d09885a34228fbc6ef0c7610dc2178dfc9beb0f4c9804de182da47da6e5cdcb1bc20f546fa5301ad624c02b5cd17505c15ade37886ef0b3a1af2b5ac6f10dde1b6c2cd84930d795ace3e987472cf95ac60ed8dbaad5f191465b49958d2638ca0abc51502ad25be4ca869512dd331e014802b198d))))) (q (q (q (ReplayFast.packedGroup 6 0x7fc271464b884a0e741cc88f50c96107497e887b09d621ca49ec0bb274121ce212819b11a2141c4658619088e227c2de8873127a22649e1899f86ca34a249ec35904b21c5487994b28d0756bca1b464b8caa109632588b9197a1092325c4252926192c45f84451149192e27c8d092c362dba233d2370e3d1096341864b29262dd4008839d0732007c233893d084a3aac05c493d89f6595418e915688cf26ec34184670c96186445c887b0a5a20743e08813220e347449e839d073222647e8899e927b226445f886d127a34961ab96669377119c32594930c32059445c852d1026441c4dd8d2509fa232c68ecd1d117d349644c887b133f22fc4cf89b584ba563a341c64b0aa6151430785db29261a0c45c80532ca91a0ea49864b132226ec9688467a9261bbc5ba81671172222c23386830bb612cc28e805322491a0e23381670c9622e4a398d2488cf524c0b388b911162dd42a28557099a26d43418466936b524c0b388b91116192c4c8836d099a1c7c34792a92cd6199c2828527102a1cdc36588c49323154c2a289910c21267e45f85e31149109637785190a66154c2a2860f073a0e6489284251c4a24de49b89b5127a178c4cf4da782ce22e2692c5530a8a1844a1e8d24834f069c3b48da68c97524c5ba85530a9a58e445c888b0c960de431c81eb01a609044a695d71935192eb1c81692cc20d140f5949306ee58e445c888b117e2dd430c85530a9a15142e1864b016a0374120826503a6557c3068d6a8c970d1410e85db0a5a597c32556618aa6153431c55d7892e0b54aeb446788ce435ab2ac4fb16dd58e665c8b74ab1f59842964de98052086247cc5070a1223e25bac139117215342a2839b0732524c4458b751bd1557e1a3838e932313f430748e9827222e467d8999132223a44c6836508a2356a445c88b0336154c2a6955f0c72473aaafc88b00460064069954fab822532aa6c33b1af1528e19d91c09b0f0cdc989497589e259a2470cd8712ea045c470488ba5a20db49d7888aa9235a3c465488b86da008c00c9455025e4ccc282886d1126222c98088aaa8a70db49d7c34325c14e8eac787b8a73b471c44152a989da22aa8d2c6d71935066e0cd92a903364694291939b8b7212c29acc37d02d14aa667d85b9113d1cf639e9634a3ff045cafb51dd8a5244a619d8da29f8f0ddc8944e0386ae368a6ffc4430a5526ee0a391fe8337066c1be86ef0a4605a40a391ff09d647742de89bb0a0a232c439833b0a52204c40e8fc70f824c4c1c3889304b2094c135887b2672220a4ddc19b06fa148c0b4814723fe524447a84eb07322294455850507ea110c2948f7b1c0637fc4dd90b0a3bb227c29191dc9f8f441c44588c50f86232a72dd1dd113d241e1bc9454833722649ac8fc727360bac17882f50dc600442a2819b0a9a00640e08cfb255202444838e5b20b14e6e44c836d26b251547e385230b7212c484353599132148c00c801f02c621b49cd84b30a3a51349ac539b9f8e43429acc0d91f8e220c0638f2ca6974e6c409532786da46e438e851d2bad4c0607f96889f8f4c0413c92450a46151401180190aae23d499388992576058c09793330d0a257c259963b1f8d4cce1b982eb0d4e5534ab45327a48a4c0447a8447113e16f42dc88cb04f215142ab88c50d0a0bec84e5301a602224c44c8d7d11154c0692288f51132232c0b184f12cd221b2970c2f1071d491622188a49afb0b8c6be4fc5888626027dcd245071d3bd67e28fb9086e3bd2954c5bd0b720bea8ffc6ef294547de1a686010e0947b61a693ae91eb13f447a41438102050a8eec4b919f54696a2a8379234946be0a187570f760e0a8d2c39b004600641cf92bb0a3a1a9409684a6a31f58d408b94ca8f1307940638788a30f1a3c994440f888a103a8a6c601287944a63178246a1c318046b55069a22e526a6c2c513028a11646c296349fbb4efc3684fd9866e47ea711c3591c453f4e1bb91409e170b8c9704eeb867647ea762c199054d3ace33e8e5d86960a92715c66b2251388e19b955f2ac5382e13486972a3937b67ee8fd3039639726eac39d0732182c05a914c9ba342c42048ee49a53058c4364d25914a232c2a9854500220e6400f80b90c2a21eca0585e910ae42e477587f7080a14b24d7c33b262522c61b382d68e03110c407456585e6060c15344678aca22c427e84fb0046004408184eb073222ac45c88a50e021c14233846d088642c2233c8a5073234a46928f6f08ce26bc6e88eb3080a14b440885050fdd3746008801f017218045b98f7a935f0fd4452470189fa1514008801f231e0d34380834b10f602e444580ff1e863e041018eb29347595466548b18aca0e644d188cb115658ec4588673113e222c4d782f320fd26be00c80110732024443980811d1d22c61cc85331ba2008c00881031ede375427588ab2c7622e423584ad1162140c2948811135e1fba688c0bb02a126be1cc839b214e10a485849a38046004408188ab2c7611b429989a3117216e465e8f7a93530d8c9e149a387363dcc44f83d51ef515960118011073215948928dd302063444693495f9162045c43645658732375c01180110aca11b40818d2a8e670d6465545659c360e646eb856500520c7c1968e0b1bda257c15189a31c4611e41cc8dd70052359401d839b1be215341cf80690f8a) (q (ReplayFast.packedGroup 6 0x1f3a44fc1151a45222e00f83452ad210942a6836903d6556c7144873a75a4e0a3e7c16711721f3c0cd88c511a2141c4d685291022059c45c90fd27064a1400f8893110645f469447cf803e1094393c6010cad1c3e17193288c230d9465a458589e259122abc3472ab10e7e1b6871c803f007c43d402391a24a14441401f803e059c45c839d0732008c20f842109d613f42ed8505073e14a2011c557117e059c45c819b003e008c46880110a8a16f40cc83d307fe03742c2852d1fee204488190fd073603840b1886d015650dc21b904f1d220734308458582ce22e40cd801f2cb6008c46880110a8a16f40cc839b01c2058c43683650b0a10b42188eff1e2238f4a5d81cd2c191616468886d06ca26b49e145578aae059c22588b88aaf007c0b388b90aae13f428294908aaf19042a98545003e0e641ce841d0c1e155c01183d307fe10941cd80e101ba1c3c2c290bf215a41747958e9d04a2018401780830e821cfc8aa910d1a3e346c7fb8bd3204d1c3e2a68545003200440e281990b862374ad481c08b0b0e642c28bd31fee18443938ff700b6591c04184370e823c848aa8d1e8c230e6c1cc90a11d223c9c68f803b00aa4c922c2c39b073218448508e912042413c793802f0b0a017cb3e822b2631184621283990e1e1844393c4371c7d184601786108e1f10dc790461180b6020c30f89892aca1cfa011c02302ce22e4212854d0a8a170444588bf236223422abc39d0732107c4c884208047109432b889f02ce22e422385db113e008c07081671172007cb2d839d0732107c27585050a4a0e7e40991071196036e37e834110f5008e1cd83991305007e0b388b9003e263400f84250a9a151406d80230cae1712011c3990046036c855839b217a007c212854d0aae0e7c0ef82f505d23a6c99386bf07ae26644b790e4873f008c84480db82ce154c2a2861101b616ec00f8e5a81b7059c45c801f0aa6151430a889f19f6266c00883470a9a06642e392432b521b8cb37838f06d6141438740238046176c21286568047176c00f8167117215342a289370b8a17041a3888b2ab655644cd966b06d61b744748cfb18ca252a00fc0db00460e7c1cc839b07e633dc7fb85530a8a184400f455b840607f482d401f80220e6400f90d3017237443e78ee4873f0fc42a985450046184406d839f126e434a1cfc5530a8a18442a68019003e0d1cb3586dd0b8621cc1cf838f02c60da406c402381b600440b388b91336007c05c90d1002215142de81991fee059c45c83d300460e641f8855b1ada0404758839b0732430c77290b120be3a842b4805b1ab9156e0cd855b0aa615342a280190aae07044558727124251ac48148418472243a06dc16711722dcc0cd80db13360fc41cf80bb02c623ac92488d0873f004400f80b901c5036e06d8167117210942a9839b003200442ab8399073e007c1f98cf7125e0d1c5b9819b0b7216f405c800301be058c47588e106ce35b41c789472ba60ccc38381f5099a0914420919d093a24424a3c42507360afc16084a312233bd4428811712212386212854d0736008c00c85570d7e04b425188e11de924be2a985450c2a0e641cd83f319ee059c45c8425128e110c4978981085a41440ff8ff09303418c0ff8ff8928f10941cd90db085a4312477c0dd048d036e212839b11de37f46ed89471302036a477c0db11de26061cc839d09a6037420f48ef884a2d7c47747358e6a1bf23e7c203125d036e0b388b90aa61bb42a28615084a0e6c4c080db125e267c5b881ff0f9e36325b8c02909b6134c212839b073a0e7c6af842d1aad267e0148ff703fe364206dc029084a0e6c1cc84431fee37f46e28ddb1b2210dc20481ff19fe336c06d8ca71962073402d853a930310941cd8de51c3e10b46fc496b866237a24acc8ef16be37f44a3c43719fd23be212839b2d75073e212839b1aa2337c0e78dfa91bb3fdc455d6272c79192e27a845901fe5012212c947084a237432588b91a12180c27c85db00a62dbc47788f50c32226446588d110da57e41ac85150e2a217c88386fd09ea22aa46ec8dd128f192c6d348dd91ba2262499c1390a66037449948ef8c96059445c48dd91ba23ba499c0190006449418f83310052085a477c64b1172059409c861919d2227c25488d106b223bc432876506b221b428a895f02a523bea1b87150a1a23ba46ec64b1172237445289330272100c0298b70926704e41cc8dd316e123967e78fd70396395a46ec64b117232e409c470f8a4e204488188dd0e1e22aa46ec8dd23922562387c0ff10da5a24449464b92662604325861913362394b12870e91cb192c4cd8933130218644cf470f8c96266c49989810a0e18646ad852b06ca0d8c4b5870f11ca251c4b0c0d3295524ce3258eaf1302186475f4911922225840bd89329d7f058c7e2899b2c592636221844713193abe4c0864b0c3223ac1b2899b278523ae22188ea9c4b3abc2028f3a955f377cb1a4983a162430c1eb8ea0930310940cd88d092d70d641af896a8e1f1bac30c8811102643f43f087150e1e0c3c1ac898113060fd455784389adb0d0c785499f933e356a68ec1ff1d7d2dd6283870e93770d7c6ad487385ea0bbcae9464b884a23d4212819b11a2141c3258619119613c46ad852b06020d641af88131132224c88386fb115658ec1758d6c89c7) (ReplayFast.packedGroup 6 0x15725fbc59522ae173c0854be98d4e33421e5c07507952f9e19d825f2a7d2f5e276852897ab0cec9ca9117135d2f4e22c850309051d76284875c96e71b0c78186bc96e3012469783bd0af21c2a04bc5d1012e0ff2008c01122112dbe00895f496d300446f54b6780224f1a5b1c01124bd2d7e0089120968f0044a6c4aad80224b924d6c0111b59035600880d4933f0044877499b802238724ccc011236d26560088aac93230044965498d8022369204ac0110129197e008865e9313004469f42bb80220aea4c0c011280525be0088d7692bf00446b346ab80221aaa4acc01128ed252e008946e928f0044a414937802251b2499c01127d924560089148909300444244905802248623e9c01124191c26008870882170044085455d80221572012c01100491f460ed95ec8ef70d0c7dc47358a3a1a9438d451b8082146a30ac4f10a0e1cd22eec4f52809167642691da8b071f049894537804204b2270c06d03ae4a4226dc59303ae4d8a24fc0291a9d0e068f78380865b565c3dc4327abc21ee20d3c8d311ae093446a40bd838e073464c4069805235a46a781c9193901960328be70c362fa2032c6250c3e321202bce1b1b761b8c0328057005235946d081c71b06167425a40659b7614dc03280571be236ec26d84e1034e163c4998069059a127c19680bd1c21069e03280571be2136c27081a7093a129c1968e11254e0c9a196c0571be201946dd81df064f33041ec8e04834f12d470d40698de21bbc2c786bc80cb36ec377806508f214dc0348d8303aa5adc5b5899516cd01a60088dbb00ae37c403285370de61bc437783271c5a16340348da1034e157419689968a6f1b8c70d432d88f21bc437786bd132a264a0d3c58d00523594379856f0ad616c46eb81a71c4d01a600883271c5a1634032847900ae37c46dd80291aca1bcc37886ed0dde24145b48b6b24821574718855f0ade375c034877524b20ab434c86c71c650c9e1968619033e0cc41938da104862d1a196c0110c32067c37983310de20c9c3778da1048608ac4a48bd70c3650045ea406580ae37c46dd8537065a38b42c180650fa61dec2ce8d8300ce492c6d0459d89b613842ce4065a4260f0c6c18065233a351a196c0110a6e015c6f88dbb0052359437986f109b61bb4270858d065a24145b492410aba38c42af856f1bae01a43e892131b0616768ce84a72ce21672034c03b22aa4614034867302fd0cb6014832d1ac914de02b8df11b7600a46b28b63065b07540ef8d8319823684909802d2d65015e02b85dd1a56071449b8e331b7600a46b2831f064e1bbc1968591248238c4154827f0a6e375c2368c171c3648f43718c130d2a5ae45fb4537817a386a02bcdbb1c36015c2c8923d24ae02f46a38d2b03be04dc66040578a6e33044a380291aca375c2b4803b1c36368491e8d4700ae020c29d874103fe455471383a907fe386c6dd86e30b221bcc376856b0b8234ec48a86150c82360c71681f7196d251e6eb853719820f6c70245378b22375c70d8dbb0052359418f832d00de077c94892431a560aa429b8e30926f36ecb5a8e1a92671bc437793e08bbb36840e280291aca07340e38cc10bba360a497c01106de07ac135911d01ae052c1979515004a5204a9d490986da5392481c32906360a8247ac04f19fa4bfc97848eb802202bcb0748d19212277a465c0110aee34fa3a1c0110e86000a45fc00d247122e600895fd1b59226644c88b91dbe100c76a48b9880e10248544899a19a3b9c20290b29107034c0b4487b940e178c54c486d84b20e1a212d28521fe471a20ec69327690e7634993fe8737440cb1a43998d1e35220afc3590a0e13c4a5140db81a60dd48b5402389e2477200ccda30a51004600c88b90a0a0e741cc8023099a057c4d685291026441c008841f083a232c05a85db01b5073e2ed865682bf21b447a80118046006445c801102d2057c9228f2d084a0e6c861819b886e4352011c1cf09d621b4441881d0f82204487e88eb003200440b488b903361094468802306b20dd4069824703d6244443d48838032328445c455386b257ea0e7c86d003222e40cd801102d24aa40a39125039e034c44188d10a8b0d8c09cc6252785006643684250aa615141ce8399027214cc2988019224a1bb40e780dd0cae24cc20f8614839f10944ac4019803234640e7486d884a21b444c81390a6614c46b08b6e913321b40088425239e05a2436c89902ca04e4212839b11a222fc436861b1972440421790ca91330044481889892430dd49c0491186720e0a481c8bf11724aa446888f98a0e0d64294881121fa4ef2475c0111131229628c871a91270dcc390401f83b6086a008c8eb114a059c45c8163112623e4295881121fa004400f88d110da353465788829127224c452c01f02ce22e427884ef114a3754465489382ce22e4282816310da23ac0b388b90a562044881836d02c61094b3489110176240c28e87230d72224a488c01f084a488c9ce490392be5842008c011117d23ae0088167197a22e2474c52123711c3e1b3870e91c30b8c8ca48c58a0e3532455c3632d25222e1b6955e8f9f3c5cad3906c8a9b0da48a04011803e1f3c0b388b9084a00640089691115616e4048898d0032153400f83452ad2222c8b8864103ee0df4212839b1d42430c82f90d52052072c13048ab8b76))) (q (ReplayFast.packedGroup 6 0x25ec48f413f91ee05140f2817302ee05c4126891f05de5814150807f0a6e03d408a8f8f1f0e3ebc69a813f055e07ec3ab87ac834f156405c836d06ce153c35f890108a60da41b5835102e6005c010893b05de04b446981a70a2a259447e89170d2a04547ca8229045650924b2c17302e2259434a81151f12071c7ca4965927209344a948d382e6234c4b2869511e2254c4bdc1a1022a3e324b2c17320123e7c0d0811511ad234e46989170d2a04547cf495da07e3e6415890008a6f005c29b495782e605c44a988fd0d2a40640e38fea9277114c0b880b9062e05dc4ab490188a602e41b3831702ee05c4493893b12020bbc4abc2a11283003c010810292770d9c1b48943049a24ec178904092770c5c0bb817112760e2c151493b86ce25dc2ac836d0a9e1afc1b48943049a07144bd836b02e6005c0108171292e41048388693248204b44b983e907e2128a48dc08f0b81244e31280c7284d23fe0bd824d1fbd239630c87cf045a08ac786445381720da41b3836d06d60d4443b88cd110e21a4447887f04d2051437595970ebe4c6a0fcc66f114d02e605c845303f21b9e2a385590dda1a144ae8e3083f302e449d82f503f2239447d41f98172114c13e893b05ea0bac47286e70dda1bbc0b888ff1236247c4898901067e13c4134835f191e35946d081f903fe1eaca63493b81720c7c1c7445381720c7c97080b9063e1bb422982ef2819114e05c831f0dda503405c8453017223960b981711b42360c0e38d6488a70b8c48b89010ab21bbc2a786bf123e1a5471940b9801e05d400b8177003a114c1a3833300a6000c2ed91b30171236e2a385590d11114e229887691631c54321852a88a722c422980e102e2236c68e8ecb11b705c410182011fbd22c62298965071a58144378343071a581445888db02e605d447289a501ba38741208941049a410246dc5470ab21a140b9817111f624ec6f648b1871a58141a188b111f6387449248b1868658140b98175002e008443788e5134a03740b18e1d048222c44ab88db128204b408a81a11f1d23960b98171040623924d2c17302e226940ff88e4934b05cc0b88ec11c6e072475c49679cbe072c7ea496588a6151c0b981750ab205dc0b88333071e34144b2886f05de2d840b88d9f1ac638bc0ff893a92cb0bd4437495d92ba26dc4b3866f135525764d2895d0cd62592229c05308a644ca6f6cded1bf6401c0e48e749c23034c12049639fca40ec0fe8ed088a70d0c007801708a607141c689631c3e037c04883e91c2205c48e28ff69c3f0d0c229838d12c638761c6817302e22394708c17b10ed258e0b88173124a258ca4b81c5001e005c04883f12071258e0b8817302ea093412d894112c6090412180df0caa40524d2c66d0ce62692229ce1110de0d0c19a85550a8e15641c68e1d0d0a09f42dd85bf0c1e22d445d889b08a6434a70ec887118e023c0b18167113621a445a909d118216ec45d84532d1538460b9817110de0e340f04e0382ea05dc1a296212c360cca6fec60b069a58826fdc1cd038e399a427d28521e6213a6fcc17302ee43a26e9c8c70bc221da458c173002e00840bb83671ba622c26f8c35306aa250a6f5c1c71e8922c60b98177116136ee1ab835911ed36de1ac8ce99bd2345213ec27d0d1733a4453427d914e151c2ac827d0d1600840078101110e231c3398f8284fb09f425588a702ce059467488ad112a463c4344ce981fe221a1c0c38119d23dc41ed8f6699d30f5c1ec8f688703392472383d51c9509f613e8887114e059c44a84fb01fe14d4280851719d2045c456427d82ca21a2117c25f21ed08966ed88870042003c6ed81011b6e08bc44a82251b7644ca112c26902e6005c010817106a20dac1b4836d025a21a443f88cd028a045498d86eb1e723e3c7c3875f04fa1cb41128f98845f00840078ddb020236dc0b98175002e05dc6dd8333045e23341bc8377025a21a443f81151f1e34d40d0969b10de095c2dd88ba845f0cdca7e886906a60cdc134817306ea0de40ae887f119a1bac45380ff1a263d14776822f04520e026f4c8591bcb1f04b274ddb801e00840bb817102060a8235ec54f02e615640bb82d705ba0dcc35e4dd78f6e12ec8de4d239a460e1a49dc939124a19b449d4dd58a3251326e9d5ab05b113462f684d10e42133426c915706361762268c3170646455c26885d89b8b26348cd4dad8d6a33ea6d3c4452765369631787229b27164494d4d91835a46526c6cfa71eb604dc73e4d77848e26241204d69848e539c06a4d6786d20d0c1c742bb84d624bc378802912d60aec1514d539aa6054a6b0c1d126c5357e37484f50fd535760f9932a9aaf0cec7014d518d4618ccb2c4d4fa20a471a6a4c24f109d351e5fb871e9a7f140c5eb44738cde11ca695c46102421282694c6b50d5e1572691d1bf0a51347e19d93dc9a1318641cf48cb83d6232a67fc1eb22d6232e12091311196085a67dc51d0e3533a61ab8cdfa996054a66dc34b0e0d330688191c6997b146427d871f17ee1c8265cd64d238d32de19b949a9963045ca4f4b3f805a072402c8b3f0351084e10682130665329e2c786630ab932762c596b31b25326638384cd09aa1c7c899865e98cb072c925482b805e0f6c02c882a92df1524173826b0a9614fc4b74c1799fa4d9c2104c13869a4dac33d91570bea) (q (ReplayFast.packedGroup 6 0x229c373888f06a6007600e88e71181247e28c8ccc914f0074460886906ae239a44dc8c70676226c8fd886891370594463833b116a13c444d88ad23f6592c434881d0f820e0c1aa88d310fd226e46388b52d2a233419d817302ee226c44786e706e61ae443482e106ae043448f489b918e22d443bc4f1135e1d6e3df86858fee328200ec8c70eb622ec00e88b510ee23341ac84f1067605d40b88ccb02be185440e86850bb61f0487c964f110d21de00b8021079e21a41bc8c9b2b824d34a2a888f115a04647d886db1f910f3e1be92e2803b153c0b980170042007413e887709f2059443488a7119a2d2428c8dd5111e04b429a887f022a12ac25788ad11360f3c06c80c707823bca453c16510d225b4212887e90ef09f419d817502e2228427b816510d2229c466896d10fe3374a0595a510ee176c87c496d82e625a43db910321fa254a4b4c33b2935229e1ab81731692223c08a85131aa51d6e463875b04fa25a41c387b9220e25b46e995a509ea229a4b6c33b12d20e1c3dc91071af222840ba8171069202d410b496984be1a14437834905e6376a3adc8c7067605c445a896904ae1a1443f88d310d20d5c284969f114202d43ad821a92d3231c45a84f112cb0e1c4aec7bf0fee43c2342c68510ed247e2848d5291bf4544b25468584b204fc437458599d20c2c8a242958a1247220fcc4f1261904fe48f81f90cce04fc05c85470ab21b2414a868505ca161444a86672bf20d5c1c187b70f72440c8838877111e231c8e484bb2c89161644a95f910d2059443b888f26261ee488388c70b0a22d246dc6970d95114e0a384528f5b0454a50429591be1eb437686c903f204fc05c88db05ca0a5427285db00a644cc0108017025a25041bb886910ee223c43f8115049e3e824a9c0ab29e250da4a4c92711aa2ea449f494190d2223c5d488cc8f5b02e444a88d302ca051c36481f9027e02e42aa854f001e00843d6845306f2148414a871f05f2040439082cd0dce058406f86390b7a33ac423cea31f9204dc7bf47ad91a625221a7c33910ed07e60fc834f02ca22d21a7c34f0f5a0d2c0bb817112820aa23d6c7ad027e02e417c88df069e07e44698847129321dc43f88cd1277093c1c3892b8f6e249687e9284908f211c49286e7125613bc450852d122e112c45d492bac9622b2492c81d0f820e0c1aa887e8dcf0dc40b981770252333a1a7c1f9028e1eb409f80b9124a0be41a783710dce44ca492c1f911a6237c09f82e51be257e41c187bf0fee231c2788ca0923f1eb4460491789fa5582480cf5520de09fc7ef48fd8c5e090a0fcc8690f5a07e446048f78a1223c6278852883f3237c0fc8357001e00840bb817102060aa41a588e7914e44ac46341f991be211ca4d87bb0e6e1b440fc888691bf02e444a4231846208b480148d78d1e1b3a3d6c0b90f5a2252469c17302ea0dd470847ad8f5a04fc179827d017205a2423c337067224923d6c877027e211c179827d05da16ec3d688b4908f1b6464d47ad867255d481583830f6e43f443f88bb118a2332264c6eb03ca1874264475b8bb63562369c6cb277e0e1a35ec1df07e514de31a824488a71bbc1bc9132827f581405c8453027e023c4be413f8d7a04fc22985372c0a153c2a3817302ea023c07080df0b82264c369824f129209146fc82410c5e25b41ba89971752239a369c171206e538c7878655086240f235ec13f08a614dcb02854f0a8e05cc0b8808f01c2037c2e086bd1292093c80094e31e1e08c432a903c8d7b05cc0ba8559048a327c317885a8a6f5814047892a88a704fc05c88772c0a037c070807f02e605d40bb8453021a225419c853702ca056c12086bd05b205043ab87bb070e093c98989428d7b04342a7854707a617040b981710d1e1af412786d31fb63b2478a8203200a195483046d3892e12da35ec9530d9e1d6c0a0453786720434b02801701be01fc0b98175004205dc097812d193e14dc16c84970d7236ec36995db0d791b4eaed88d68a6f0dcc29b88d7049e410229bc351067214dc12786bd92aa14546a9453786a20ce48c5837e88a7581406f80e108a622540b982dd0a9e151c1e985c102e20ce435e86d30f5a14dc423895d022a093c46b862f0489211e0b886d302e60b742a785470b82005c46f811712e61474423918128e9211e0b88dd50e36250c32a824f29c514de447811511ee1a5429b47ad82e60b740ba888f12ba093c43f837504811af60b982dd02ea05c44bb895d049e1b4c4a9811504820dd44784453ac0a037c070817302ea05dc34787ad193e0b5c35e86b906a20dc44238453137223c4a5e895288a70ce42298382908f1a3c4c588e3297a25123d6c68f0a9e15640b886bf129a1eb44b4884711c51eb60b887ad11e225dc423c1150da51eb619c85368da73e647c381fd1d6914de36788470f824c4ca4d88de88a74efc367413f8b76581405c817302ea05c406f8453208204fc12083752c5609f40b4445381be02e40b981750dba1b4c2298ddb062e090409f903888a702e413e8169193655d409f904083f714240d3c3412d3d04fe09f8923128a09744a8413f827e24a412b8934827f093c1288986817302e41b38453027e0c5c1788225120104fe480845301720da41b3836d06d60d4418b854f002e00842ac86bf034e24fc47b8955027e04b40b9895d05de) (ReplayFast.packedGroup 6 0x3e007801d0a6e02e409f89290042005c126815d02b605da00bc01720cd04fe0ba813e802f003c20d8021038a153c2a38818801f106c01081c5001e005c2dc8090883700840b98171292e00840b9841b038e114e0e68e68883700840b9817112cd0e2e0e58e5e803b0074112c0b903ee374c010822511f905de010817302e23fb40e3901a82eb008412c822482bb00840e2854f0a8e089412c824d0b8619a44a2415b9316251446988e30042071417e836f11a904fe820813f0dc6419a09fc02102e605c4a4b81c50a9e151c2e383f120cd0086010886f1ba6375c0b981711b42264c1c5841a8043008429d8dd710de04fc2aa854f02ea15640bb8169028e234c00e8537069a248c229837102b6057431b86bf12b500866eb904110de05d409f868b224e1af40b88217069a19c400780210202375c0b886df12011a2e6eb886f02e6003c010817101c2078417981010d163d5235ec86f02e605c46e982f5083514ee6ed827d10de04fc29b854f0a8e05c40ba834d042e170448d962109f6005c697853b0a6a1af428b91688a77005c437813f1bb605c40ba834d042e0594010827d0a6e246c6eb96210bb6014c0bb892302ce03742a7854702e603842e0895105ca04b469783d307ca393c6eb886f027e07dc0b88e771fbe14ec82649518aaa153c17c8d8306de18fc4a8906c9bb7059c00e4dd790de04fc0fb82249ba705d40b89265017136ee6a791929063178441843058896187c06383052bbd36ce8e4910521d520c622584f11061369600b80212a9e05a24bec33712f9367e0498032930b0d4c9ed497f930e2614228897e8393406c7f681c91d09364627b8d1e9b071bbc1b991329ad713c48b38d149acb0d247814d6386ea248a6a5c1871ad5351e02983328dff441c37f8a9c9a6b4f2ca21871a9a5b1a4c9c793ba9a5706345b14d1d87aa34b2073c0e700ba1c92682c271287d1db66da81ff0ed933fe27b83f5099533aeb3886e4907f13c4336883f0f8533a62b6856b0e05337614c9308999f003400481329983010497d4c8f86820974af386fc98e70d5cb338dd727b531960a48933065d0aee1b7947903d609040da8c6518e6323c197833322d60aec5b08c9f13e60d144f189df0b0a27a2653c21b192b547c2104c8f86de45ac64781eb1f8e51e412081b518ca31cc499814906660d1415d8619193e278c4ef89f506b2144438a8de510cd323e1b7947903d609040da8c6518e624cc0a48333068a0cd405880ad016a45ac15d8b61193e323c4de8165168e058428089f313ce27bcb4f89ec991f27cc4f189ef06ae279c4ef8de91af131ce1b786f10dde45ac37981eb04821f4c18f85fd227931961b7831904e209cc4998cfe96c30dbc0f58241036a1bb41a68b6112660524a9c4b61869a1bb41b781eb065e465c67f42bb86920aea4dccf5d026e39fa2adc55b1d8d0ad619b82b4842700a410947ad86ba1eb21cec507073926de0a39338859f0c8416749ab84a2530a493c251124d269601492f293330164632499782ee329a4c8c65518e525de28f8d2a92d70d14a8c495786ee3692470c36711c113861f884e0830315a40c044158ada48aa198c3230661025e20a80968a3715c428d431f863e25aa4aac0291a9525260148c94840f0cf410342bd86de0af24a1c30b2a81208e18188228f9315c43e4432b865639924a0c33d2b2524fe19b9528927b0cdca3f493986ba567a49ac00f2a1d24c60149416924f0d0490b48e785ce2642472c0291b65231e1ae932c91830bac87d43318662266245dc51d2346357469448b58a3a34a438f48a18a3a22561a3836d0fc9207e13986648fcb351c8dc478b86da515221ec30326250c161aa84bb097e10f43c587e5060a207a43fccc1102121a61a6860b275114de1a68976869f02d49514225869e15542a7817302ea05dc0b8853710fe0d14b1082170bb6014c44a88690c02248c31b838b06ce089406e888791ca3cd41149030844b0d14b1085db00a622540ba8171042e153c2ac89551286038411296050d7e255a434c869068a58842ed8053112a221c6b688c102c6250244ac17502ee1bbc1b68332910f0d141788dda90d3231c0ba8171068a085cb1085db110e0cfc05a88a109ee1bf442b87f702ce22d40b188f710d121fe1a7887f2c420d3400ec01d112921fe29b834f112a239c45d887e92471bb4ac548e78c02007229bc537069e05cc0ba8171112a0d144738dc08a6f0d3c2aa854f02e605d40bb8171003a1bb41a690e12c42085c2ed805306660ddc06e853691f70ddc19948e781ba085a1a7c0b9125204fc47d825f04a624d449188d3069d23560b9817511cd0d3e05c89290cd236ec49f88d502e605d41a7893912920dbc473c2430482186449e434f932e24c428a817302ee0d3ca7e8d53124e043435688e6932f0d3c8fd4033806647648f048bb84ae22ea4a8c17311ca254430d89549237153c2a3891b2c09264e70180b892fb0d5c6ef8d8092f7095c31e943892ef1804b10497385ce0a8a334c17302ea19a24b6c34d21c1256e0b9900b1f4241c43e782b1128523f60b9817101c2525a473c36f05c109f6a04827c919b13c468f48ad8c3a49a2338c01d12b519a61bb88fc8a7b19c4334853c914f0dc4a5a489ba87614d2447c2a90dc20a82373c2e51b21007637388cd06b20072373c89b115a)))) (q (q (ReplayFast.packedGroup 6 0xe4c1ca88b7119e21ac28187e31a7e1a3c4088daf0fc21fec30c8483021a253405d843e8fc70e5c1c995d922a634fa3ecc1a10571113e07f844e8faf0f741cb8395028a143c08b896f10061ffc3b381530622201427688b68fab0d8460f43dd87ba059c44b44bba86e10c40554481ac2e11d2227c66f08e90f7644e816510d6113c3ec8393072a144c25d88bd090211241ee88cf0faa1f5c3f0884308721b3c30c87e2897712ec27c839111521ff494385ff06961c0c444866701fe11d4b4487f911221f0495d956f119d1ff63ec88a9131623221eec391072611241ee47e38d1e2292227c44f11451f66461844f114613e45fb89370975132e32b867504491206224851107260e543f1444f889e22f40b284810a32513446c87fd0fb2132c4bc8535099e227446488ed1316230c39a86a50c56128424e8079230123b64a7897111d92276265889c8ffb05943ec848112f221ac3fe88f292e3110460f43b7876e0ed400493028903059445488cf090213cc1cb83910dd60e5443581450a2a1fbc3f8846f0cce11c43f5875f06b21f64556811516c203fc44888890d5a243617386e48903230c4c588cf0fb221ac24088c88fb31f640b284bb10d523661aa835711b123ce4d8899311e51f6622788bd09561f6445488cf0a2e4aeca2688911102230c1a98bd511924f340b2887910d621c619c824f1a9e0dfa3eccbf7097612ac28a814506b21bac2278397072a22f445484f312fe1fbc46487b7279a0e0c19c88788977264c457444f90e212ec279898d17ee132c1c88393131e113c4c989a10956269c5d4897107ba1f543ec910321fa1f040559507286e1c4ca1c89470176043430c868f121a253a4c6c3ff131a2fda486d54b121912ee43886eb072a0e5c5fb8515028a1fbc3ed84bb10be50dc5a387b7070d21c646784cb113a113c5fb835707260e54638825704be0974440887110f20ddc0f5851302aa02ec8b58c9f0c32224421c910b239131c65fb84cb113a113c265889d07220e4c1ee83570faa1f6488187c1196a22bc95d90eb112131962228438983f031c0aa498d931a228c2898c1f12f2232260fc8c9028a132c1c88397072a13ec44e88a9119e113c27986eb0fde1f6c20585db0bc621e41a6915698270ddc355498d931a0cec2658391072a22744518d790bbe113c9ea483584ae0cec22288348997132c5fbc16510d520d630f883496df0c0c9c34b6784d64cda4c3c4452731132e265898712f22d9a0aac393072a144c8bd815496cf233c4c3848109952d8665a88ae890313ec29a851702ce1204a6788af112e3f644444b4787220e54322864708151f8ea89861b0fc52cfe39c8438890322bc37584811185132e46484cb0ffb22bc454850f028a0e5c1ca8d5f0ff9132e4c385170a6a13ac26788c90996144c0a288a912ff25fc46144cb8a2e23243748987028a0e5c1ca8b3f0a26132c3b391c911221ab4250810d2a0e233a59fc51711921ba44c394550d4a0d44250810d0a262ab60a28397072a132c3b381529327143cb1a87610ffe25ba240c3930902264a4d6ccef132b1edc4b44993828a0e5c1ca850f0fd61ff63fe896e931b13dc451498b87220e5c33584f523fa2d3a400c69706ba0474388448189022004b284987895222bc287896f10061d9cb1a89871316233c08588969317143c4b788030ece18424c3c4a9130e22bc28788a9028a0e5c1ca8d5f1191261e25485130ffa25bc457498186e61aaa4bfc391072e0e54374866b271a20124b7c3970726045c24144778686484223ac475097a11da4b3c34b0cfa4a924afc13d26de1b2a158c2b1167d256e10588e492b3199c88381f892a3164c031494b81aa05824a3c25f070d25160f5831904e208648988047004924de2558daa926709ac72e492f83d624a62dd9516923707ac7e38ab701ba1a8c34e827d0439215e1a2955889770e541cb87ea890312f425d86930901177668a85dd10ae13143fb8bd6922b13ec385455b9dc2156a480cc1f183a31c43398c8891fb0dbc174944a91d70d9c66c944f035a0ca434794dd0485239e3128d5a91c7180c8a547d18fa21c7a3f2c36d068e13f43f248d583e20272466ce7b206a072c80748b18f7e1fdc3db90fd06b2141c27888b11199234e05a92509177034c12248b98bbe36420d2ca2d01fe299a02fc22900be06920e8c1d11981003e0078b60916b003c63247e5801e1f9244ac00f1129228600788a090df003c45a4849801e22ea40cc00f1b891c260078d288d7f003c5fb46bd801e304a355c00f19791a2e007896e8ce3003c4974669801e23aa330c00f1171004600780108cbf003c5b7455d801e2d9a2acc00f0cc115560078b468a9f003c5564547801e26b206ac00f01a914ee00789948a6f003c473441b801e2632169c00f0cbd09f60078980844b003c4af4213801e1aaa0bbc00f12b105d6007894a82e7003c4a34171801e24da0aec00f1265056e0078914827f003c424410b801e1c2205cc00f0215018e007855c804b003c01240218426066200ec06324b9005e1698706801f04fc00e854f001e00840e285470b8609f4112801701be261c2aa81731b4a05a4aba89450c6e09543e74017802e008400781c50a9e151c2e14017801e08944c3801d004205cc0b8827d002e24a412d9496802f0074007802102e605c46fe897f11b9) (q (ReplayFast.packedGroup 6 0x5344911801519053a667ba8e99026e3ef27e2c4cf1cae45bc24e4fc1843a15dc10b4fb9a052072c7504faf9a9e18227cfc4f109de2f827cac33f14c11cee07f852705021cec40e4f898cd6297a7c1c0c71d813d1643f90f09d6719f47a28eb29ecf1474a264f5582e219927a2d50d23a53cee28e85f50c0e267c38491a29af7133c6bd4f359b8e2ec2790c1ef2591362e1a48d8a99f71c2467d4f1589fa157221dc50507ea110c21d4f11a2a243c2786c54710912f462838bd12add210e28e88429e1733ec88f849c9dff13b452b4ef59ea211b48234ef38ae217026b1c1eb1ac53b9eb4180432d01329e19d8aaa816f02dcab38ca69dc30524a664edf866e253a76ac3f30ade0ef2765c1ef043923ee37781eb11f53b2673e8ec7a022072c81b42778a7e150c2a0827723ad3b0628494c49d7f16242b482b09d73267c04a4eb18baa560a757c12b0246009273ac50512dd399e4258e4e98c704dc7e04c059cce3014631867318a9399e9188c070cd62ff2732c3790be217f44374e5d84a60e1a72dc61b1b4d2d9e1738b669caf133c9824e4f84d60b82304c6090bee018a5b4c26b0d762da2146c0290519252e1ba894a8bbb03fc2ee4e499c92129a332c45f0cc9392634787329c8f006c23093729c7f181c3444e3d84e2248a719c1a1056538c69e59443121138be27885050c3e1494716d65f0ca1389e317914e9c3f0ff49cf445388a63f5270ec68f29ba0912701c41b156d041e00a8009020d37f6169862b073d37ee93188109bf304dc7b249338cde1b42497c93304811a8e1a68601125e47da21fc0ff087d134631784d1289a133455b86a30d3a37bc0ba95549be319ec1694def85a659626f6c337146537a68e78c9b226a37726f2c67b239e377464d4ddf8cf61af49b585470d4659626eec69d0a8d376e07f813c9aab19bc07f8d549baf187c9174dd389de29da6e3c6070bea018a6e2c4b320cd35d6176867d1ae936f633780ff0509321630f8da6990744fc13b4c3b990a320c61d4cc199822872168c2d10cc653aa6d6ca910afa28125b9cb7306525a1a6d2c72f101136865499613152d01461d88050894b0d5c08a814f0ec2440c3d287b7094936461a48b729b0713d4ad24c73822a31ca6b4c51129d1353e37891969a9b0d641ab8b2e9a531cc429e4cc1a50a2a5a0aac41b1935039e0aa80e68a7b055429e400782aa001a398c1550e611c960aa872490130554404482182aa2082403c155100d1cbe0aa872e8e5705543954cbd83da1552659c3452ad132a68e48a4699470dd40a38603069207ac6b792ff1bee0c7c05b822501ae35a2647c4f9095e2472099c0d7223a04ca418c341106132268a8852c96e737dc5b94c3d987a2a4a638c33f2d3d30f63e18a32983f045461e4bf789e24d2c47b41bda03606f47f64bd5a80e50ca4a2c27d12892d869ca913b27052d1e3af87610e5a1e94ad149b18a2626c2556c1a104a640024d8c61f018e471c8858da6934f141c22183f5238e031c31293a69343451c8e4447381fe11ca4c9c35904ae43d46a6498f83d655e464f8619131b02ec6d3498b889625fe12b9628926703bc49949718c4a53a24b7d39522a22f5a4a7c25706aa470a499c077026523ce2ca86ed24ce0764b438bb104d653ba476c4430c4a589246fc44b2d1d0c1612b830491b30d8422580c72d1921c61ab8870919f19f4b3748c984d60b9493948c383d60dbc88e93611bee0c7c0db827c916322c4a59417982f20a1a45ec44921d922762cd889c916f1ae438743b5869a2d141da96030af21c12457c5a102e922a620d8134914717e4b35489da2d20f4403a894c8bdb1bb4a678bb1069619f426784cd0bf217b464c82d30642199438d862b02e9225e354869f00c522461718d66911317ac933488186e61ac4391487988be467a435c62709a1210e35c8956846b187c1b082348ffb147c0bb81608faf178464747d5a37e26ba240c44b2ca64fd221fc3370cde12041c143dd8c5636b21cbc5050e010e561bc86b9265d0e4ea05824f2b650e46315873482ab0f7445b87d507ba22dc0aa85070dd60e5c1ca83930722058c44b439387ba22dc0aa85070fad0e463fe886a82ab0e4445783dd116e0e5c1c98395119e147421f886b028a14240aa889706da210c38f92df1bde124c70c484387ba22dc27584f1112a23220aac8cf087e21ac1c888af0a3a055445e944d11020f7445b80c728c21f5627688a882ab233c21f886b06ae0f7445b850907260e5422587d50a5a05544408811103a02ec1bb87e10f8210e4692861922d621e221fc3dd116e141421f8bd7115110fe1c888af06f20f7445b850507260e5440887e12b72186421f80bb129a126e64d84970936431a065c0cf019600923fec14525bd0e461c888a88faf0e5c1ca85290fae204418483070fdd1f8e27888df0f851f5e1cb839500320c3c18892de894b208c15b43e784ba0e1a1f1c5210fc90e461c883dd116d0e463eb850d08f20f741c8839309da1f8c1f18dc71b7a12c41f387fd19450f8e3eb87e309da143423c83dd07260f8c2588ddd094a1ff465943e38fae1f8c276850d07260f8c3fec52907220e5c1c9881110261fec3f98483026e11c21f1c3e31bba0fb465443e387be0f8c65944a580de58c425247f985ce24ca3f1c4ed0a1a1bac1cb839525bd1f5e3eb83dd072e) (ReplayFast.packedGroup 6 0x33fe3748cfe804315dc0104dff89de37fa14ec443207d0a3614e828c9bfb15246fe48cf85e2233a46fc50511bd11de1b38476a2430ce495e4f95866e3e5288fc34d22c11a8e96c86a29aa707ac64f46e786de1b9a345c36f0d1530261ab8d528ce30d24338473d8a1e1cf25fad64f181226bc5fa510986720062872c3531495436e276910a92e321ac4b84bd986ae00620c5c18b25a125c61a590fb02e2133c38285f902ea1c248cf418b831644248728bd9120e14145ef8a1912e22a025f0c44b14f52f7e19d8a7e97b3062c88490e50a0a436c180835517be2f844b78bd8a1b731a42828be3a3ba29fa0c5d10921ca062c2258a7b21b6447c1aa835917c5447e50c8a810c4a58549e150db8a46436a885c33700314426221818a988b110c2238c44a20b0d8487fc0c7297543ee1a581710e0d43d62258a5ca1cb062c2218a54a1b7241c95d837910d621bc2fc82b705f242542d784b8a167177cad25051866e53a27cfc9f5141e35d4528495f9206199c07a895e9f07471c4ec4da5889e0e9e1d383a51b49368e40e87c123d52f461728183232a06cc828418b83164b425dfc3611f052ede5308a630a0e27f44078a548aa73cb4814822920bd0e1613680b10205062e2a9838503162f445f08f9f0a0a14ac409881d220e1f044d78bbf17b22d3c2ee8bdf16ce2eda5e8c553070a062c2828c6906aa14ac40e87c12bf629fa2a9c18b070a154a5c4ca25281627da2a9cb8917a213bc2828dff103a1f045128553144d2f461aa84ef11da2aac19d95dc97132e246d184ef0a0a37fc408881d0fc21f048598bd09b4757e41aa84ef0a0a368c6ff4e659cca2a8c865c9af1495399612b8cc721d6293a5c4c4ef0a0a37fc40887e1216620743e08b8917a328944d78a12971313bc2828dff103a1f041aa964f21c258a472e825707060cec51d89f31546399496143859712062c1c28a1915021894b0a9624870b2e240c58bd109de0e142828dff103a1f044fb8a271c930ce4ab1438586aa13bc28288ed1bfe20743e08a0f049e0e125e8c4ef1712062c28283f51bfe204440e87c12196436c5e892d9144e55bc5084bd18a3e288c5138bd110e61bac1ac967b07062844509868f060e0dc409494ab0fde4ca406e845705ca3924250900f262d436e30084ef0a0a37fc40e87c111da0d54b278a3d2c52094c4fa92c3030602c40568cbb21b5432e27785051bfe204487e90cb1442544c51350cb89de23b4b14825715492e268728379120e062c8658b8910d64aec43785f9056e2f7617c908e971343d45c490ff17b9432e8658a192c52095c53d421f99361abc35a91cf06f2241c0a3834d21c2432c6e387050492175c99f9235051e087a872c4ef0a0a37fc40887e1216620743e0818b21ca43ec50989f706724c4a87fc25d2c5143ee0c590e509de14146ff88110fc242cc413881d0f820de448390fb10d6473c43786190bf20adc81f82f9070e08a480d50fb831643d6b1490e984ae093c50450e589de14146ff88110fc242cc40e87c1031643a487290ef9426361c50850e5a19643841bc96291442097c87289dca1d3062c28284ef1bfe20743e083552c9e432cb1490e904ae28da874d0cb21c20de4b14825704a627bc872d2c3224e174c303886ea19743841bc886b219647dc2bd886ea153187c854418b94aa062c50a50a19026441cb1f8a60831714140c595eb214237fc40890fd250a298a850c18b2bd64282870c379016202b486dc0dd0ff942ce28f92ed2956186485950a18a0a4aec8e78dff104e186440887e121b640fa0c5ca55031628526d3d0a114c5062e0c584ef11ce298a0c5c18b1b4d0ade1a586810e09062e1bc886b10de326c8e786190d1e13bc2828527102220543f087a10eae40fc05d894d021a4aec51f835b0572444c09e82b7034228ac07a826713c60d2c340818b0551436e64d80bb129a125c816822920cd369e52e84ef0a0a37fc40b88330c3e42a440887e11b4e436c4fe50a98bc642a286dc0bb129a043440a8757028201fc05d894d024e04840ae80e291cf0d8c4734d4986723522865ce6504350e4e19d8392915f521c45750c5a75a4a12859c0bb207d42a6128864ea14328fc52f88738a0e21ca84ed5f91f2a48ca4a2c1eb128941beade94d0a0cb010401f89032711418e833902d038e3fea830d0412036072c74249a980860ef245bc10d116d187630e89a8a0b71accabe5051a05618e2158c58905613fae0f581b71fd6243a823c627207537e63138062910f37e47d847cf910e1f3a7dccfb920bd40fe28293b29f6716c40314f699ed204dc7d9503b86da21ba815c1ef23f1092631d81d904914066a348704928b06d44a287430665251613981b7128923964728216a02b1a3c30c8b74a01f15aca965009878a163c2515007899a4932802c32901e62412765d2671d95400e28e92eca0030fcc2b791f29ff3117c20b47c38f86288a765cecb0c711f0e51287c314213fc635980629de7117c7794d05878e01f2306c21d1f821832091c1231a093bce359881e8dab3bcc0f0469f8d3e1b5277acef520c93fae3788609063d1b5635486d51b8e1c127f2d33109393f6e29f92d69fa30da40f5834522963f04485860c8ee305243b84fcf830646a48934f75a0ce3a8c0e5902c99070da41a292231b82320c89f913d24061f4a641c36903d6))) (q (ReplayFast.packedGroup 6 0x546418a82ef2512128c25c86570b463d540ba4315949a28a44998a448227062c1b488112ae243f4881895303e2078c638952f05c606d440891032a0e043c08990fd0e2650dc05585092392204c3ee87f709de11e40828123004a009c18a858109de28e44fc888514621a4422180bf0c420e9c39793d30bce202218ac5810fe60d94375814507ea02fc31087eb0cb221d419e831502de1cbc398883b1012117434d83a5089d21d650588751b4a280a638c50906d207ac8a348578c0236fa0fdc00f01ba447a0d3c85703f6062c3c581a713b2274c283969f19a62c5a0d3c78b0a1231c48a791032392454c175952f154a069c50751539496069c4fd514f90222134676940b141131c6284878b06d207ac6699149154a31c451e51498a12451eab89026a05b0bac931485783f6062c3c5852f10ae27644df87018a0e1c0242bc78b0a1237fc40888132206441c8e4940b13f63e0c507452f86d213bc0f58cb310ae14bc4ec89c5088626ec30c85a11c5114be1b481eb196614242979027902237fa297d1032ae2472452841fb831640b481381fb2266205439b851d06d2235c38f41fb8a5e2a844ea81fb141514be37784ef03d61414297852b1022440c55089d50bbe31c48e48053147211dc52651459ada2712816c18b1ece409e0c59027205a1bd42778f2b0a0e51ac29488111026441ca059441137e27ec4fc82e32a5d40b627791331022204c8839441205a27644e1946b1ace0b8c4e2502d83d60da4ab8877b112228f2813c18b204e40b4554513baae2549a816c5070886203c50550278a0a0da46ff81eb10222aa4ab889d49063187c1288830872f0e5c504423386b606841194fe584a207941b083f50c3e50c279ac17b28453cae5558397141d21fe408910310fd38be2f193929c0b14748dc9047114715b445146a9a99e133426782f1290e0d1c79a93af0d520c847598591094d30be28e8c2f237124a6517930114851a7e4fd89bf14064c044fc440b8b76102a124c34723ee180496c85b904920c8c4944249a3ee0d1c1c7869f0dc20922700c24d245d32761b186eb2b392fc60bd8f4097df14141a0896e837f0954717418b837e28640c581bf17de239c0b18bf091cf13ac4738a8097e306fc88289ca97df06fc0c58163084a272a5e4c4f12209239e4508c6889ff13c409c41bf888606fa148ca0b10e627ea0dfc1bf09fe2f240c541bf831606fc3c584ff02c613bc47389d8837f13fc14881bf0316058c2968813220e275c4e985df13aa479c4e64bbf93ae2c5c6bc89d2971b09ac9318a2689ff2e3427785090a56204488184ff0a1221fe8e48a1289ff062c0df8291171a35b45f84291852206fc0c584ff177e2f2227fc29110fe062c0df8291177e409c5f785231e560d0c8688e051c0232740b184ff13b214741b6871f294e122c17784e91a6a3ac42a94f2b977e2fbc2968813220e32740b189d91e1230be617904697df058c1b391cd13b12efe43f8b8d177e289c95d8bee977f2e345f784ef0a1214ac40890fd0e261a3c8819507021a2e34409870f1e552e362778bbe90ff12b48684291831606fc148887f17192fc62848a21144a31c45084b8d971a2f260b189c0971b1e2c27785090a5620444099103220e3f945f8940b23922e346598bc89fcb13bc284852b10223e0c881931b14253e0e1b382eb2ad20c64931487f83160a4443f878b204e058c4ec487f90fe14b2795d1070cc9379e2fe8de69e2703742a94f0993ae502c4df4c2f868a529c2d882fa97df13bc118477bacd22942118d669142508ae3bd82311e2608ac7844bc18b32482a5dec0e300fa057258bc33f13852b7e04480e295b7177c2f18ad48ccb13bc3e1440b868e19f45d892d9275e0bc419094c08493453426784cd1fca395a0dfc18b1e562b7c0df824909de102c226834702c655a43328b172cd230ba332c163068e4e9465593c30d1e186432b85a102ea521c33a8105034a19947bf83210dc60e3a205cf2b031606fc124852d1022440c0b1840b204e3e0a205ca27068e55a40b1852d10261f74408910309de2f041fa8bef0bb6102c56d83a326362ef25f7c3472ad2058c5d8966b020a2fbc36e8f7e97df2f0407f8a1095bf110c29688112206062c12481630c76435456f8bef0c3e289a56fd0270a5a204487e902d14412b6e56d83a315bd06460ae8dc7043a086c0f789050322018a795c1bf1e5540b69fa89c0a04f24942964f2b88860a420dfc443037d08b6833822d04563cc4b24902c97832b7c98d8bc0924b24944084c9da1aa409c82f41bf8492062c795818b20be058c1e9824909de11e429690d1102243f489d91450c32195c30083f107ca0fac2de85a31d42430c858802f193a40a4b2481bf0026038a8a2d3c3286e0d8c4e0513b8a5a2044881905d9f06289a813c22b045a40a479685bd2c913cae0b190271e552fbe82e8beea04f18ec81390d4a26714146ff4ae98c362ba2795c52d102243f48818f2b144141768e38b38a04f187c30d8a269e57471c9428b388ef7417481382291e550926221818b0f160924148c52309724342124c18b0a3a46e4899851d06da1c7c35788a109aa46e42ca878b068e1bb412492670a82175cb35868906660a3c148828b0ef544ce2d79046a24b371c900966aa15329fcb4a8a80a07f1114854469f869a1a7a476c4ef11d9) (q (ReplayFast.packedGroup 6 0x1f5453a416f82c6141c634852d1022440c5d685070a5a204c883881121fa440c1b48c6902c621cc3758479055a2e4c4e5814506ca55c4a8380ab286e1c4c0f1810f0c46188421a87eb14fe19641a086fd0f5617940b78821100e20dc3d793950d3521ce1b481eb022631a429688112ae2317c4394b6186822d825d6c873163f47245214873963e21cc57e4b939026441c4088baf15962eb4a20952f05c62e4a62fd17d139531160f5815d1b4e5342075c44301d52e862f18c5e973f2e7c282880f149d2e7e5d08b9f0a0a5a725fac25d21c90a466b080e282fb05f40a040eb852203ac5fa818a984f058c52f4bf581a6253464d849721a12ede22b87ee92230cf413480ff2aa123ae43989e08fab03fc3379432889b0ba4475429181d6062c06994ab0522244422687d508a22a942778a0906725a6452547d5831603ac1488911089a034ca558c2706ea034ca56810d295613bc28383592c4a14ac30c8811103a1e843e087d51496599c4fd47d597ea067c45d444d86ea034ca568127024252ac27781eb22d6057412094d10c32449c433844d0fa9219e2cc94ad0242049c43347d581a652ac0f58375295a0484093815d29a2449c120819f021a1f52488c44301d6058c531818b01d60a440b180d3295613bc283852b102243f451f952114b9219e1a6913f03210a462218bb7031603ac06994ab02c60dd4a56810d0242049c14888671222309e50783391d71244608684ef0a0e0d64b12852b0c32204440e88bb0f421f040cf8bf5122227ea5fac35905660c0cab14bb78886062c07580d32956058c1ba94ad021a0484093829110ce2edc531816301a652ac27785070a56204c3ee8a3f1376186449085b9063627f45eeca5314ae0e8c27793d3101a176c10087050dba419a433c0d306ea13bc0f586a322d6057412094d10c32067c8938bdd0faa113628383592c4a1c54226886701c61f040478bf48fab294449e8c270a0a1f546ff4bdd89de298c5ee8c451b4f023c0714bdd937628fa148c0eb03160dd406994ad024e0484a558bdd1d82369c22184ef05220ce475c833909de141cb3242918522283a760c15d223d2f76075818b06ea034ca568127024252ac6d3844317b9396e1ac801897bb2f74afc8e5b1d7357741a98a509cb70d64aee4bdd82c6034c1ba81eb02ba53448938bdc9b4f03ac0c5816301a652ac22184ef1b4d372630c90029b7f0bbca8c4b378c5a06c2568cad10bd22cda6d2c3592ccd34460d6944f05b2043468882ce9ab70dbc9084c718e4a1cfa569c0cd01a200924a2c1ad243a327a44fc029128903ae07592d090eb0b9c9834857867227e241dc9fb2816293a365c2e70ce11a7e19d89d68b030ddc28e88530c6221bc38f86af0c661bb40f5834d0b02371c6a5957e8b030d341bb81eb01ae160426a8053065e176c05890f90e1602540c786790a8d16061bb81eb1e764bfc87c80b1031e3ae2256d5211565128e2f18314834f2b040bd8ad28287142498040eb81d61e2c0d3818b094616044ec858106d2141c4eb8557275e04144e68dff137a270c07f88151efe1d5c2568143139116063c584ef0b0214241b484ef22920ca434f95a90a5214242778cf107111a7e2848aa319da2044881902d2392293a251c0eb034e062c251865399a60da44eb89c3068e1a8c2ab89bf020a27344de95ad0bcf03fc0bd8f42894703ac3c581a709de128c2c0caab2b521dea251c0eb0316334c3c581a706d214bc2518525868e56a42ab95ad06ca142427784431bfe3b046ad88110176186421b9103048a4724944869f13c228a40bd8ff4894713bc11d85091f06409a1c4c811220647245254113868e54641b481eb23ee25b4300885703b6545a075c1a703160da4277811301d6274c4ea89d708a20e9c4ec851d0e3e1a3c1c4881508bb1cdc36743a788a213bc28388730a4a2714408881721fa1f844198207001e26fc2f18315137a06b41748c9f048a405495c42078176396a075c113034e062c1b484ef0a12081c075845d04760e9cb34877b0a5227ec525851d1116205c40a85e308a21c7c52288330e6e1a3c36583150cde27841778a2888bb142495d8a0f154a2aa42f1845119da204440b88150fc220cc39b831513ea06b4174845d035a0da464f82430176186414e445d91ae4ae218ac25b0ca503ae28484ef031603ac11d83a70ef614a49fc8314874f13bc5508a4d08a2227a11dd669149d03ae0f5834506d203ac95d800f154a02ec0688ced116a20444918d4f0fc209c414e81910c324db2075c34515562a8c8018ced0c3220443f0829d017637047e881b5116a057447d80eb0245081e284811303160da4277914904762044409881522061cdc8e4820719e2292a103d0fd0e261a3c8819507021a07ac0f183650dd6051427795490e1e081c6788a3712662a1a103c7970efe2a845058a3913e2178c12d820728310e9606b8dbf0bb6181c0298dc91bee05740688d76862b0da428e91b90e3e18cc34786af224908ee2848dfe8227062c7b381a709de044c4ec89d513ae51ac1a389c51ada07ecaa989c3137e08ec4de411383163d9c0d384ef02262aac1a3877b1ada07ecaa98a3d141e27d411dd5ad02f6110c7fb41138a12069c6ff818b0a120da42918811102a440c87e95710e6e4724a8389530e260ca418d81f3021a08ec3478113149e) (ReplayFast.packedGroup 6 0x1f0440890fd0e661a4c13586ed06921b2c57088c5172619f46ba82e70ff2543408089dc97271bb429184b31c2e44745114ae189de1ccc3498aa11aea27ba365ce5d128e28843658aa08ce3180496c84ef199620743e087330d261a3c570867113e239745114b1f89de2e4c58f84ef06b2332c9e188110c3243f45ce8bad13d655e450e4bad928e2a425cec8c515212e4e300873319961a3c40e87c10ce22b844f58e5d143919c6376911d0ce213549744ae183060b949618d8b197602c48e9932893770cecb4f90ca91db32f46b84857840e00cc2778857134e13bc665881d0f820d649e1861911da0d641c1833b144a036c4eb48578a0e2b8442b492997ae2a0a42bc3590d470e0c19d8a94845b081c01989bb172624a411684ef11f228da116c4ef0e661a4c1ac93c30a4628e411684ef199620743e0835910ae0e0a116c6a30b7212c42dd822d14212e4eab78b1f8a0e2b863df87f71bfd26ee10384ef199620743e0956f147613bc1ac9662925313bc6f689a28ff319f43fc480f8d324fea2a6c1b70a991c560d68e1d2b8511765e191c915c1081e22e82070e2a298a3bdc2e70cfa48b4a8682130aaa4ca238ac4ef0066058cb1b8a970a52204440b91030ff620cc55289d908a247fc08b875b1a721dec1a88301144e02ecb4f8aab001e283c2f1831513ea0ba4688868f22462a32329ccd309664342103c45d0066081c52c84ef0a0e14a440887e121fa204c52e84510e290e9e0d688ba840f141c2778163125214a440890fd164613bc28385291026441c40887e1134e274c22888ab1382081c32989bf101e275c1d395a913a9194e448800f0ca6275a494c1630a0e13bc54889cf08a233b445591a71022204c50e868f220643f48838369195e541c8e489532ae228146d6810d148e06b418d8a950e1e27ac51995ad2b911dc6a6a81328e2b1bac1fa861b22724ef421c847b061e1faa380c6191175194e58b8d788a5f11445484525a8162ecca208b9688bb13bc019877108ba149462d8a6314b22c7c294881110261f74883865313fa502c530865313fa1f8487e86eb09de0fd422187010c3214ba380c443124216e418d8bdc8ca71f8487e80d306ea1bac277916b0c320fd4221852f8e2a2dd421c830f08f61fba292c03302c613bc29796370a4a14a4408881321fa441c38086f52b52194c591877a8e0326ec79545258a5e334c1b489cf152e1494380445d89de00cc4948c5b14c6296452f845d0a5124a60b184ef12522a5c4ec8aa92c961dec40a87371ada28f44998a8c925358dc2778929134e14a44ea845d902a1a4c22e4929ac6e13bc4e78a931752291c29488151ada1cdc519893315051f566fb82248ee313bc01987710faa058c53185451429239e527880f13f51c0654a8a970e0228123eac4ef2c6e2c7c49487d52b5214a440890fd11ce2c8e4d38cd713892c7e5318a59134e271a3ead63709de24a42948811102643f488387d5137713bc66b89a713ae2714a058cb3137d269e1b291fe9253273c54b89a71439201e16d82d90b761684905477189de00cc494880702c6298c3b88a58900f24a440396370a52204487e89bb296e4ec44e049bbac6e14a440890fd198124a6613887691cf1dec4ec487794462a4c3ad89d48ee31dc450a483782c6298a403ca970fab289c3ad89d88ee31a4c9a7475b86c247fa0c5c505238105be1ac8357164504fe30d926881d70d5c6f14033806603ac3ea813f120e2a0209fc0eb03161d6c3ea80d3295605bc1ba94ad021a04840938771030e04fc3df87f70a0e2f5c53a4771948607ac0ae824129a2067c893893d145d0406376836f03d60d343658771020105be075816f14a91d6e019818b01d605bcb0a8e270eb61a8c3ea80d3295629540c38a812d32290a3adc18b0066389c075816f150258542838a5506b22f8a019c18b01d605bc40387d501a652ac0198a55030e04fc3df87f717c214b20c3c339140104fe9898873173900ce0c587d500660dd406994ad024e0484a5581eb069a45ac0ae8241042e166414840338faa062c06994ab100e03ac0b78c69106e00cc09f8bdf030e1d6c439c38317ea0e1a0c3cbaf10ee2e7209fcc4f1746237c625403386ea034ca56812702420434a5581f703d645ac0ae824129a2067c0e2912705f23b4c78f809310e6326c357813f0abe061c0198fec90e7314461a893d181920de63487d50316034ca5580eb02de1c348548c4d28d630a2403c18b01d6201c3ea8cc31501201e0c580eb02de201c3ea80d32956295453e8a4314020ce4410d38321e6558a403c807031603ac3ea837501a652aca568121024e111c6228a64900f062c403911f016202b43ea837501a61ff2403cc69031607ac0b780eb0faa034c49094ab0c3258944dd8c288fab4b440b7c16302dd1ebe47b91510af905be3d7816f01d62f823d7c7af01d6272c075850911ce14ac40891032392290c95d8a808f5f05bc0758be102de03ac4e5852d102243f49fa8a7a8d370d9434d416f81d605bc0c58f67150105be0b180eb139658541b2816f0d374f0c21894ba8cb324a453a416f82de062c07596151ece058c54085070a56204488189cb1f062c7a0b7d615031603ac0b18f671502141c295881122062eb4075818b1ece058c54085070a56204c3cb816f068e54644398d6d05d2280453e8a2f13ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x326c8e794ef1be616544cb8221055103a607481e084c3110c4a680bb053a10ec7c982611f351c7617e89e31d8e0502365d1f710d6326c8e7859502e1194e377837701ae07ac1a48fc72792033445a815d1a422d7a22ec1630066148c22e84430ca51176019813109de11742818529102a1d5c080836d0692215c4e281191f420e3c177814126f626f40e58f96846347dc8a6886b02e2133431591b8814b001c0808033046213bc52c80a50a0607ac1bb85291026441c51f9669138e051c06d80d30c5e2534120887d00ee4ab449140a589de296428180a50a5220443d087fb147e046464d868f22462ff4889835b142908c6003823108ba13bc28185291022440c1a2810106da00cc29182d102c604c4365888b11521bbc08b8d391f9202ec9fb8631096619ec3708c988d9704040b1803305a213bc281887723fe59a41808a4b2d3e293a22ec03302c61414200cdff1022440c36542d183d60d141b686ef0c5e3f4c6c4871d12360b4447d4231800e13bc0198101080211740b18131046222a64e98451138a04647e1487789de140c2948813220e2efa42bc4ef04611176277834506da529c0b1823108ba275c8a691f7099a46e438f862b246d11760b184ef0a0614a411884431382204c883836d162e1bf42ed845d13aa33849bd8f130436547c6e8445d8fc6270a118c75b046110060b185051bfe2044881845d058f471c4e7400782021bbc291800704d60b1c44889b702d10b1e16380070066296427785030a5209ac1a4810106e621dc20089671152051c2909235081a285452e8a5f13c6114442b440d84d60dcc172840c880321dc27785030a52204c883826b069222a40c68a5d08a2298452b85df08021bdc52f866712e522a627780a490ef21dc435948d115247b243bc4ef0a0614a440987f304d60d249688877031a0a8c150866701ea516452b418d8306063243bc2e714c2297c52b84430801063637783491b1e07b41b9826b028e48d40c7818d083615546d78e671299103669881710d6e06cc8ca42c7800e35f40804007800e040401982c714b213bc281852910262044881840d0176034c69c89c6881b441c0f5800f1f8e21f2163c007020200cc2068163020213bc28185291022440c0f583450dde0b1c007888b0176034468c80df2aa634e448784431f7226f2163c4ef0a0614a440991071022440c0f58345058e0dcc5df8d39017609047e881b502ba22d413888fa881b14140f58345058e13bc6ff881110261f848838a910886263c1a2956903d61bbc61e8a9513d6003c445955d01be243c7dc42c78dde18bca5396591b120b1a003c1010066001c20680070a42506c43b487d94562974ab58a6090ef001c0b18a2b0f8b13bc281852910261fcc52f845b14ad1d36638808288b719bcad0440d82c62962003c4ef15c202946598006814b271c3ad8a14800f001c22189d5068a270405289d32aa626f412a905e814b0d1427785030a52205439b80a513ae453430091f7026a406432d88aa814b1f8c2008aee800f13bc43b8443068a07dcaa984ef0eb621f42818529102a1d5c08b81411022440c69c805527a200ac8ff8311028a1cdc40987dd07ea02fc96f845b000e1c943a687c5005627740528081081a2c7e68786d095c344cc4afc8112206273c8e38a1c91571a3c8924857902a1cdc40b8833195a08b694b86ce840f09ac17281830542532469841018202081c2778033045a215c54b8a51141e140c1a9910890af00cc1038101045a13bc54b85030a522044409881d2206441c3e0963513b2283ca058d491556289c0698857070e1bb41a58d8f03e209ac0a383712406096412e89f5154a0b9459b9543126a155242bc4ef045a2a5c2818529103a1f045078d49144e2044881963513b2205439b87e1147a593c4368387061e0c444fa825d035a2a9445d85bb0c322aa41fa844308724b7c23d86ce8ef7140c18f422d89de08b454b85030a52204440e91030f421f04b1a877b13b2289c52881eb06ea034c1a9811904824c4c0cf94208ef7140c294881d0f8220443d083551cba0c7c1818a5113ea43ac9c38257155216ec552431f9b4614a2116c4ef045a09ac54b85030a52204488196350ef60c7c37689d9136e289a18fc4ef0a0614a440891032c6a1dec409910704d627645138aab136e0cec37e85db063d1dee294881d0f82205439b875704d60d2415681f71cba1dec37689d913ea3e7c1b88d8f03060b94698895f15511dee1aa8023155519c61358371028e248c0f68349246a1dea116c4ef045a2a5c28185291022440cb1a8a2713b2034c0078a3d15561614546422d89de0d5454b85030a5220743e0964f147904061038671020208b401984ef199620743e087330d32215c72489fa90af13bc665881d0f82392413584ef0e661a3c29188ab0696215c27787330d26282a455c4ef199620743e095f92ac5215e173867d2a1a0a8c37291f5096119c60808207006619c43df87f70a0e24a2338ce491409040611682070066215c080867109de1ccc34c8ccb102243f41ac93c30c3222ac50981eb12422c8a455c4ef0e661a4c34c8ccb1156204487e88c5149522ae96c8a4c8ce313bc338850709de2a442288ced2c4a22ac4088619143a440c06d86cb9952273a338d2d91b421cca080c857045a081c0198b1f0ce213bc58f8ccb103a) (q (ReplayFast.packedGroup 6 0x148c43591ed23ee1334099867b1be2076633a871b0c56018a099d1f70c0221ac1a681690d96326c80c865b0ada018a074c00702021bbc27780330266140c2948811102a207488187a10eae1f04b1a838901d207640fc8349087607ac4eb89b71b1e099c5518a4f128e0d4c08c82b313e605040cf82f300fe4faa21dc34909de140c294881d0f82121c1bc8a251cba39944f986a717a236ba0fcc4ef0a0614a4408881d0f821f84551852508a2251c0fc898f13e508860698d5283f3289476f8a3a83b313bc28185291022440cb1a881d0f82204c883833b2d3e07e4333822103b2274a110c50306765a7c51b84431ad62a1a0ecc9bb028e3594173818d235103a61c480330202001c09984ef0a0614a407482d5028e0de48e78c9b0b2a10ec0f58d91239e186464d881d0f8220443f08aa30a4a251c14e80bb129a0b3415d40e9826613bc2818529103a1f0440991070dde0cec4d7969f05aa051c1bc91cf1936165411081d903d6364427785030a52204c19d969f01d107660ec8665178e07bc1a48d8e8713128c1c44525903a1f045278d871475128e080826108bb0b540034389806604040038133087611741c4848789de140c2948811220658d44eb445d88760404019800702660e2427785030a522044881963513aa1f8c32989c2887700cc0808007026610ec51284ef0a060d541fa801906120c1c96f8459151510ee27780330202001c09985030a52204c883822114462d3c50d422189de088216ac37d25a10886281852906aa44a2099c13304420b54409913285ab441c16a8a94873314144a742d589de42cc54842218386098457041c38c5e16ec346925a82671bbc0e1814706f2326c347822103d6034c4a68241021a01dc0cf82d50266291c6f6958c84430e6429784ef04410e660e184ef0712110c11043898c5e036a110c5050a5620743e086a306aa28720e1c505152a0cec899969f15222a542778813220e257c3298c3c818737644a640a183b218e42cc88e0800f001c0808033014208841c48a5909de140c2948817106620443fd87e1018627f40e18a5d08a210ec51f811919360e6452b443b8bc60d2c1bc81470dde09ac6c7831513c60b9421d903f142a07c490186e70aaa1adc49a443b99b240fc50a40c389de030a1c4d2d10443058c08080a1000e00cc110836d0a460b1c21d83891f9204648a2443b8a46045c1b682c71f920e269d784b2858f0d0c09888bf04d60b8caa995108443028401984ef139e59a46b68a46817f204c8838a0528162a52051c3d3267502860038101006602fc0b18a59145627f427785030a5220443f087fb038629742f18451102a1d5c40b883310261f743d0903f1a82285405080a301a6253408687c5269a28fc64d91cf0d1e186409e8141090e0ae432780f7039637820e1ccc3142a326c8e7861908860a7405d894d0386154a05fc523017e05a2061c503214214a205fc007020200cc110843b058e0d1c27785030a5220543ab88171066117405f95a90262030caad853b09de140c29481172cd20e247d089fb04b62782061c87f138102fe16384ef0a0614a440987971116128c09882fb038a02fc4df89c51386275448889cc817f140c29488150eae20448818523022e59a469c93d102823f244468a29018602fc01584b701ee0f4c3a644a3858e140c2778529068e205c41988150eae554cad68525137e274c22184a313791496291811727a205042598dc511a211ee0e68ffa88bb13bc3ad89bf207e274a21dc03302020884163850309de21dc8ff83010a5220441889669028a1f8421d83f508861fbc5cf86a705d61a3430c843908f6427a21dc0330202088416384ef10ee47fc18086130a0614a440b88331026117422180e92d3e2834717831513e60ba484c4401946603fc54142c7858e0d1c28284011522554cad68a05146657244f542c7939e2a442848ced1026441c6d68a94844313bc11085030a5220543ab82c7087604c422185250a7727144e181191bb62732292c1171f8510ee445834709de140c29488112206554cad684430a4a34e421d853a8a4b26fc4de8525138514ee277875b13ee28444ee852582f63fda21dc0bb0c5e20b2163c4ef0a0614a44099107058e10ea22ec4ef0a52204c883843b88863c24b3488e6858f0db421d84ef0a0614a4409910710221fec88182c70c5e2adc3478f09022e34e424380bb086e091416a8fcc858f13bc28185291026441c784875b0f8508862828401058e21ac8998221143a228c70142c786da0b1c21dc2eb2ad21a9c18c8ab7100d0b1e8998813220e149454a42219022440c16340e9a20e2a8c51b9441154102961ad8e32800f001c052845d020213bc01992d1044210ec52c85030a5220443f0885706f2051c37780e903d6034c3b840e98692209c29d818305e603a236dc3490dde19f45d8867b0bea326229dc82709de29642818529102220543f087570a76278c0a086db234a40e40e590128db701fc64d86db1ee9215e4a680bb053a18648e7443b82024b441bc81470dde00cc21d871d83d6034c3b8894c8a77043408c894d185a2eec05d8c8488774b4408080330442326c8e794ef03b1088608092d100660884130c5ad0a7508862778a590a0614a440a875710221f841a48cc3104e19040fb8a3f0232110c38e81c503060984074813d01ea) (ReplayFast.packedGroup 6 0x29dc5178a4314aa04646c3947d2259114622884bd2cd1050e05f8033000e050c28186591395050e6188b191816050c633445b8232045c57e4397939659a4521422190d643ec29f845a817f0e240038397017e14ac29785f914f6088452a45f990d6473c64d862b0a771ac420d8175056d14be377834b1b1e23a41718c9b0bae1adc20d8171056e15dc8d4452b871202fc9a6852a8443088422596288443097c12e825713ce28041108a188a57001c0198523096604147bf84ef945e03fc53a40bf8a4602fc251cd6d02d102fe1cb8389000e00cc53b89cb2c2a28bc7ec8a55017e29ec1a381170eb6517c50c80bb001e554c50095ad2b92279a05fc0bf143258543ad445b8c5620621cbc3890dde001c0198c69072e29dcb2588111026207488191070f8229fc52a96351396051c22d84a314f615f46638a01223a2862251c007071200cc1cb8a7714aa31a4b258811220658d44e58a7f0a06008c1aa80e91431116e53f8a2f0b0a29d21f3c6a71b5e2d242cc826b028e0dcc3779686872f058c019800714ee0e5c171834318d2272ca8c875b14310e5e6348033000e0e2453b964b1026441c4e5875b14320e5c0038a7f07ce15f453e8cb314010e5e53d83e70c5e1a3453e43898712001c5404389881a0e241cb80070066116c52184438a0e0d7c34c8443097a32aa22ec68f22450e5e22e84a307120e5c206800709de0dc4295834b04d60b9c52a96151d66461c399452b8a0e001c52a8a7b145e149619b861b29d113be28384ef0ff203d44e5811706ca337a277c9cb14aa3f6451744a3881a001c53d96152c96204487e8a7d0d2644e222ec389081a001c019845b98d631246e988f88713058c1c4439798d200cc003840d14ee592c409839714fe441c53d845b14a90e5e0b1839688b70d6445895a50c8a4f0a228c35d0d2e1c42221ccd70232203a21dc7c12add1036b0a840d000e00cc21d8a771502592c1ac8733103a1a4c34c87c114fa290cb278a2f25b207e221dcbdf14ee2a042818e5a881b001c2068388887307c4012440d82c629521f3ca7f0fc628ba1c4c31f000e58541c44397863e001c6348389ac96204488189cb0c222a0218fc033000e29da187c11922450c2619b837e83b321ac8f691f70cf637c426681d8860f0114af241f5993647dc36586c48187473c3138cc319360de40a386ef0cb6198c8fb833303ea02640614303868a529a16ac26901490a7608c811715f50a36435944d1c061334674421390d645348fb81350ada106a05fc347289a133405f420782321a6489141f9869619f45d882e704d616eca6041018ce6568206ac349028e0dc4173826b27d254341519235245a0a3410988ec817f21ac70185f922ad001e08080bf01aa001c277803303f20ce422e934d239e186414e85030a5220743e08d492626081c52584430bc626d214eca470a0a5a5c6ff41f989de281428184431bfe1cf4408881d137e1e843e0934d193627ec3478353023244dc98940bf817e03540038101006607e416a84ef0a0614a440e87c1053a0f9c27785030a52204c3f9881d0f820a746a4833926260c0c00c83f5061e0c443f58459150d0c0e4358cc3239e326c5118a130c561ac420d8175056e116c508429d89de140c2948811220658d440e87c1102a1cdc3ab88130fba1f844df8a0b07ea0c0c4fb8cc31412251c069894d021a04f40a0829d0c32235c6d7429d8056110c1fa8503053a10e403083c101061d0439f91550e9e03240498b1f10190c0e281852910260c7c18483070fd6116450141f989de281419c8505088600640fc962906aa0d4c12e8a1d148e03a4548420799864d3450941f9939e14245ec40bf81aa001cafc810109de00cc22e80bf0a0614a4409881d220e1f0498981f9070e2e2441d820721660974506420781d20e5c55140e98a42034c317895701d225320fcd5f909de1dea05fc505017e37fa074c24528b645ca06ac0330202001c1be80e903f213bc29183890a0614a440e87c101aa081c0b48379269a379436d90ee840f13bc28185291022440cb1a881d0f82204c3f9834d06aa3974b27830304ae43ac1038379269a1b6c5144207939a270c4e2820713790c0e881963513a60de436d8a3681ab13bc0198101000e03a41c485030a5220743e088110f420df40fc83030876251c22e814706f203542438a2313ba10342288a12881b0d3420640d588ba051c0198101000e03a41be81f907120c0c1a684a303d623ec06a80d3059f0de4497894c81ab051c1a688fb03d614841bc8d4f04e2477c6e391310432011c4a580d5059d128e27785030a52204c3f98a111446116e22d8a1a88a30d4c5b79312887700cc080800701d20df40fc8389060613bc281852910221e8437782d5028e10ec5508a21136e44741338a4b06a64e1a21dc4ef0a0614a440987f3154228dc22d8a86860713bc28185291022440cb1a8817106610ec0a38379088643b427785030a5220743e083552c9e28dc27785030a5220743e08e5d06aa20443d0834d154227bcaee8303270e1034525443b888625fc4e9438986fa07e429783890876114450e848786f2051c377871c881b09ac91a840c88a3141450e8dff1022207488187e10f822a444a389cf13d633144c78a46887725fc548438987120d541a98357139e291c50e80d3001d0e266f695dc83f3))) (q (ReplayFast.packedGroup 6 0x16ec4f6428d85f20414ab68d131a2e29241a98269065a287c6618f4b050e1ee4ab78a9e850f0cf43cb942b0e5908ce0988fb0827b31d45998c8b188203fc08a89110eb204f2055c09904660d1caa995ad0996281c0558a34841329e42208a6a815713240bd955d051a0d1c1b3838f2cb6058cad486ed2ada0cf454f89d1150a29e454d866f050e1e543cd879d22061e043ef80ab089e3fdc05d8403080a0af40f18208899708cc1a395532b5a281c51a84c9020a0dfc1268a1e89930d1caa989ec8467296c1198a06874f13f42ff913509961c0a1bfd56d17e108ce51a8233020a55b44f6825902f63e447a042338466296a15bc36506fd08ce97382b7035a08cc0b488bb0c3235a21bfd10321fa02aca8380bb021a516c96387f8856f08cc52d835925ce0e0c3db90fd056e4a145c542b79276287a119c099153e21ac0b48c9b0b62106a04cca990132058c1bf40fd8c36187c5f640f99f223f5a04cca0713a205a415b880f06d24ebc04c80f92b3203f41198c3f26361d9443293bc856f03e40b483470132203c1b482b70aae56b408289ed146a55b4ae642b7953e2a6c119cba9149103e60b48d6d01f103f604c8a9e81f305a404c80fd146a2a7caa4834701f103f604c816901fa0d1c1d384fd0e0e554c9bc864f0c76186c406817b1ff903f64d58bec8133281c4e8809906fe0db407e82330a3a50d43f2871f0c321abc1d3854711160adc17785db14f229244f684450a26096c32694f923910e9e388887684670dfc1b6809904664ebc54d423381fa1b241ee40fd813235b41bf4099940e08cc27e809901fa0e9c6008af317f22284b52864f1832201c333854f0ec2307439b88da874f05a44e884fd0fca14044508a49151e203c4d086970a9e2a6a1bfc09914b508ce503809913a228d407e8a5b14f229241b687110a262684347839f0e3e18c4266943d2b9e5a9207eca350132296c1a3955301f356b4ae489ec818344fc49040a78a2603aa04cca99140e4b9c42493590182026497383a714f2029c062c34b2529029e2a78a49153628d498987b90f2e029a060c09925ce03045e296670f6e097454f8a1f09922922060d35901322f1412e92e706fe1edc3de87bb0f0620cc3ab8bc504ba22cc50f8a4910e6187c05d80c1018a08cc4a6810d117a2a1409e814101fa03e43a640a792222a1204cd2e726b20e9c53c8099014e2122102c0d3035a327cae188bb03e6450a053c371028e14846f480a7069609ac90182050c0a1f0c32f86e70c66170a102c4fd2c5e3c5434086330cbd029e12e83870f761d5c069894d021a28d4ab6813c81330264973883a81334d6429083a714f24b9c053885706961bb427e8521028e3c0c71084e9013204a408f84648133388427e894d013203742f98422814f4d3412e88b3143e28d454d835503ca35243db87b90f761e0c3bf87570e6e21cc06080bb018a2534086813d01f603dc3928749014e081413f86d090f305ec55e4877963626ac5ed464f8c9e2bca41dca9f0a2220ea439cdd7143d215e945888090934af454f483b953e264c50f482f905e17cc3028f0d0e1219e443c482f89fa58bc6cb8f150d0218cc424482d82a6440c3db9666901f26ac50f480d93562d322a7c377226a20342a78319101e151c6ae8062901f19d48d5480d8a9218cc6f74807aba22fe23e1c5f30c0a106a327c9ab1771131e3028f14879f1edc26395e8874f2a6450387c3079e0e9c4e8852104ba178c19c887314921edc3de87a11066111481f864f143e186406991a3129a1a3c70688ba874f2a6450383cf04ba178c1c387bd10662744222903f0c9e0c5450f8619074e27b23e1c7c3153d1afe35f871e8ff30dbc4a247dda5060b8229dc32104df0ca41378d7687bb27445248a9b150a1eb4547422187ba25c209ac86b044204d435b853a8f8b177c12f8d1e8f8721ec503825d105d02561a681eb043244c41bb86ef01ae063c04a86330c62267c26a855c8e23287c3888a068ef70ddc6ef84cd10a61c7c3188df08ee307ac1bb834d001e03740688d1922623f046a78dc70a8e06dc7e9474f84be095c5a6473d87461104858473387ea186c4c3471d8a165142355c34b0d551c4622285131fc91c2e28a81450dd62edc67746cb8692230a362c7c119fd1a8e3b38cfe8ccb106c66843cb8cf205d21e4c3cb07910b467b382d0865b0d54134832d1a91087e1bc91cf1936051ca46899f043e23ca13ad4992a2d08f60f581af047a09d40ae4663869a181c2b6870a8cb30d343038d4a87970f2c29545f983d60dbc71e452b8b2e45d412244bd80120362243d033206e1014761431f8ae20aa2187c6a51149030e64d80c30d85061e189868f1a1208da05fc6a705d61a341b6862f2ad20c6440340078bf2050c1cb80bf0712001c18f8503030e533c64d84eb0d1e592c40887fb061d061e295831f0a0617e4297839702860e24003803314fa29541a984bd090e28040c3825d049e006453d8cc32c3d121e365848714f6095c50c44bd8d2e046428190eb1a461edc25e91148bf34b44297c16302860e24b0a80bf000e00cc2918131148614bc22d8fc928a612ca297d66916310e5e18f8c69072e001c2958a7f2c9620743e08007135e2952295c007017e290a1cbc16318d2001c05f8396861f290c1878a74828702fc1c480070066050c0b18c9b0d1e) (q (ReplayFast.packedGroup 6 0x8a0a7c145022a2d1c0a78229044e1e8a0fdc0b50c0632541a741f586ae2aba0ddc361277106ce19f86e904f5064613481a11b020474a70415586324b32038c0712322046a089c879159d03f600584bc819f022c0438024813302645a28099069a1bb408981fb028e033c0f5892101a60dd46b18df71196090406b80b102ba16640d780771b8e252c13a84cd2c5d033e0fd816301fa02640fd8113019e4b6433881b31492064450f89ed03424d04805941f285d03f60d98099022607ec0678671249e06ec96c8a490322287c6e789ec819f06cc04c81fb02260d34376948d01fa18040fa91f723da526426784cd03b2033c17e937d02aa087c1188323043a02b40bb80f302ba032c07086571a0a16342e34231828e248c10981ed02ed087e36084b305ae30e4849921f187d084e07980cb02c105569a491d30432086c1918212819f07646c781ed02aa033a0ecc0b11b85033e0f68371099a133c2aa9005019e05820aac3712692086c058855503b103f60d981fb01fa0bf40aa8a49070a0b5c80d851f22c6510c0dd8dcd00ee129c0048e8501da221a0aac1130132087c0fd40fd836606440898099291a07ec0a3834d0dda09ac1b8923502aa03f433c823d16d252ac09480df05b60a6ca2240fd83f60264089948d04d6051c1a68371246a05543768d8f03da06cc0c887050e0e083426784cd20820aa44f6823105920b2c673948f1f4241c482b84a720da03f423f8c7c84630dc4a4b8ce3007e08c216bc6c118fe12cc84941d984d60a6c081932903b20b5a1c2d20f149108c62aa8e4e836702640898183036619f417991a9070906ce04c8113030607ec0a3834d291a06cc30091f7175632ec33c92350b4a018a0d9c113013207ec10f81b31492287c54d8a5b15322a7c96a82570c7906ce0a3834d0dda09ac1b88d8f05ca48d469881710366229c94792b8842703740b041fb822602641a686ed02d207ec0f58d6706d20e920fdc09902d2084c08983b504624b645d888cf0d520bc49a2821502622c047d18eb51f3207ec2028fa68463044c1098169046202641da8a4913a22a6c28991c90ec21e9408a8a9f0d2a483c15c423181320ed4a46836d04624f9a1dac34d03060bbc1c7966f272e0c8c33c91271b8e03842c993ea870b449c1798565070a34c2124c59500c5084e251811283f731b45ed825516d9076600a92da832306443a78beb04a62dfa0c8cbcb18ba09545ae413389aa137435f8d8882270764099809902c606441b485572b521dec54f8a49022629e454c89d113da144c98d955d0c361d8c64187391319064604c81d9032207ec5fc8c1d15e62ea4610858118321eb460741fb83f6064420541fb8322076404c8581153629244e88e0b151d064604c813303b21dc41b481eb001e034445a834d0bf22a7c6a78191036e4d844e841d9813204cc10995a9020a058c0fd81d9049204c45808f3f2ada10045dc8bf915e6244c61042138266084c1da8a350132113c0b1840b88162a7a227d14d099a0d34300901923ee30bc445836d08cd102e3268a48842702641a68213076a18048fb9019267e18fc39343b58266058c0fd423d95362a6450f8a9f267a2a3a109c0990266058c10981fb94f22a6450f89b113a104ce52d809902660ed40b4911f12da011c0fd81eb069a051c49080d306ea358c314824120de08f432c87d2876b28d404c813308161dec1da8a492aae07ac0b480d306ea09040cf8375066e2a641c1893d0f6e134487e9520881704cc1da82f9081629240b4809903d624840698375227e216c120909f10ce31fa205c133076a292451a813306ee02640f5816901a62534120810d07bb067c49e43b58132220c007413581ba0872099ca35013204d409985b9076a04148fb956d14f22a1453583a31ed61b847ab413394b604cc51a8a1f06b224acb274133826a2a7c0998098826b296c53c8a1f146a0d54b278a990f7a20cc9e240ab8d264e449dd4099813204d405581f986964a1a09aca070156026409a840b03f1081e286820683f304d40fc816914b6026409a80ab150a0f745d8844f115e2a3a227c50d0d32046489188030ffe1f043d488611a924c4438b8a1f033e1c020fcc099015607e452443dd813204d405585ed153d04d654d80ab026a058c1ee95b513a229e45428d6d14921a5408a83650a2a1baca838cdf0ec21d9c39b8c9108d61b321eec0ab01320f741108a9e87bb02ac09a8d6d02c60f7209ac44f14b5030e09a80c2889f2a6c22784cb06b20ce4264444f8996113c0b444cb815605a404c84cb01862a7a268c10d023252b464040c38696473c110862b0185132e0558099026a2a7a264c3830f6e43f452486950a224ffa227c93b143e034ca558a9b06b20ce41c187b721fa4eec547437f86ca1a4c658428d89fa17fc3818675250e0c5c89a886b05a6529403142878c324baa09ecee10cd102ae5038a35013202ac1468163089e04f42648105153e132c1af86eb2ada09a4ada834713a2287c08a95072ab61d7cad689ed050e0dfa264c105068e13441b695810f164dec5938131146a55b49078f36827b113c04c828d0156058c264813d146a19364e889391535132eada8c9d0ebe4c6c4e8413d827a3082264c1631c0a0f72227c0ab14910a365038a3514b602640558169051a113c2dd82f6889f0414ab68f4b04b2) (ReplayFast.packedGroup 6 0x4cc23c8131022e11e429184b31f910ed65818443167104ce00381332cb611dc6b68397ac9620443fd84790a4612cc0988fc902320e5c57f413389fe04cc278964b102a1cdc4e689d50cd61b421cbc50308b227541da89c48267001c1cb89d701430db4377834309fa04cca1e80a10f860e7a1cbc4790a4612cc00385030262180423b8b3b164a2c1cb258459072d180627e8b45287a3f242ed811916060f9c56445eda7361b922ebc7b7128d132e26593ae837f032c1c281bf0bae030c1c489cf0947128c88245d78196030c0df85d715220e944e784a31e89175e06180cb037e16664e78a91135628122c0d37b2015155e4ec89bf13ae27544e68b61138913462128aa4837f0e140df84d1019508eeb03823a89a3155c063836109a252ea2b2c44b1545155e019851d0fca0d84b0390fe8a8b09343c444858c4a187c59c4451890a274a0dfc3850196030c0df803304621e2c22845278cae14462d08172837f0e1406580c3037d111e0b98c6e837f06fc22385108a3f0d044b789cc8a2306fc019965b08a311dc2828529102243f494289d8888f00ccb2d847706da4aec28e82ef26f646e438f90470d1e17ec2d785710ade1084070845115822c5422388dc88a31b3c342884485df0d0c22841bf93a6144428f803308ee26fc4eb80b5089606fc87889bd10260bbc96191072d563f3a28fc51113a620c44eb4511806613f445084ff93a614144ec89cd089613b486242af952a5a5454b4237855e08da268c4ed084a2a32265c323062e4eaa1c8d48707221cd4264c6270b5a018a25ec4ed1399128e2788a94890b26fc2be89d688ef13c42768b2488d713b45434467a38e112ca32446189da286a1b5c459022e13b428481450896149c3ae881110260c4488187fb0fd60dac69c4389acb6001a163c51d2835032e50880c301960e14297823128a6270451284f10a1214a4163881105e20d9c5c642c7938228944ba8a128197030c1c28a231382032c163836704d60b8c2848a1b144e37ec5eb42c794262ea451340cb8a5e270429182c70a120e24b348a251426032c18091ff2bee22dc50e42c7868613f45a288a123660b1c2598fc9022e04545e187c30e1d114617794a687bf045c228438989e213b45f2438581864b4216bc44b144106364fb825d1441032e1c28a228187058c06580c31429032e0b180cb018628aa0c5c89d1df236ba065c2d70186062c0658389000d032e0038163069e032c0c682611dfe141429488110ff6297c52b8a3f07be29621f3c44b0c3e0944ac7418b8316058c77f8a5d13fa112c30f90f104a238b20c5c3e70316058c53089fd14be2fbc52b43e782c61184530816304c2297441889fc87bf11641dac1190d2e12121cbc1190d2e445440840a18142175c23b436b88662f4a16bc0c302c6298c52b84ed0a89050e1b188c527762a8206ac36b275d030e0618a1101aa030c4c58a3681ab03541aa80c302861414146802314750a3664d84fd051a245c32d8ce90d1103560618a3d06aa28c43129642818b02d4301961d069d030e06180d5000e0b5c06282d7144e286c27689a306720ed44fb42d7944a0cec16b8a1d0a060e164b78a1a85af0b5c512833b09e20e14509813986a6141400c40d5800e030c5118139143a140c06a826114420f7c512822711e2284c40983e7220e15f44fb40d5827228742818a2706b2035209cc90716ce289c2838a1306a6035611880231449030e06a80070272031406141d988962a1a061c1390186326c3478355071243a4afc81d92c0e485468f8a030bc22a1a1c4c0b506920b6e64d91cf0b2a3b2a061c1390d92030c1cb835502721b2406185050a420de41be802305b6180c1a780b52586063417e952513e62ab452742db8a0a0d54afc9607003104e61c482db168a14141aa8139141e2a3419c84ed003104e609c84ed081b24ec50142db85b60d54282802313162a8a16dc2db081a0d24b4893ab03de05de2c6863e81ab05dc06a43df86960de433e86db07bd05de00380c502ed11860c5834b0cfa0f7e38291cf252a22220c5c5ed018505de1cb818b069205dc1bc86ef028e0f7c8e78c9b0b2a2dcc64d91cf0b2a02d41be83850d5e209c30492c305fa29349f789f087bf0f7c205c3550815113e4ae8cc68817141401143df87ce2a8c527825721d61efc3fb8395ac0e43c20c5c17706aa57e4b0390e903150766b0395f906aa062c1278257176905de1ca839704c20d3c0c680cb154e2a4c1138a4c81970d249d581ed0c06076497e80b51bce3c841a7852106f21c243fe848f02ee032c1ef8976872b09841aa95f9154e282c2788505049e47021c2c3792956400c1ca86b90252393c172884a81ab0e1406a43b589fa182c8ac4385870a0e965a28006870b0e14003823115510e161c2893b14150e16118800681ab0b6c1aa8385000e2aac55484f1074a2a5cb2582271026035452843a5955613c45b38a51135e1efc6ac87f70bb60e948788aa4874b521c05a83492756379c0f781ed112e018cb4885970a3e0d2410e81d9064605de3fe8177094e11840654385870a13c409cc35502710e16283928510ca1fdc5eb8a8a85b70d54afc82db141a13fc50742db86aa093c49d8aab09e2062a16bca252d2a289a13dc4f1147509d63498caa847b13b454440d592b20352118c4fd299d089e281821f86a6)))) (q (q (ReplayFast.packedGroup 6 0x2bc04e426f81a209ba020c0d10081131e54a8d81149d12c6b03823b2cd259144fd44ad96fa2afc5bb8b8306fe2e0223dc4ed03b110ae88384508767204c650424b96722c0ca358b34846318cc35a890883a714fc2a084c682b331bc31a40c1958a12b455f4041a71609140dc8330807f177c2074033800e00cc06085bb018209e405080d3194600cc1ba8159046200fc17386df26d20ca418d81d30122493c12582a8807f00fc048924f2c16527201fc0b3008200fca8282a7120617ec33b8d76846300cc2dc80c082b3030413c80a101a6328c0198cc30a46038c05981430b7212c41e4823105ce4be4b418a6905120562118c279014200cc06085b901a6038c0598ca306ea0ecc11889210b5a19541dd863f08550ece13c80a1018200cc33f8677044a149a118c329063646a431e94c119fa10aa0accb5908862daa092c4cf27b103060608c9b2ce200ca060c279014200cc060826b046256440ac8124846300cc29182790142051c060868b05ce2d9c29b8231076a0ecc25885c50cfe33aa1d9c0d305ce051c29b83b308f60fc484a447b81a6038c14480b3015e1b5c2aa88748767384c67b80e28497038460b41f38dba0a9a060c0c100661b8c13c80a109fe0bcc118824b076a07cc26d828988f6419a0f9c0d306ea22ec120858d03e618d2125c375028e0a241498cfd0ae2384c901860f0841074e02095fe818309e405084ff04f2028412580330a4616fc2d4865909620ecc37286c709c6074c8d480c089c744fc45d43b38a4600cc2df84b10b6a09e405080d3038a08c41ff83750cee0ecc326859709b6074c32f91110ee6419c7fd90dd09c642da32fc0b315bd196613c80a101a60dd4a5681270242050c3348ade8287034c1ba94ad024e04843fe86690285193612282410b1a0cc2315c8871d09092e13c80a109fe00cc118827901420dd4069862b0cb20584a5684cd0c9a092c194831b0c9d196632f8ccf23a6196232fc0d306ea049c090866902861ff4a68832906365432315c0330dba4252125c24b0c560704004924f0cb34be4153464fac324632326c58d13224dfc78086350dca0fac637463fa3a63b1231ed50d2a2118ae2d3937f0b26092a23ec03101c510ae8038160806700cc003438586ea051c0f58d6f06921f5406d418ba0be0626a798f1682fb148c25990e2824b06242d540338066140c23c818b03f2581c29488150eae204487e85230966434470c8e1504f202840698f31070a330c092868f212a0b2c122861916ea10ac38e8a8c824b00cc13c80a101a60dd4315810d023e0494334817c870b062c0fc82790142034c661803308f21b0428185230966581c7988e151c32434487185291022064c1c2842b22d21fbc03c847d1f9118ae23c8e4f253218aa23dc47b1d4510e60209350855f10e4a68418b84f20284069827901420abc0198479031625342cb85ab0d8218ae23c8523096618f22d5c2e52a850b3e2d585b700c5062e01984790a4612cc315818b032506260d68c9f024a0b9408f81f103120092157c2790142034c31f894d1936058c93e82790142473c318803308f20b3c31986ef136e0dd48b982410636544449a82af000d18fe13c80a101a618aa31ecfc9218e11fc87142af89fe0dd40a3852309660abc70d826b024a047c6ad866903e2038c2aa9505182e00fc1d982a88c5700cc23c82790142148c259862a855f0bf4157462b88f2165c0c942cf865209ac16746019a7e076429645ed8082038a0c4c1892a16240a1dac9f313de237c4ed42af999e54440dfc329125d02a67dc80a88067058c01940a9ac0e02a20b8c3431b7d02a64fa88eb13e100ce0038279014200cc06980a902e2330c1578a5882e30d2ca5c86810cf208946ae82450b2605c2054c0d306ea52b4a558127024219a40a180e30ffa0224020803f05fa240ca684033837e02a4019827901420ed42f6859781a60dd494c88bb048244fc89e8597066117b6069819289ff034c1ba814703d60d2406d80b51bee232a1dac1bf0066148c25943b3921653b2019c2790142034c1ba8033295a52ac09381210cd2050c3fe83b30769132e3a981aa876709e405080330cd2126c2918adf0765126e0f583491a410ece33484b90762536c21040a984f20284069894d19360f4405481939e62431c21790d0815309e405085230966034c4a68c9b07a2473c3188375044600cc384812702420ffc2af866902861ff401383b30326326c4a68497029a126c7988ee9216e3fec030809301921d448aa874b0752347405489190ee506fe00381bf069609e405080d30a4613f48ac8707096617cc7988171070a43420c5c079031506fe13c80a106ea034c01994ad0242049c33481430ffa52ac0df83b595be0bf484a4385886210bc86f8597218d06fe1ba80d3006652b409081270cd2050c3fe85230972022c07141bba186066e0cd8f2c828707c492341338d4606ea050c1bf070a032c06180a10266050c3ad84ed09e2001c050823128a631ec9db8c3682670e1406180cb037e02840998143868655a2099c007070a030c06581bf014208c41788133076a050c26584f12c96204c88384790262148c8dd8ac9161259149a786670d1e17b21dacb0708862cf20a1c3b508ee18744ec4133a8a60286003813306c232d43ad876510ca13fc27696072cb602840a18a8c89ff) (q (ReplayFast.packedGroup 6 0x45cb11440d934e27321e2c9d50c222aa21b8c4ad0a0614a440e87c1134e55bc4e342e382c602dc27885030a5220743e0881121fa1f8c19f8007065a0b8c148837114c6283c43685bb13e90dc605b84f10a0614a440e87c10c9655bc52b42e386e2298c171964e86e355bc9428a14865b297c4d18aa8856b284c4fd88ff13c102de23c80b704ea09e400382b513ae051408b8fd914c20cb429380bf03f628940988a4f098e28341b08d450a3d0cb605b827506e22a9a15ac163016e09d413c8503000e29847ca82b5144a0f141aa8aa700324d3426084c303f6293c1968a0c856b148431780e912ae22ec15a8a4e878b02dc13a837188762a2a13ac0072cb60a3496840b7816e001c1b8827507122aac0b189d706ca581c8ff4371816e140c19b83711556581c4d14371800e2d141d382e3003213b4230840d151909d613c8a61168a16ec4fe810514ae19f42f389e2816f0f1405b837104ea12b65318fd913b10dc61b88aa9151a10ee2818bd709da12b21b8c00705220dc419e85030876297c52b8eff17ae12b633792a12b4110ee28183591c4608f400c40b7816e0f161c48aa7155652dc0b189d6816f02dc5308aa71c462aaa05bc523016e05a213ac275296e3f6452f4275938e388c4ea40b78a0602dc531833705c60064109c4ed151902de13c8479000e110c109827506e202dc1e28a3e84eb0d8c13a843b1276297a21dc4ed1c46295a13ac5030a5209d440e843b14bd0dc625689fc842712c450a40b786e213f42ff80b5016e21a49288423065207b426f8555020a084a0fdc5bb03f50a46069837501b607ac05a834f0d32354c31682910481121624285d915c51ad657c8e7515dd1aa62de81fa8d4705dcb4846998c060d3c33e80b525fd12fe52e90f51e8a187c25f859a8d1713c46ab90f0812b1bbc1bb849b01ae025456985db0c0e14ec02991188d0b0dbca24459b8a2632e2176c2ed0b351a0601e9504851b07e4146467d83f6572a080c4f50201155e1ab8556893702c424d45f9829217e233ac53f1bf9028613c80a08ce313b439d465f86b62d1a32cc4cd1f89194627a8e2a8c9b052472340178de2005a2adc55b1fed16065588aeb0196068412685808c7f270c4e088ff137917662428ae8834f069c5608ae50c7e2c120decb070bb22b0c0de8ae68c7f06847ea463d8bd22e82318c33d02f6504a2eccaf902f62b0a2cdc3770d4e49e22cbcaf511be2be22abc36506c22f3a29bc44b1731149e3178ab70d3a149a28fc2692b3512ee88190fd097513fe0868c08896312c406544e38982130c19644b1943a388c51144ad9416388c507447b9e8a032a15ac68f033e0ad2215ca8d2242280a116c25b045a194220bca37277a28f20dec1a103790f16711826f14990ece2cd929a872f42240ff9036862b09744b242e386aa0d64513428b947a335c514426f99ae43cc6c3418da1d20632125c3310bb108ee2ed8053082d08c6219848283770c6c903417d9f12295a0b8c4f1154d0106377837701ae0d2405a8041065e23ea020c34903d602d4057849b043a3f0413780248067001c2918279014200cc0208169069207ac1b48d67016a0cbc47240418082001a060d3c3195652ec69995f6815306dc727407d86b2008a020c07d018202a402082790142142427885291026441c4088cd302e235f4171952f1552283ca5f8a8c82e3596c28484f10a52204c8839669148a12c43358a4c818302a4020965b04f202846698033018235f44ea803313b2141c28f89be818313c402082790142334c01985571ece0e5c4e740a981520104b2d80c11afa08ea060c0a90082596c13c80a101820b8c28496070a522044a978aaa818302a4020965b047502a6020965b0066275a020c0330a4605a413c80a119a6010203ec03325a101060038279014200cc2918041112205a2020c523006605a413c80a102e201f405485c9006609e4050813102e20da402093e71be60ebc38f96591322401a020c36906860e3c27e8707112a074c33c828b05360a6426b854701e601043348050815301f4360817d0a4612cc01981311f9209e4050836906860e3c0b890d10152581c125844b022e30ea054c5230966434401984fd0e0e074c14c80a92916418a054c52323e212b203ec279014205c42e4827901420da403e851d0e3e1a3c4179607046205c401980c126c656ec1d9842b0a1214a440a87370d9e0ed405481b9a0be3fdc0e68ea0818301f413c80a106d256e4318903b075e147438f868f105e581c0b880332b7626441d9842101c210ac2848529102a1cdc1da86cf11ba02a62258aa080fb09e405081710b9209e4050836906860e3c0b8803300fa14fc89e81d3075e38a4054928903824d8c9278d430f9257c2054c0a9048901f613c80a102e200cc03e948b037202a6b0380bb01be02a406084e3297506e6967824480fb09e4050836906860e3c0b880af00661bb48d984fd0e0e176c2f9867905160a6c14c805321f60ccc1e281bb287e033c02880dd0cd206e403e4051815e033c07180d100a200920ddc10d062a262411c81bb08f6092cafb84e386ca0d742258c428497112c12543158bb60c5406e864c862b0c5406f864c862b038c05d80c10a120544a2f876309da20cc4f481d9150e0c5450140c18a0a12f4294824b102243f4060844b1f7102be0f880cd07f2) (ReplayFast.packedGroup 6 0x125c84a41bd82be06f47ca822d05762a2c51283a106aa10fa116c15f037a07ec54a8f95257608b215dc007144a0d54aee844b25fa180c551422d941a2894527850506aa138c00c41fb837a057c7ca8279016e3f6455189d719360a0c069822d129a5774b1495bf06a6097412f8a4f057628320dec15f14c1069e968815f837a001c0b1815f016a01045a281fb05a6069c13d89c32cd228a2169c0b503d60d1410e85f7042e3f04020836d19c20b4c38f951f099a136420f41a782be06f400380b503d60d1410e85db168a058c0d382e305ae13c419f8f110df90b5e0de8163000e057c5a280b503f60cbc1a2836d0dde07ac199826705ae293c4eb852d2a8e2042171c2e3154507ee1b682b50c6615320afc00702c600cc0af87e50a3a07ec1da89c314660dac51843b5834e07ec0198a3683f7057c00384fd2d4a199c1a391b30bb61f9428e816303f60ed450289cf089614b4408881322061dfc3cb82952832291caa989ea876b001c0de854f09fa5a941ef84ed07ce205439b83b487cf069c30043df800e06f42a784fd2d4a199cb258813102a1fcc39b95a1076b2a2433386d083f7001c3f2851d037a153c0d38a91154210ec543415f8066057c3c581fb04f60f7c1da83e387ce0f8cb2543e78066237c5cb43df834e07ec0b1803302be1e2c6128af918360dac60a41fb82be07ec1ef84f10bba43c440991070afa280a1efc78b09622a520fdc1a715461774543415f806607ec0b181a702be12b429b83df06821ebc2848c2312de30421efc44b1849057e0fd803302be0f7c29683e39026441c2be89f887bf00cc1dac1a7146d057e0af81fb82c6069c0fd82d708960b8a16bc1a70ac908b622582d683f7058c0d3822d05c614140fd422d87be14740de8163034e0db45518a0d13ae2a9c284852d1022205c40a910310661cdc14a8a4f0d7208b41da82e91a210f7e0b183df06030c0454a43df82c614140d3852d05ae204c883845106d62a2c0fdc1fb2d1e282a17dc597158d0b5e55187e315410ad60f5834522960cbc7d741bd834e06f41a382b50186032c00380a1168a46cc2ed82d708ce28da16bcaf507ce2b1a15ac1bd056a0f8c00342b58a5e06f41a391b30c0a17cc3f2851d168a069c29082b505a620941cf42b5837a14bc27e96a50cce0d1c8d986050be6176c5a281a7056a0b5c4e083e7137d0b5e2338a2305ae27dc1ef852d1426204caa9877f0f2e50644ee42b5837a0d1c0d38a2113a62a84504836107be471c0638a4b0ec6554c40c878713de186470041bd834e02840de80c3019628dc4e188d9147506f60de82b505f61e2c50e8163034e1e2c54888d9139d0bee0b182b5034e0bec171430195262fdc4e742fb89e2112c0fd8a231e8a2752171c9d317ee2a820dec163056a13c4b2581a7056a13c417181bd1026441c2be82fb138227dcb348cb314250bee409910710221e840d3875b08a2338465989bd138a046416a42e394421d6c4e941bd837a0ad60d38aa3144a058c23389d683f73224a2041bd89e21f8c20641a782c6069c3c586750066001c05b852703f60b8c2dd95cb0d3a0e7c30c81bd01960ad45cb854516a506f650e8a0511fe27aa0d3c0330712058c0d38f67037a02dc51941bd8c5e51342808ab70d1e3d9c00380b70cae17ec2f78e03139e268452341a7834e09ec0de82b5800e0c0405b836d158e2bc495d85030b0106f688280ca834f02dc15a89cf000e0c041b692bb0a3a140c718871f05f619f40d3868f107e06f456a42b5800e0c0405b836d0a12128c95d851d0a061c7c33e868f13420ad2251c4a3143904ce0a281328b3305cc21145218b32287228fc06b025d140ea1a85b1208d13264cd856b0cad131e06f8850898318644a144b182c6275c1b58a8a895b112c57a43c593562e421cec0a1142a297c5318a2b000e2d144fe89ab138e4d3464d8a3f0d1e295c08c835b1bb64d7c8894301868a1aa49d580b50c060d3c5a581ef24a20e3c3e886a285c705cc171419186c20642171c4c90cad0ae607f8a56823b360408e8145066e25f4134865e851727f4515817b13c50a0e00380b701861804074c337102620743cb87c12c9e0e1c1858355031a289405a80e8844f182c97e40e98c16086c141912e817f02d4305834d226102de05b80bf044e13c40748033000e0a2c29380cb0eb6270a145c0b7017e140c11384f10a52204c88380e900660a2c8ff875b0602032c37e862f039d0a2e13a8b170d6a2bda113c0e904ea02dc0afc033147503a605b80bf0066270c51e89a709da28c205fc0b70a06001c061829101a600cc05f82750a42058c31780e9129a255c84e88bb021a1a3c0cf815f09e214a440887a1057228a20afcc072b1a2fea05fc0b70066058c5158503016e001c0618291006602fc1d38a3b09e214a440890fd01a628f44fc828b02be1c5412c89de817f058c05f80b7006628aa05fc0b7006628e400380b701860a440198a3d13f20e741ac9640816f0b8c05b833f09e209e400385030fc614a440888132206441c37e85db044e0f1432b862f081a02fc2dd81fb0cfa0ad48e4863f137d10364ea875b14450f16968822782c60b8c13080b709e2140c294881d0f821f8c1718a5f044e593c526835501d2288a171c0b709e2140c29488150eae204488187e30c960b8c1e285b90b7610344ec8a7313ea))) (q (ReplayFast.packedGroup 6 0x4e628386eb014204e4261815f06be09a4221817102f20dd406994ad021a3bfc19b956f29d224f43db8619033e53d43d541798142001c05f89bf138e0cf4410912113aa0e9c4e94171800e028405f8a59140a0cdc4108a9322420e9c548415f827213b45224139800e028405f850701d214a440e87c12ade28fc4fe835f28d60cf49e1832d0c360e9c52e4019818203a44ec8837003203a4555833f09e2014409c8a508033030402880e914a2276428288370142001c05f80e9141e0cf41a9815f0031030602880c102e2581c1b293c32cd21864527833f0c2a073c0bc4171800e13f405080c100a24b4c1b483472cb605c498e838e82e305c45d48481154105e6b3481718902292a060c051018203a45288975155503060508007017e14240748a51141e0a5408a833d220630244088a630a5a596c2258aa480a303040bc805102c606f44eb413b816a452a028c0a102f2030409d8507034e03040a6813b02f205c42838301014255241b28007020a581c294881121fa014433e93bd05c505c6050850702e2069e175952f1022581c2944171934e52dc0b84179818204ec28396070197084c29440c18142001c05f813b034e56a406081630a0e028425e89cd137e275429480ff067a19bc4098bd50f2e032c4de40c1834e0284ad480072cb60d1c0bc810509fa02fc09d9549281e076402884ed08d6280cae489e880a3048c1b280070142148c65595f701821a3c08681b50cd2014425c927483b328142008a912b9a27aa0d3c1790276141c05092d112c229641ac8a8321b629620bcc13b02f256a40d3816303f627520d3c9a7296e08f20bcc0b7000e028405f813b0a0e03a40bc86011022207487e87c12ade295c87a89fd14ba10ec19e93bd14be0c2c102828b0ce105e607483711dfe3f6425e413b827603a4546817914c6058c4ec95a90a122aa416b8bd682f3057c07480a1000e02fc507817915520e9c18a8aa482f303a40d3822d151904ee0748a8d0bba2aaa065c179102a1d5c40890fd05d211340d6810d02760782061c1eb06de353c11281eb06de353c8a081b7113e09f410c40a1843e032c05080c303b2141c141956f0f7e1fdc5eb8a1a8507032c50a41d98196076213ac61b1799084e40e87c12ade0ed2065c0a102c6032c05080c30a0e24945eb821314ad087e0b180a0834f03fc54640cb8142058c0af80e90142030c53183550a0a442a050c0cb1382032c05081a7138606f62ee89cc834f06f406580a1097a0d8c28389c3221618744e381a713a5084e3129050837b032c07489d8819706f410980cb0bba286a109c213037a11841b280cb0a1228948858cf1142a0e245104213837a07660748a26837b10941b0815f21fd069e1c489d682bf084c074c033034e03a40af8cc30185057e0d380e9016e076413a815f037a2be457888430a0a087c57541bd834e02dc0ec827502be14241ab802301d228ea0afc1a701d2057c5768c0717fe13c442181bc84eb03a4065828303b22be420582748507142413a8355004609d40ec80e9018e0a0ca30427583b203a40af8aed1792301a0ecc275034d06f6b348bf2834f00cc0d380e9146d069e0ec81bd01d2057c13d828d24660c140d390f111be20742c18b8e834f069c0de81d901d209ec146830505f6034ca5583e2860b03a418a8b9a85f709ec17d8a3b06ae4f6c4fc428d834e03a40ec827b037a0a340698a3b067643c440e87c1128e4c4c4ef8d5314510a3607481d9037a28ec34589c2850713b460a41d981d228dc0d381bd0896001c05f80e92c5209744fc41bd81d2057c51541a781d2030c06581a7014206f457a81d915f213c422741d981d2032c0d380a1018606f457a8257000e0d545a28ac7095a0ce428291c309da2bba0dec0a101d2032c0d383550a1206f40ec8023184907660ec81a6837b02840d380e901960e940de81d981d20c1406541bd90e22e620d3c0e90196030c0af80070142300c57681a7180e13c423d41a7968a0f12074c1bd01d209840d340e98506177454382830bba13c40d380e901a6253408681bd000e153c1bc836b066e0a340ec80b503d614148788b43048220742ed819f0f8244c449e89470632291417689e88507069c07480d3129a04340de80070a9e2a8cb038a8b21e203fc68540e986d60cdc07484f10bba286c54381d9073103a6141836b000e03a41ca8aa28507069c1b58007037a1bd448380e905061414494436b800e06f40af83df02be0dac4e38a5d076a06f4364815f0e1a241c1ce8a5886d7057c00381bd06d628541efc54f076b29842ee8a5686d7057c25f428dac0e0a342ee8a870fae280a146caa3062a2832142c2571b7506f6003836b037a0a141ef828d15410a161b5823d076a001c0de827907be0a1418a8a0a87bf0dac11e83b5066e14145ec89d4876b0dac0af8a5e86d7069c0de8279000e0a14003828d06d60ed40ec80ff045b19bc11684c51aaa1fcc41e8932876b0cdcaee852d2c520c2c40987971b7a280c12e8a8686d7057c1b58007051a057c87a436b8a5a295c16bc81505771cdc4994285851a0d3405a860b225e44c499f94690c7236bc32d86890af6086a116c4ed066e2f5c00c881306161e5c14241fb887627320dec1bd03f6177454441fb837a19b49bb9440837b2a9c13c815f03f62a540d381bd19364aec06982f9129a) (q (ReplayFast.packedGroup 6 0x2824176851928360c244fd8a0528ae27dc0c6813313f250241428a0c826704541c383cf2d3504061ab82c70d1e04045078133029e2812080c35705da0dfc502810113f2041419b80ff087e3dfc8d784a91ef60f6c4ff4101858e1a544fd837f140a1a3c17683572256283427d834b0e0e199c0808a0912f627dc37389db1fba251a080c2ed09f60d2c8ab810103f212a450089ff2c061cf2163c2ed06ae44ac50684fb0d9232c45028443141e14549da82c72851110e1ab8a0b140644ac506837d257627ec08a814f0d1e110c0808221092e27e408282f901fe3ce2221c2ed0886063460983350a263022221c2ed09f61b4c49f82c78cce336c4fc414fa57627ec1768357225628340b8814f031a081e2898db2829f4aec4fd822113f2144c980413385da32c43d6868f19a227ea074c101088627f417684ab095e28144ff8a03022e03a4b1a41019406110c4fe835705da040428b8133141644ac0e78a0c8267040422189fd06ae0bb449b84cf09d613ec50695f90dd204cc5078e27058e0e444fb89fb13f20454134814f2d3504ce17685170a2a36dc67780eb13f221344fd82e7261a1ab4a954101888627f41ab82ed140a143c08b963508b232c43af87610d1e1fcc88387ff089604cc507820713f60404a0489f9089b03fc8c74101941a57e427a81010df627e4333890c82670bb46ea891f12f227dc50081331419112e22189fd140a58d43af910705da282c1bf8b4f141e25e4506430985da1464a0d89fb06ba143cb1a91030f6e25a4506940913f22684184868f02e20632074d1b501d1110e0b382ec887713d4143443584f606943cc828a883b3eac7af81371d01103602a805b1e51102e03f898307b20f6c8534159a2f205621f3ca010bc229fa1f1cadb1596178459043df95a22c721e2ca091c5e29ea1e0c1371f010ed664d8163120e1a3c04c835f04f60b8c19d9215050d0cce1a4833316be34ac058831927f9054e2898152874f109416b439987b60e62054c36f0d7602a2003c0072ad9082600382088227001c0894099800e02621d2c00712010e7600386fe8733001c66a4395800e2c021c4c0072b690dc6003955686d7001c5c54363800e321a1afc00715390d1e0038454865b001c5244315800e2a3a185c00713a10c160038b308603001c56742fb800e2e92176c007140d0b8e0038a5a85af001c54f4295800e22ca146c00714f10a2e0038a34850f001c542427b800e2a6a13ac00713d909ce0038a1e847b001c5e541a5800e2a620c2c9d92c6a2a5a046c08d2af208f40d281db04e5023613a81ad04f6061404681e084f70dbc0d6823d2af20694116831905b248a413a85bf1aa6403c33080cd1d5e3c1213ac23d2af206941168345063207ac89381ad06de09d42c6900f03b217041dc82ed2b121b5c44c827a850714c4274427b9502295453f8a2f1b6e29d213ad579047a06940c2827383b2086a0d2d5790caa354c066823d043606141b7832f03d655e413a82251a9e0d1466481bd04e618a48938d531d6206b40ed85bd03ba55f4914935b0aaa00440b481a50a6614c42ac41a5ad0606947b242758bfa561a11ec0dd1aa5030e2ed85fd00a6030a116c1eb2b0a44c210fc00b0012126c06c4213813a033a102c22503f70cc412341d98ad64aba0e7c4fb0a6906f637886f300c5069ea95930c82bf05940d38be90b7e16cc0af8c8f0b7212bc0b3891d09d606f44ee81cf15ae2b9c5718add15b20d4c3e241cf944a28541ab8a210f8a28620decc8f0b722fa40d384af123a059c0de81cf03b2471c4d891030f6e2a8c52e833b04a654fa0ecc1fb03b2457a0fdd1c722061edc3b087a51866312c08a80a504a6208a0ecd1c722061edc5f38a54839f275c4e589d3106a271a0decc8f0b7e16e40d38167037a2b0c55a8abf106a2ae20dec9e7136227ba0d3c4af12f1057e0af817082f313ec35e417186ee4d720afcddd10a904ee2b88b8682730c5c97740e98a1611641e084828197258c0ff82011d7503060038a6a817f44ac53340b7a2fa1eda050c0a116f619b45a840a18cd619bc5ab407d8d42207a028c50d083900ce0039484804717842ef8ba28033189413a40078066001c050801901d228f4011827b00a202dc519807d1386058c1488961145648ccb4c8a2880fb006403e8a2b00a203a451e8885004609ec51d80b70142001c05f89f9018228e428385290d3659a440890d114521b8ca9740c186820d940a285070dd623dc9e1896f195657dca5d86151022188c3108691021e10d42f288090f621fba05fc0b511c501f600c8023147603a4b4a8a3c80a3006451b80510032008c13d80e911f228f2011c01901d228f400380a1017e27e40118a37016e0e9cb2d8a33147228ac1ac83392ac6577441087b7097628a44b089c28047006401180519456058c00c89c301d200642408a3c804700640508007017e27e407491211479006600c85070182014400380a10272008c0af835f02c6275c23b833f0c2a14a49e185db1026186409d91070cae1142011c0510182006409c850701423e5403e835f088605c4011837501a652b408680cb18ae53a4143893c8197014400c80c10272141c065402393ae008c4e34171952a008c52c407d8a0e293c03e8a3e827304e40b88163097905c60af835f000e596c9e181630c36274a0afc1631389) (ReplayFast.packedGroup 6 0x7d408e865f049e094c516918f04ce27fc4f280f506920b1a0d7c0c114e606bc142c165139106be37a911b29f9010637a911b029e272402094fd14e501060d787b9220e01045168d1514cd01060a789c9062629940208c7301d101060a789c900820a1450b41af862629940a789c91b0e331c0d78a2d0082285a189c35309ee553445c93db10b2095c4ff87c1142e361c01f8a2c835f34944ff419587ea166a0c7c6e907ea1fb46864157a10a41fc1ea908e81af0a2c196830b1c1609ea053d1e323e502760a2850d08b24fd40ab885f10c2357c3ff8230812b28dc0ca8c8d0ce631da01fc3490dde194c24d8377008207ac04a80d715a6090404e8313035e131403b894d0666059c01f8a61149e275c4f98aa314fe097c22281151f3500fe3298041012a0ddc24d86ef01ae2b4c0f582410692027418981af098a0ccc0b38077129a00fc4e589e714aa29ec521851304be36ca01fc653008202541bb849b0dde035c569916b03d609041a4809d06261314199816700ee2534116809f007e29742ef8053133e063c0ec8218807f00fc52580a713a500fe27b803f0f6a5532199c653034a126c377837701ae2b4c0f58241012a01041a4809d062601dc4a684c5035e45ac116809f051a0d7c13a832d061613dc2ef835d0fce103c47d87db04ce0454aa24313916a0cca186c16906160cb408a81e504e60c4c18681e306d20264aa2833d06be1e5413d866d0c610cf60f2827306d20cb408a81e703d20c4c18681e3052a05ec19e809906be55143ca86310502109c3d38765196a4c6c18a878b05ad109e07b80fb04d2045446382b30b12068c69441a1865a068413942fb86760d0417d441585160cdc171439f865a09ec9c282d6871f0d740a287ab03c6551a1c6c52b25690b060ef85c884734fc40f040a1814208e45c242bd8886116c61840c382ce030a0cac66d0cde31e2061c2d902c60c2c06182d709620654347871310be0ad688384e2835b096c08040c3818625ac0ca86a7035a12c404c8d6d082a3e4413a8101051609ec0bd8fe881870da40ca86b70d621bbc16080c30c5e0e346c484c8818702640ca82cb01861a9c0d68d6d059609d415e84270b920fc483141ad85d206b40ca8d6d06d20e3c4b583190636058c66c8c9f282a0f4406f859503c233cc2b8819d117e416c24b86ad044a0fcc36a40c3832a0da41a281eb1b82450406e80cd0b2a452c7e082b501864aba1cec955093e072c4a4419582ce02640ca835e871713ec04c42bd9f2208f611e9497038e0e2a11cc6f501422de43398b54832b059c0ca82bd156e0b5c6b6828b05d209d41b782eb04f60e7c080817b0cda0cfc37a8163061610d421d828d22ca17a41ce868310be1d7c30c8953047212f221dc17b0dea19f430b8ffe886b0a2c21d913a873f07ac0b1869909860c2a15ec19505d609ec6b6828b05d209d41b7843502c6040418581eb068a131445a82bd05ae4d8489d8feb22c90af60f5834506de131445a8d4f032a1bbc1cf82bd0a8e03747e0415782ae4fd2271cd15050d0b666b6828a832b059c0ca88fd1ada25ac7c881010516546c13a41959ada0dbc4b58167071e0c6416c81ad047e09d408081952a360a2a065c0cb29c5130e8b2913a832b130c0ca44c586de4f02261c6870bd912fe0bd8100897b3e447fe8f0708623fda25dc36f0fb9114e2b4817e85730ae4515440b94e2294c5338db714e50f7620589831d1e0f5474b43278b4a3eca16dd07521020f5c73e40178e0e455c00b8e3e847b114c805418d86720c9c1c140db8972036c13984b105b60d542f0816301b608f40c6843b1a3d0b6e080823d897208f406d84b106764594139828d04ae0d549ef423d82c60b8c11e828b069212c406d827304ae02d419d864121ee0b6c16b423d897612c20a3c2e519c9036e11e8101028e12e425880db0c320cec6b482d6847b12e40a3912105ad051e25e81470972034c4a6810d06ea0cb408081eb047a38441ee828a897b12e42588147065a10ec4c24147896212e40a3810108761f5a0a3c4b109721bbc0a3911d051612ee2c282868973058c17144b181320d7a256c5170956073a251c9cb2c6a29da240c9e313ba26f44bd89f488f7224c69a44779d4210bc720441b88360b621e7c33b079d029e19d80a688d7031c50a437982be548c452401986f2006463042a9855209ac17e446785fa359417f446187d6172216fc8bf05bd115608b8a5888a32c345888d2d1625113e83c9089080a3b42225c4892bdd110e22d8115163110f6150888f05f90fee2bc8914879f4e8c5f343798032187c5e7409d83da02b404e83fb0c190d8e52e8aa115220c163648379079e02641828eeb06c50f3e1bc83cf14962a844e986972c6a440ca8e87b708790f3e1bc8aa113a6463c1ab963522061d943db886527762a941b983cf0d5610fe51b80ff150d0f3e4b48aa286f305940d2436b8d260c261ac9276857755bc15d87ba85db13ec66d42c785e64fca0c6c18d05f6095c1b5423d929a0de4377814703d64464a6b912721c206fa0c6c25104ba08f20a7c165018104ce33584f52821040607489bf02ca0bb2074c2ed01d2059c4fe40e99406040450580e9141204cc5078515029e14944fc414f81d2282428a82ed281257e44c980eb13ee27ec1b788c905ce09ac4ed92630bad04ce0808a0b01d2))))) (q (q (q (ReplayFast.packedGroup 6 0x6b604c834d168a07042bc9495037e06b41de41bf87160d340df41c187160d3438341bf816a2dc2085c1670131030604c80c10dbe4f5a060c099281204145a2838b069a455c25693d70cf605e49e685a902ce06fc2c891cb0dba169c2c9816500820704a9880e1098e085c95c8131018240e408581971bd507061c08197207106fe9a38d2f135252540d6c165001600249f280e2832f10fc15c825f11a1063612287cf1445058611e8cdd20c1055e1f882c0828707742e44127880e4952090d17707f60ee2089d29925360902074c0c3024d000614586410f1607141b686ef01b602640a180c31aa20e5409881210382381c00a80e9068a0b4c8b59537000209dc95740e9838a036c0cb811302ae05ec0744157835a3e12089c1c502260c0412d8f848243190406d81430186071404c812106160cfc1c486e9065a0d74134810104b617841868f348243370416980dd0241050e3c581c506da036c093839502624dec139825503423e32093c68d11822f04999412183d60da41a2914b018608b47ed8e28823f185c46880a11ec5034e73d8fa5026e3d62067cdcb019e3af40ff8eda819f07f41008ff281973fe40b9404391ea086a019c2db28ba39e41ec9072800f0dd4069816501b606940b18033295652b4093812101960a44334814301c6047c56f838d2d0a010c34080410bf6001c91f8156800f0694a6b831b0652038c00394872a0608948ce8244800f0bdc0038f5b1eb210bc77640cb81a605940198375295a049ca5584b102420ed40b180cb02ba0b8c1b88101031a0a32065c0d301c6059406d81a5019616ec069816500660dd4a56810d295612c41da816329ae07ac067411f9b4e038c04582ae819705940b180d3006652ac1da84b106ea52b408680cb019e07ac26d8240819f01fc17d82e306e2462c1c140cb82ca058c069803329560ed42588375295a049c09080e302ba0bec1cf82e280db032c080403382c6059406981f100da00cc17f8f1f2082423c06780e31d0a54d413a81cd1fd9033e9b2842f210900ce0b280d3023e25340f880db034a16f402083c9006612dcaa181df2d0501b60b280d3023e25340f880db034a01b42d585bd006501b60b281f100da09d406d81a5070a384c07084b3051101b60b281f102c6034c08f894d013206fc06d81a5070a0dd40b084d9099a135c07188d526ca33dc067827500da0fbc20f82b705c501b694884b700da418a067d2c1019e12dc0c941f186ea034c08f81610a0225340b18165040a091c20a82d7062a0a2c0f8826f06121864196868f2b8645ac25e84bf04e9091e0b284b881030204020420586ea034c08f81610a02135c4a6816302ca036c0d28385034a081413384b0840b091c2dc8329063616ec2d085ad040a19dc8cf92c50c9d099e17d861903e30b8ca7482d6837f058c0b2826705fa0a12019c16500661b0425b90e2823f059406d81a5023e4e6c259411f823e010472996811dce4c820ddd6830081047e0b280db034a16e40b280db034a034c1ba81bb023e42548ce8e1103e215540678439047a16f413a41bb82ca026406d81a501a60dd40df8ccf23a60c4c1428f5d19363f1c0dd80068627058c0b280db034a16f417e42c780f23be215bd5f906be0a3416b810104ea45941ac85e904b24f72142c0332a11099e06d81a501a618bc64d894d22e60912110c44f1d9a100c7674207874601020d7d159020905d6267967882e3145c44d410b91a2042c0a7c11d1566046455d411d822e04545ad40c1857a3e647c38f3901823e3a085ce251e7903060e388d0817f059404c4007800e0a2a05bc3fd08ca0a0a054cefd013101060a789c9008229c406080b714e614640858a53017e02a453693cd01d251341278a168153010453880c10216294c0548a6f04ba095c4ff877b142d02de0a789c9008229c406080a914de50245168365017e06bc529811d148205c4536897b04ba593c50b80b713fd05c60a789c9008229c406080a914de4f3407482590b76279208ec04114e203040548a6f281228b40d78a53066e053ca7e89c8817f030408e814f1392010453880c1015229bca048a2d066e07d42568a688153030414280a914d205c4a5b8a72815303040b3817114e6053c4e480a914da02fc52983870f6e43f49fa40a9829e27240b88a730a2a010453880c1279a04041038a41035e294c19c8c09021a299c15d8a2d06960bb433c84e502ea02a44388a16840f05c45d48a72817f030408e817114e62ea4520820714da095c12e825f142e02fc4ff42078a2a010453880c1279a040419c8259049e526c4f28a17056e1eda0b8c0c1050a010453880c10216294c3648357040e28b419b964f1fb21edc53487a12576290417c8269022a231c6dc868f2b8a05c450b4207808229c4060810b14a60d2c4c08c1314ce290450b87ad14d208845368257040d06be0b380c080830304020811d82ce294a020c0410239069e286836a817f55ec4f24041818202fc53784ab0082290435681651392145c0d78a7306fa1bd449b840b099e13ac5168cef05ce21340d340bf835e29cc1ac80be835f03040208a4117d229bc0b289c906ae02fa08ec0c114d23bac1424041835e010453683530dea446c374814f023a02fc537411d939203046ea8a170a320474534893709561a942678f0b1cad047608a81452c6a) (q (ReplayFast.packedGroup 6 0x19b40a695470b39035600080a58616030c0524001868a030c0b1830b0532000406a8cd305e2069413988ad294e0b5a000c0c302c60c2c196828b000209cc07482d701f24c6c13a876510ca50e42dd81a481f30cb4185829926364f3c16a40e9800209cc14580c3065a338403c816304ea0c540c8830a800302641af80e905ae070c67081a5000209d2074c0c3065a001c185835d05320da4145826926361d843d282b3033e4d82061c09901d2030c13940e985b203e41af833f030e03a413d94fb050d061e0b183a7061505362ed85df043a02d414640f981f204041a2955281f30ba40b1830b06c20d7c07c81a50dd20e241b3834104a207940c3828b068609ac0a691030f06498c3d58cb505ae0c5435c84c12005061e0f281a504a20d7c2f0830b06c20e240d98785037505362f0877d109a249c94986f881f303e414f827a81f30d9c9d7828b1966040417580c304e616ec13a817b049a03e2052c361029a09ec196829917520b5c1b680c70a26471c3b187610f0e1e94052827505de0a2c06b89a128e20c52052c32d044606843ec818701490a7e04c835f02c60c2c0618273084a0b5c6be828b238e19b49ba876085330cb408a830a817b3a8410290c280d30e7405e8068852319240ec40438086108208fc105023d02860e380a0851f3a540f88e9e850b0f2c0b042838cca189c44942778b224a72137c00f1fb5085e00483ba841309ac1a4832f03d6126c97f836f0042085a0caccfd1d5600c43cf40ed81da0a9206ac345275e0c8c9d5816705e20c0c06a8cd30b720b5c1398625051a0c2c1398209032903b6076919e84db12a46d842678682040212dd2211239092632d824882730c8ca9e813884ab0d2410e424784a61942041c3d3010508d61e98346845b0f4c1d5422787a60ea210fc3d307850106224804084331104020421587b60102107c3d9008108161eb804083e30f540204113a2fe044a0f6c373083507660178398837f214c23d41bb84a208d20d8c65503b104ee2c9813a835b0e2c87d418d871615720c1c56f10710586176809882af059406d4143871658ba090d409013103e60e280f881a30c540b289ce80f30344255851d0a6a034418784ab0a3a1a942678e57093a01e4958815f01a31e2c171890706160d5c06884b10516593c15a87b8821703f400d810281a3241c068878b02d1034628e86a517d212ac48380d10cb214d2068c4ab0a3a33341c8945506420c5c18780d102be16342e2867f063d0346255945506420c5c17982a102be46840ee804100ea4cc43b940cd8dc6055a060c1ff0ac608a4131878f0f1a20a48868538816f0f8c1ef4097824a494421184a107ee3fc2048cff71cfa073481b408995a60912042c00d002a0242007c099012e2d149e686ed069a0e2c060800f01c214c48ab85f507e217240a18089010a085c482864d0969026e51084d113a5025e04c800f07160d345a285350a2e025c044808f008249ec0909680812f02649e680c1001e05944bc834d071614d428b91570c0e037c967948b0f9e09140c68a1b143a27041bf8a2680eb26e47d440178c92191c84b400f871606b40078663018202649e680170b22170403a946700f2493c74c8075001e005c1c581ad0cc602649e680c10b221704a3380791b26493c73880e32532042c4bc834d03ee455c38385cd042a4a3c1b186471d4e42ec8738ffd1f9a3afc8184075801e014e1c58dab0131005e0d6800f00230fcc0dd400f871602641a686ed0022038c29891570e0e176c2fa8607012e014c27491d52412018c2c9800f1dc201d2007c099279a00440b3838b069a455c071821501621c1c2ed80530a621bb404b84e901da030430391d50d1217d4031800f2412164c00b820f01360a84233816506c60584240409b84da0cac03ac4891779005e1678591096a3b845de400f8c0e0d34007853b087a16340d840118022026c03a80d1116a03340f581ad044e03041c5834d0162126c7e091310bea387c3834011802201d406888b5019a02640b381eb000e06b406080250bf202dc17c8017026212a424a80338066010200bc38b069a03747e08707002e55dc34440b780ea034406680250bf2004404d88b501320d340b38007035a089c060838b0dda2d8c05b864d07fa12d409884e908c60b3c17e843d054a0a64315414b9d063eb409b8f60816f01d40f580c101324f341a685410a9217d410c81830b85004604d807501a222d406681eb000e06b411380c101320e2c1a686ed020a087c5b18025002203b427483fd0ba224540df8218813714c404c4017869a0c84136801680cb121408b806480eb0e2c1a68707017e026c05b80d900ea006c1c581ad016e0264113834d0dda0374298832f22ae17d41fe84e923aa1194254814787ba010205bc0c107160d340a580ad03da085c4918707051e005a04dc0bf0036030404c93cd07160d343768323064a02dc056809b1f8214c438384e923aa119434484a9224e172205bc0bf003603f404c8167035a089c1928147016e0dea0a3c38b0cc602641a686ed0a32455c2fa882507fa1c6c2748709285902de0e0832503e219e404c93cd0716198c19281ad044e03043768103028e17242e184a90a9202da0f8c099071606b4331822701821bb4344933f0cba0ff4141401b8036005406c41bf89be0ff4079829f267d) (ReplayFast.packedGroup 6 0x29215ac4ab01490ace25480a4856312bc05242af8a320292154c53501490a7e29980a4843313e4052404180820862137c26f0bd50a6605288930b9e199214ad4ef0e350a3e29880a4851b54043e380bc8517029427c858d104a31bc31c4159814a13e42c68158850f2674052416582ca0292140cf5f04ff049c27742759616177c587406f80de3be2134c5c9007617020bbc1770cad093683280b101c5081675290d3041e43220d0c2530341012e0f0804b288d080e2ba89a884034d1410d8575255d070e08b8c52804b052401241a58b9200ec2e5416786ae20b20aec4f907de0fc429a80e109b21e7a026c1d7009902e643580b882af0b9ca97413d840238d2091c235257e089a06dc24d02ad035e20c813c80b3072c02c9355133102f601681cd0105019e322809880bf069474e403b8ae209a47fb803b0ade15ac2d885b70a7e071405e81e1256a434c858902920be430c02f81ff00ce1da4b57910d0386435205ec2690ade16dc0eb91750179026604c9044817b02f4858405f872e139a01dc15d03aa077c13485710ade15ac2d885b7038a3fdc01d805f02ae36d43b4910d0245017e06b816704d2077c2b7923d00be3da4743405f877e059c134856b0b6e14fc101805f01b604dc7bb405f84d2075406b923d0406059c2b881df0ade00ec7fb815d0ada16dc2da855f038a36d40ff876f0f96017c1d684b5092608142368c62840b3d1c79e82b11ef1080e0b3857104d2077c7fb815d0ad615b474d8e9f1c9607fc13f846d00be35ca06bc1df0ade16dc06b416782ce15c41348ff7038a05740ef856f007616dc2b581571b6a1da4886820282af055c855420382ba07540ef82690ade16c42db81c50247048c2db85b104d215bc0ae81d5038a080c80f82052041080e4cc81a523c6088c68d90c2834b069485641239d0e3a4473181230387346c11191e282cf16dc94f416383fe04020aec56f03be16dc1349059208a39bc04c923d1f3604dc94f8f4e8257080c71b412382463a4473192f51d39048e10281a51332408204cce6f040a413a02fc05f0ad609d42db820704d2434c2ef856d0ad6050c545405f84d215b42da805f01320e9486b405f8ae209a47fb82750b6e081c0ef856f0ad615b402f815702c6177c2f1812b020a048a095cc15001e2e52091c1c304fe0814725405f8ada017c13482750b6e081c0ea81df0ad616c42da853f050210242ef85e302464d6c06e8ee28247038c0b3810505f2048c0958287048a08ac77e8be4825704ac0ae8100850f150429f8e99092612ec668863685030efc0ef8e9b01b604dc0828f7684f70f047e5405f84d215ac2db805f03be595c0abd0bd040a3a6a02fc5b72cae16d40ab82f904ea10242f182ad0b6e07540ef82690ae207147fb84e70ed2443413d80dd00be081492c8e6280bf3c9c827805f204109ee71c82051db1055e13a82690b6e16d40ab82e90262059c25b83951f7909d62d885b7040e2a1a134c5b70b6209a413a8219843229ea13ac56f04d215ac2b885b70a7e09d421083ff038a0374070827b03b239dc0c38e5f1c8245d40608e6884f710840708e8f084203840c391812662493c7b781371f6d09d62b5856f084216dc29f80e1049a4604998924f04e63ed47b681371d1109ce10a8ea484a3192432182508003059c00042698b6e0102130c24d0c92190c82582151ce5094682581f120a9093612681f1041e3a22126d0a3042a3a4a11bcb0d022a30aa119cacd16524484597422188d6271a10ec4f50fad07ce15482fe83d3275c4388a2483cf580472741e5840604020e1cf7104fe43020ddce8520fe085484741b389ee29520d2c205042a42fa0d1cac12baa2b120d0c33b109d067e25783f283231b8c0f94187830e07c41078e8e830f3a5c10a90a682c7058c8608e9f040a42ba0bdc54b0a7e17ac4d94169a8d2490a01dcff72c8e00ec743416382c642941078e8c82c70854147414d857204146028f62824f113c093822081f70f1408085e307cd008e5308023174e178431e8a7a81f30ce408040f7939a03fc4e140e98ab6040206dd0cd217a58cc7df40d7a16e434410a8ea281ab434485b821503e23a8c1e690c681871334267921b09390296052800704e6030c16b862500020b8c04c835f067635a2061c0db034a098413d800105c6001c139835501320d7c8958286814b05a4000c0c3065a02641af80010202029413980070616035413d811501d2213406b40e986ba440c0a940d7a97e0a1a06ac0a504e60354669828a81ab0354061832d04d209e40528273000e0c2c1b4809906be000413381010dd209ec06b83150f660b5c7b381a5071e21344a040d5814a09cc003830b0a26030c1968269014a09cc003830b06ba0e241b4809906be000413381010dd20a5408a89a123920e3c3af87610eca1e5439687a510ca078c0f481e70566067c2c4824301aa186413a943705ea0b5c03c823281ab09a40bd863103460a0429e80fb01ee1cc2052c0c3065a02941458269000204041ad809906be1ba40b183890616565c3af91c6814b029413d93af02c60c2c1c4800102020794061832d06b602641af82670dd20db416b931b0ebe1d8c3968787018e189411b94bc814b1b240b180a48003058c061832d000209ec1a2809906be0c2c5d482d706da035413981eb007e0b4414581a504d2))) (q (ReplayFast.packedGroup 6 0x1bbc3208321062e0c9438c806f0566007c1f880ed01c6197414f84e9235a05c61ff80b5033207240a78fab1f1e3e647c380c11de101be09a82af0b5e0a0c2de85b905fa195c2d182eb02e20ef40378ed5024f03841268127057901be8b4806f249e01d209ac2af0b5e0a0c2de85b905fa168c176824905de326c19083170646042c07e801b296204d41328171253504d62de801f026a537a124c2ed0492059407e42498b46052435783b30cae16bc2a88997049216f41768265003e58240b2810a84cb0bac06f8ed4849b3e9c7d2842f1de1092e5308a2b14ae24b452c420789ee2a020f7c1730495070610d92ff2a6505a60f7825482bb164c80785c682b701940b481f902b9052632b85af1bf103de5308a551456565452f40f1862e0bba077c2850601022603281ce80fb046408b89c480cb1b8c15a82b12cae0994032816500fa0b7c0a3407d80ca0ad4158965704ca051c0a4816504ca0ad428f80e101e203bc16783f702b5019615881c1056a595c36b86dd029209940b28281059e108426f83f70ad6037c03e84db01ee04848cf851100c6183c2d4858d049a02141798089040e019484d40f7820a03da03ec2dd00fa254207bc2070456100408b80f6850303840e0c2b50562595c132814682930ac415a81488323070494680a88293595c13282b10292064406d42079f4e3e940f88fa283231b5c0a482b5040e0594140819105ba09820c8c2b104ca0ad40a381d109c20644200822a85031b5c1328280840f0ad416082b11506081c53b42c1822e059415889cd040e272a140d07d08fe41ca115cf5b1eae07c47ac414984ca0ac40a382b502ca04c415880df0612147c77d814901e203bc11581dd032108ae11582b10b760102115c29f051e077436e86d703ae056c84695c328f608ac508426582ca495c0c182650c5509ee2c6926081b7036c7dd4265856a22fc158932081db54340764251856e0acc15442278822580a04cc33f06c50126024809882ef10bc79240a19fc240cc83d80a1201903a61c58ce880bf007c0c38055803e164491e82690cae4d6c0718001053e12d4249805525fa31bc0599175288e017c17f82f90ff24aec0bb405f83c207240b480a9023d015600f859104d2195c9ad84b50926038c082829f000248f4315859104d2195c17f82f903b607540aa91570c2e3bcc193902b00264602024c04903e2085473640499cd6083c8214017803e190400b827700921924321831520d9012600f80170c820c5413485c90076164402f848f23420eecb39804901d1005e320801f00aa005c1609088802f060c02a8641003e0b0418a82690b22005c82981f1209101560c1801f0c820b0418a82690b2209448458645206d00e625a801f87e2007c15982b10072000402a836282472ca41828b3480ab015473b86491d410156082800100aa19247bd83e5032e430c0e2908f00b6076c0168ff680ab000415895b120be07141f5803b208241341328561080620ac805402d805a36d43b580bc807300e402a801f0562000408285bd05fe0fac1f281231eb641d4840802b0ac2016c13d82270f9a1d1c04180910cfa13ba13dc1051eb6049ca9a809111a1048e2de81050c8207647ab90730572016c09181272a6a23440e68fe0824700ac32082350fd21d1c041825909de1aa408040398c82007c1588001020a16f417f83eb1c8a39f401c8e7880ab0414320801f00aa390c7a781d907d63d3202ac641003e0ac42de83eb00aa048c0ec800105fe40da091d03300020bfa02ace6f1cd600e620185610072048a00fd06b020a0a0415982b10002059400f833d0b7a22fc17f841c803f01540008f812132065c00f834080ab0a0402a827b1d49015684c82b302ca04c415680dd00020a0415882ff05923a940e28f811e6640bc0158055014608a45a0433d867a0a0415885bd2a660bfcb3b811e867b0cf400782d500ce16f48358f8106830ae421f833f84ba040219ec00f05aa0e2c14082b105fe019cadb8f5f2cee2342140c2b107da023c070800108420bfc0828280861b384c67e842084ef081413b827321a509de10b830d26623ed413b81371ed90cce32b8268861b3a2410bc56f042e460a138c0f929d107b613881ec84c3098452340d5861a060c06a430d81aa0c3499180e283cf079c17e430d9d464c7c863820f21a106ae2c685cf10ba018c15782e305b24dc2088c56903fa0c32087d19d0db205c2064c0c9021e044426540c982da1cbc39587790ea206ac08a80c8865f100c060432d856e0b62194c17d14c10c7e07c8382862b16341344313917e01d2187c35d0002298c902875f2206441c3db954d1556003c08080f92cb9098608c8115139d036e7db81f11f85019e1c581ae80bf098402f80db04c2019a186c4051b3d0c2e10c841f09b20aa2184c16505bd092e031822504950c0e395877503550576af19280814b05740524301a2b602920cfc19f014906560ca80a485070a0c052426d84da029212dc25b01490bee33280a485ef2294052417582ea02920b8c17101490bd625680a485e70de4052415f82be02920e7c1cf014905e60bc80a485e3247405242efa6ba0292176cdd501490bae48f80a485d32fa405242e392f2029216dd66d01490b6666680a485af334405242d599f20292169d3cd01490b4691080a4859f1e7c05242b78a2e) (q (ReplayFast.packedGroup 6 0xf841f2830a80c7086403183f70b3102ee10c8063088e170a03dc0a107c2164405d8219038a031c0318c6f0ba6173c069807b19ce167c47740d3879a08f2063c3e507c215ac16d40bf8432018c304967e8177071405082190b220f842b8806307ee31bc01882ce8173097c1298a20814302842c8933123060f348ba81c501aa000403280b724863404927856b0ae223740e481e700bd02860e29657056e028493840b780ca4c52059c1df05fd02c6a4d87b721fa544c53d40a180ca0b62045c06505e101be2c8826880db150ca7f4067aa9a29f202ac0650b720352025c4b501a900e60f28ed703e23b72011d0d3219207c485c401380aa012c007928d0716004c8ab831b062e0c64054858d01de03a405f8023136606bc32e865b014200e406a81cf0b7a136424895b70226019c45f806d1da9019e03a80f301650156025800f251a0e2c009858d01de008c128805300ce468403792b300a901be8d0814701c209fc115404b801e4a341c5801322ae0c5c18c858d01de03a416a802305fe0be42de81df03b6075413b80d5234226cc25a805f0d663fdc170923d02c60122009c00f251a008c2c6826900de0b8c011800f251a004c025913f00760e2c4d9404b8b1a0b548cc814305fd004e007801319ee022a009c58d004609a402582b305c60adc1c586ed259e004c9a283f30c6a0f1c2ea87431dc251ec24c8d7f00e9004e058858d004609a402582b302ca0b8c00781e100264adc07140138566042403a9253002648ec936812c81630e2c2c6802304d2012c159816505c60adc007928d0dda050c0c6834b233217540f08ee1256e038c009830725ba04b403a404b801e4a34180858d004609a4007928d003e0594058851b0ae204ec7c8819d00960c4a058c00f251a16340118269003e022c0b282d5020a424403a9039117e0d0476a8f5b1c8a0f8414890768117003c946806d81c201b2011c02300ca035400085b90b7e04840c881050dbe3d940cb90408047022c011806501aa16e40588165016d02c6045928d00ca4372011c06501aa057c2dc80010116186401180fb0162145413840b1955603e410390690df9008e30c802314c2099c53181b30d05022e03280d50b72057c31d806501aa16340bc85b9011602c40d8800102be16fc30c800703d602e436c8175018e54dc18b833502260adc250810f021a090405d80d301e22ce46b48b0e81e3437407880f513961ccc4ec40f586b205bc2ef8b3c81a749a4069851302a1034e88187b72936298a063c065017216340bc80d50b72022c0f58007036200040af85bf0c320b9c87c9335108e043406380d324d22a041878a5081a7437406980f184ea2982069c9bd0d3e08bc4ec40c7954a49a44e940b980ca4252045c58d02f206c403280d50b72057c2df808b01c2163410d81c10a3605a431b402d851200b47fd40b381c2037c10940b180ca067c76a80b1040102861c580f122ad01160598001008a0abc2dc85a30b7a195417f82f70e4206fc18b80b90142180cae580a50392047a050c5b9055e02cc00085af0b7a0bfc2d180450caa0bdc39083170172185c0a681bf020a0594176811f01a60a7c06386af04fa049ca0e81c901420fa406f80f5021642042188f18821710b421b8f1a81eb40f478e9083202e3f9c12c910e818f0c5c15782830262031c03a80e10271034e15785bd008a195405985b900020bfc2d78283020a059412882a902620fc41f2814b1b1a10b406940b9871602e2059c1650b7a02ca076d1fb13ad031e15782831b3a206c91286c305ed02ce2d780450caa16e400082af05060bf4059804505da0bdc3908321062e168c1f8828522ba481c151810b08f902ce02280b30caa473a059c2af008a02cc2fe8283069217c415482eb05c6000417685b9024e031c8ae87090262168c2de8655132e0bf439082a3054a0d4401880f5249e042c8b4824d057a121c0768133026a571c08e823704a62f0a09ac9cd15ae2bec5598247160d04ce08c8115046e27348958b2c81db1d1460f8b2a818f031c02240b3808a02cc063c65505ed02ce15782a909d60bac1718001008a0bb42dc868f02ca049c05980ed026604044ea8a2314be0d5c658824f018e2a4c25292bb149904ce176804505d6059417185b90ae60004080813314c208840be8f7d02163cba099c13303d103b652b8a751516286c1c98100816702cc07641278406462469780fd01c503b64e682ed14ae286c4388100816703d4175857305da04040598ef501da093c0998a2481db298452a89c702fa051428990b508d2063a059ca5f13aa21c451140458166000402240b3855e073c037c301003d011609a8165055e16bc14185bd0b720bf432b85a302920bb49be806f011610e491d80e3039202cc02291ad00ea047c159829f0656534c150831d23a901be15785af050616f42dc82fd0b4605242a8864100de04c415982510e12117c14382d107d241dc8488e7f03b2421a037c135055e16bc14185bd0b720bf42d181490aa201bc43780ed014a0fa41f7812681db16bc2d181490aa201bc177899710de04d415782830b7a16e417e82ed26fa1bbc07180ed077a053c7d58f991f4e3e8c1488e50829f0ef417e82bd029e07245b28ec90332082c10884031a8d03b6320817080df04d415785af050616f42dc82fd0cae168c0a482ed26fa) (ReplayFast.packedGroup 6 0x9a43208ea100b2085c7479175230634041558e6900123aa4720801d08621ddc75387910caa09cc73b924f04520cbc31582631cbe07dc0ed92f880df3a842c685911d4e10b474b400d81aa003403792572ae500ce10b80651016012415b80cb0066129a03ac1c5000e150c2e3406f81aa051c68090d922ea40a48c190b1005e01640409573003a06ec0838775266a09e48c284531fed003602c800d028e08548c18137249e3dba006c20f00b2035492b91a107fe15bc0328057110e020409b8d271ee601bc9388d3b051e19040ed8f49288a00347a1935b0caa3bbc060827680b33f0c02c8fb700ea0fac7e4407580ea01647db8cf5076e39541078fba80eb01647db807500f63eec10781831ca901ee03a8059042e3eda006c2190cae4f8c208823b001a0024225407580b23edc1f08fbb07d60b64157842d1f9a09ec92880dd085e3bda02cc3a101460ffc0538fa1014a39540178059038a16fc2de807b07ca3eec02d842d051a020c7e68f8b0e7e04ec8868f971a36088c1454059814e3e8405180a51caa0a447e5821900b23f3493f808b04f5016605180a7014a39540178fa1006210b402c80751f75029e1d0821501b60f3472a40a38146029c06a83e90146037c77b842f1f75029e05183a107e20f3406d40a39caa08547d082911f9601ec1f28fbb085a3f3400981b080f73e8472a802f042a211c84a93351f16325c2b481cd1d6e037477b8c47014501d694c8f9680db01942df80d480d311544e3405f9f2604dc7a3405584ee156c107805503fe04aa02ac13d1fbd01460f8842d085e3c8a025c0550676275402f89ce803300644e789d900be0d64055805101da199c0b089c280930154025401b81aa0004022801b0092014c4e3801900c727640d380d080bf1a4c90a40498002271c4eb8049139a006c1ac912a8093035402289d8803701544ea401981f20b4c34f4015838a01b4003c0c5000e071400a8019003646744238105249e0b9c8b640318432094200dc00721290066062800700f6006400881c50ade00542d3805f016a02fa00ac031000e059400c80c500f600441d8856f000208640e2948b002a012417e806319fa37d405a820901c6006c128926b108d018e062800700f600442b781c50062522c11e405f99fa08f2018c00700620352024c1c505fe54cc0e44033a6460492018c0070b72031403d85a3002215bc031841303de071401881f92be602d40ca8033249e52bc11e4033854e08f48ce88468063031403d85b9000e00442b783b1038a54cc00082ff0b46018c20981ef03920414905807480330354003c001038a00640538065018a01ec003858d24de051a003c1c50032029c032803124de163c2c993210016495c99180fb02b6001c06281c905fa0bfc0f995f12c02055412181290236038a018c1c50032029c07d82b7000e0194062807b0062164c0b98d7b00660bf4165919d094d00c602488dd0062083c10a81cb203900c60188e59038e3982018c42d03e23a2a00cc007018a08f40e280650b92000400a82ff05fa0acc2308007018a0b2c2c9948b0586489c0e98165200e4bf4069801905ae056200cc0650e4606e40788019152247ec091401984be41b4321906a800f031c03481c50ae2019406385c9056647cc09d846101761f9c0628031059e0fe407e820d01c600040b28015000e0bfc02f84671262046c1a880b9003203a422881c31f9903f60e280310ae2019406385c90276118405d87e703320314071800102ca001c07e40c7838a031403d80a7091e051a05dc5db038a01a42b88065261e029e1f580ba80d301940e28461027601a202fc5771bea0bf417f805f126101a606281c525fa0c3411e405f858a5112003c0c5038a005417f82fd06de01a41359119000e1084709823c800f071400a82ff05fa0dbc062806904d6446403d8011056615ac67182e1038a001c45f92f904790056096810f018a01ec0e28015014e017c0db948b0276489c1d79677018e049a053c0c500f6071408f884b200249fc09d83eb2cee029c063c1cd1fee0a447f040a79e1e40dc217903480bf0dbc0e48685048615c42c78330802b031400a80a700f6049c466811d018d0056062807b038a522c09d856b295e005400481030ade024402f80108207040ca7b40a7838a029a096c0c500f639f473d812d085a3a0a096ce7b1cfa071408f884b085e38ea08fc1c526ae0722087c0c500f6047c0878127a07a40d42169036821f043c73d88cd039a04ec7f1411f818a01ec0e2900124fe47cc00f856d0ae2478cb1594f723520724927823f29a1043e063810f023b10b4764410f827610b404840c79d0607340e58fe70276405a062c165038a0314084810f018d044e54180f381e603a2087c1830175042e63782fa8213035407dc0650969031e0e280a501aa01942e440c5818a0cb205dc5b90b4616bc05d40c5838a0fc403285c9018a056c0638183056e01fc03d800101c2245c21082cf132215ac2f784df19f61e4c253810d02821d5488180fb13ae27044ec81a1138d03ee2ab8152812b10fc04a8f5281eb0a7411b40f3952635348958a9481e303a44e68c5318aa52dc62c40e994b2298c52f837f138d034e13395f914c1031e0c180d3018e037c12284db0b260dbc0fd40d38ad659d2063c2250a8e0562050c387222e360a03dc07b0142)))) (q (q (ReplayFast.packedGroup 6 0x264c4ec4027954a001454b4023800205944e38145001a297416d83a10432144c01591030ff6471c8e48a15147e008c52c806908b2009c65a8d3909061fd418884331009008e057800b05b60ebc1d880291d5e03748048022805700040b289c7001a297400582db075e0ec41d082190fe200b405a8101135628540138a59005603740008165138e002c1d7810d022a402451f8023837a008a013c00102ca271c22c8027022e11bc15c86670286298404e82f114c500b60008165138e003452e800b05b60ebc1d8802d00d200aa016c00b000205944e3800d14ba0b6c1d783b1005228fc08a802b827e096c531402984324aac2118eaf012e1aeca31402788b211c2011c2b70016038420980d7036a3412010c0b52af6010a008c16513ae4814527400d80160044803800d03f2007c0e7400d8016004421092fd0c820ffc00686570b5e16f42c6830d016e000c11a87e90e8e000c06e800b0092062c20680bd23a23c1a006c01700224bf400080d3001616e402281650036003407840178062002a008c00b07d60f841f7802c801b47ec089400984ba41640b28009000a11144e540058a1e0012004c16504ba190419c8479001204c445f91d31ea203fc81c81f5043a270c4eb8c9305ca0b8c00a81a280130974004801d1ce10026082825d1f3a045c10e9039053604140b2816113ad001608b81668007000c00e8ea080070024001807f2186003400881750ade059400b82ad1f7a467416282cd057e0a1c45f82d105520084b2388dd0009008626e81db00420172002c0052049005e03f800d00063ef40b2800b026248ec0188ed4801b05940048003001a430a002c05b000a002a006c00b07d60acc02d807f00b242c48ce8131005e40a47dc82ad00090026001807f21860034008805900160acc0b288bf0262474c156801700b6002c6d48f5b20ea00ac04187410e7e45548869259202201dc4d28ff7001215a407f822c802f01fc76480771b522694048400d80160fac84340038006423a004c02f206e01fc0058ff7012202f42b493528007000c82f4005a6aa4962001c07f001a07140e68ff70052008c0328005001210e4023800300020bf417f82931f722104b2440058046019400681cd1fee072c0e2810d00020bf499a807f000a00cc4d28d0725f201cc00b82c312b5008e00681cd1fee043403f8026801b0034b23802b0045009e99a8e9880474cd47bd400d8016430c02d80830e7e47940138023001a433c81286d90596075400082fc804f11fc2c3821e80474794886858b0045003609b90c31ef6002c02d80830e824614082800b04f20a6c14b8ff702fe15a42b383eb215d002e08480d5001612540064017803a038a005c01d028e002c2479323030646841a780e3002e195c9ad80350201005e99193210012000c06a829f00ca12d41138057091a0032005c56f01aa495c032872904d2152c25a848f2646060c8d09321056e0594000829f00ae002c11d92090019002e00580e301aa019400480d90446009c2e48239096a0adc0e282690a9606944d9821b04ee0494af184a724760b9400b809506821db47a1403580aa033a019c05f1cc5007600e80d5011e021c0b280e101be00e41f483ef006e00cc77290c32162423c0498061006a467401e90290aa604bc098816d0b16039415683028067007406a83e907de03847748033216d00f60ba80d50002094406182870db20bf201bc01d006d00e600e80e101be3ab479680d507d20fbc0198f24804700e40d4401d87e2003401e96ad00460074020403d801a5ab4020802303e200f40198edc803b00341d0806b25ee0072020c183001a5ab401180df02ee429a011c023030642c2011c00d2d5a417c032804f26163fdc0708ee50082430c1d081fd0812443c01190290ad60132027d05f001a01ac9858ff70ad2423c97b919d007a40a477281c703fa367c020c0df1e5900ce04f83a100820fc4006801d03e24c2c8ce905720463fd40e380df006500b6008856f1d464344863805b085a437c02890dd005a013c16882a9212a0176008804f01aa076c67e88d31da900b68338ea3005a0352028c6550355012607080dd08ee3a5a01bc0370083037c0c940398232087a01bc3e90019007684281f120fd003600683cd003a0422019d0a72186415c79481111db9007600e800d00b200cc85380e101be000476e8f29210a0174049803520ae035403281df0166021413c8ca51ee600dc7fa857103a2171c811857f0452032201bc093006a05ac0fe80e70ed20602019c0d500ca007400680e101be00cc0208655004600e40eb81d102ba00dc77281e51fed0106028819a8073035403286570b1a00e42b881dd0b8d00e6011821b006e3cb48148ff720be366c858403783e200e47f74033801a038400e80d5053e0adc03280cd034a129c26f841f0082423a00ec183001b0034037800d1d4200740198e972cae003400e8ea100663a5c155800d01aa019413480370caa3a9c75084311c8100de006801d1d4203540198e97197e015c01b8049053e4d0a024c0d500ca0cca01bcea100ca09a40198e971a6e195a019c3bf2342061a00ec00d01aa01941348641197e3a8402b821900ea00740c392570ade49bc01980490c5639340ed848b056e032c72f84e9040a39dc32b803707ee1db438496a6803b0354032800d00ea) (q (ReplayFast.packedGroup 6 0xacc15b8009155605d4677402b802243f4017800f005500be00d8009000e4fd4540402b8202002c159801b04ba111482c4021800e1edc881801b0022059425180170309004600d8009002200340108a9523f658d407c91030f6e00da010c011003b006c0038165003a1edc3dc9103220e55342514011801200444b4800900160acc171801b0022349401b81008023002c15982e3004e0024003851300361edc3dc91030fc2441c6cc8021005229fc00880159b920052014c01b000e2d3c0334027803600240038a8b14ea00acaa6401d92d2002200dc0090002002c52e835700362a841b182b3003a0b8c551912b150d0076005800100360d8c15982b714ba001c550800906ae29ec55283f5150e13cc895870b1546003c3db831e8037000452e801b146e009c552801d05ea2a8c6db8a86803b000452e801b146e0cdc00e8008804f006c51b800114ba002403c8a91089a2a1a00dc00114ba00240908aa30676006c00ed1fb1521006e003800114ba0484551800914f6051403c801b154a115c28a86c512d1006e0008a5d02422a8c0328009056e01e44d68aa4803305940018fbd02620f44163919a802f002428a861b27ea44041fa844510c6008459f401587ea3192009c00102ca01e417480f502620162006c2af000e05941c5800f011205ec006813100260c040d685cf0529004e00e8001020a0be4315400d855e001c00988928013059400a89d3001a040400089c7001209748334009801a04040008165138e00544e9825d000e272c2f189cd09e6002c03282b313aa273c22c821d070e41ac4eb87b904de00243f9854108e606b44e14015800205944e389cd001601142dc801b13aa0acc00c400d800205944e389cd0016003c4eb800d13a6011400d802f13b100360b2800f13ae00044e3869f000e272c6bc88590f82251c4d78cc7137a271404689c0800f0054006800102ca271c00386050bfe17cc52e8a57002e2964034802700ca297c1bf87ad14c60bec51f4027800205944e382e3027e298a003c00b00620054000800714ad00861df842f0005001e00a800114b205944e3850f00d2001c53086e9028a00342ed84f52912116442687ef22061fec1188150800f00540008a6102ca271c10c800b004201942dc82f114ba298c52b8673145601b44f18007290e01a409f4021802a000419440158042003400a85ff001616e402285db002e00a4019866b006a009a019c033152900d66c1866b109a0e6c5494021801a002c00a80450bfe0594010801b139a27644eb802f8566012a010c00d0bb6002c00a80450b7217fc30180f9000205940108aa715162aac1bf801701e5008683491e8802b0054000800b150e00840188362804300540b289d3001a176c10c806505e22a9428a802115220bd4551833b1b6e360c04d80eb146e21340ab8a4a804358d4226875f146e441c0908d8315450056005802f0042005400685db02ca00d44eb803b000a00e201dc101001600342ed8015005e008401a816513ae00dc3db91032c6a00e60188a94806f05944eb8387196e095c51d803f144900d60b285851b06087405088590202095c3e08969138600fc4e0402f80420054005821900020594017825101e600cc19d91fb00c62752019c165154e275c1bf8aaa805f002c2df8021002a00342ed802f0042005400685db128e097c3db80a121fa544c555402f82ca27cc4de8d830057445c4b4402782ca2752010c2190c82002c0108027001a18140b2825100560a3c01782990262098402c402f801e008407c8641005b04040168a968057003c000809920cd009e00780f902ca019417882f5024208cc2898105003a13fc4234021801a181400a8009801e008403280090201008600780f9004247ec0b289d508f203e40b28062804311e40b282af053204c403e8058802b059400a8021001e27340028100804300540b280271399005600a800b15062a2c159800f05c610aa00ac00b0432005454182b312d21edc87e82f127ea2a3200ac165139900360058001001a05940108065002a007c18082b3043200a401589c714b2297c4f18459100203a451f83eb0076042a015c00d00420194000800b05660fac1f292fd0842000c04c80dd031100a60008165139a295c0138a82804300840148017150500a6000802114ae00345438165139a0014080800f004f3bac545402185b60e840068165004213d400b8029004e274c06889d70012003c080402785b60e8401084f5002e00a40068027152a2a8c22680051476040405a92ff04aa28940f182572951009e16d83a1004213d400b8029001a000400782e3020203e4013802b06c60014016402b85c6003c080802701f202a40908667005a00acb1a402da57a2a42015c75f22061fcc3db84751b4a10fa014c00102ca271c5308a5905c6298c308837f0ebe297c3f980a90242199c15c84748043002c01880208047329c00780f88043008c00582db075e0ec40068165005200ac548825b152e186c8909269084a04041308021143900ae01180290a26051400582db075e003400081652c6a116422681170ebe1d843ff8483077e000c216842f08521fac3758d951c12383c69e8d030c9204c4038926b06c62a9451b82e71b2e08fc0f64029801a08640b289d301a200242858101001e02d44eb869f0c96270c97f82f11382) (ReplayFast.packedGroup 4 0x29f45548a8909e6001454982b70566014c553800d87ea1c2c4ca400580121bac6c280018016000c2dc80450012001c0008a5514c6297c5d494b7147e296415b82b300a6298427b842507ea2854385836f109a502c07b81010d964d840da88b48007001c000800514aa006c001801714c5000e0038001000a295400d8009001e28ac00682e314c255ac42691030fc2004428984452392000c51f83bf002900460078011001b0014000800b0566007c00685db0495003e0028013000e000452a801b001205940078a5900d200342878a6109ee177c52b832900b21bdc098884d05ae1fec22e40118002001c002816500d2295400d84450031003e0028001000e295400d800900160acc1718a61136211142ef8a15007e184c8664005803600240038011000a01e4007801d15020f3c03689f4803b003c19d8009000e02c400b801a801f004400282f5003601e4003802a800b004400d8009003a008400296350202440c00787b700da251c4f94021803a2a54007800d01f200b2008c011003a0082008c01100421bd419d801b00120d5c0b2800b056e0acc1288175004e134c26a84eb0b0a00a428993db109a03ac080910321fa33bc5288417223a4172010c01b0022002400380211a4a0404007802b94fe005c555402180221edc010802b0016))) (q (ReplayFast.packedGroup 2 0x3c555826d152d003e000800906ae44ac0088ba90576003a008c007001629dc1368a7e801f13cc0018009001610941fa800f04da28cc2d180ee801f000400580030b7201140048033149e28ec51282b705661c2c2de87b7293603e424d81eb041202b436584c500490016000800b000616e40228009000e) (q (ReplayFast.packedGroup 1 0x24002800723f652dc01140078002001c002800b00060114004800f15062a3453a82b70566014c54584f70019003e000800906ae002c00180452256) (ReplayFast.packedGroup 0 0x40058003008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39317 : (runProg 6 (evenMask 217) (s39317,get4 s39317 0) p39317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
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
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h44 h64 h72 h76 h78 h80 h88 h103 h104 h106 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s39317 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R (R Z7567 u28 28) u88 88),(R u1 Z3 1)⟩,⟨Z1111,(R (R Z5093 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1930,Z5603,Z1930,Z1930⟩,⟨Z2775,(R (R (R Z6626 u64 64) u104 104) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z4135 u14 14) u78 78),(R (R Z7697 u28 28) u104 104),(R u12 Z161 12)⟩,⟨(R Z1328 u28 28),(R (R Z5164 u14 14) u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2210 u44 44),Z5856,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2990,(R Z6834 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4266,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1468 29),Z5253,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,(R Z6142 u44 44),Z2382,Z2382⟩,⟨Z3204,(R Z7088 u44 44),Z3204,Z3204⟩⟩,⟨⟨Z908,Z4520,Z908,Z908⟩,⟨(R (R Z1628 u28 28) u64 64),Z5412,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2586 49),(R (R Z6446 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3531,(R (R Z7286 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3767,(R Z7597 u104 104),(R u65 Z31 65)⟩,⟨(R Z1147 u88 88),(R (R Z5111 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1973 u104 104),Z5646,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u39 Z2801 39),Z6678,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z257,(R (R Z4154 u14 14) u78 78),(R Z7733 u104 104),Z257⟩,⟨Z1354,(R (R Z5187 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2238,(R Z5988 u28 28),Z2238,Z2238⟩,⟨Z3029,(R (R (R Z6862 u64 64) u104 104) u128 128),Z3029,Z3029⟩⟩,⟨⟨Z551,Z4312,Z551,Z551⟩,⟨(R u93 Z1489 93),Z5283,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2424 109),Z6214,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3261 u128 128),(R Z7129 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z941,(R Z4651 u106 106),Z941,Z941⟩,⟨Z1712,Z5452,Z1712,Z1712⟩,⟨(R u116 Z2659 116),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u116 Z2659 116),(R u116 Z2659 116)⟩,⟨Z3572,(R (R (R Z7342 u64 64) u88 88) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),(R u65 Z64 65)⟩,⟨(R Z1195 u88 88),(R (R Z5128 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2031 39),Z5701,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2840,(R (R Z6747 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4178 u14 14) u78 78),(R Z7773 u104 104),(R u39 Z316 39)⟩,⟨Z1390,Z5205,Z1390,Z1390⟩,⟨(R u45 Z2300 45),(R (R Z6028 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3048,(R Z6959 u88 88),Z3048,Z3048⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4370,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1509 29),Z5318,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2507 113),Z6278,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3352,(R Z7203 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z986,(R (R Z5059 u14 14) u78 78),Z986,Z986⟩,⟨(R u39 Z1770 39),(R Z5525 u106 106),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u116 Z2675 116),Z6536,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3619,(R Z7374 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3883,(R (R Z7668 u44 44) u88 88),(R u1 Z101 1)⟩,⟨Z1223,(R (R Z5146 u14 14) u78 78),Z1223,Z1223⟩,⟨(R u109 Z2122 109),Z5749,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z6809,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4208,(R (R (R Z7831 u44 44) u64 64) u128 128),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1412,Z5229,Z1412,Z1412⟩,⟨(R u109 Z2323 109),Z6084,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3094,(R Z7011 u104 104),Z3094,Z3094⟩⟩,⟨⟨Z776,Z4448,Z776,Z776⟩,⟨(R u29 Z1567 29),(R Z5375 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2528 49),Z6394,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3463,(R Z7244 u28 28),Z3463,Z3463⟩⟩,⟨⟨(R Z1036 u88 88),(R (R Z5076 u14 14) u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u116 Z1847 116),Z5557,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2749,(R Z6576 u44 44),Z2749,Z2749⟩,⟨Z3680,(R Z7512 u28 28),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R Z7576 u88 88),(R u65 Z19 65)⟩,⟨Z1120,(R (R Z5098 u14 14) u78 78),Z1120,Z1120⟩,⟨Z1943,Z5615,Z1943,Z1943⟩,⟨Z2779,(R Z6635 u44 44),Z2779,Z2779⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z4139 u14 14) u78 78),(R (R Z7707 u28 28) u104 104),(R u72 Z179 72)⟩,⟨Z1335,(R (R (R Z5175 u14 14) u78 78) u106 106),Z1335,Z1335⟩,⟨Z2217,Z5866,Z2217,Z2217⟩,⟨(R Z2996 u106 106),Z6843,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4277,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 Z1472 29),Z5257,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2386 45),Z6156,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3208 u128 128),(R Z7099 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z923,Z4548,Z923,Z923⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5422,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2590 49),(R Z6454 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3542,Z7318,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R (R (R Z7611 u64 64) u104 104) u128 128),(R u1 Z36 1)⟩,⟨Z1154,(R (R Z5115 u14 14) u78 78),Z1154,Z1154⟩,⟨(R u39 Z1978 39),Z5654,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2817,Z6690,Z2817,Z2817⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4163 u14 14) u78 78) u106 106),(R (R Z7741 u44 44) u104 104),(R Z270 u8 8)⟩,⟨Z1358,(R (R Z5191 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2273,Z5993,Z2273,Z2273⟩,⟨Z3033,(R (R Z6883 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z557,Z4326,Z557,Z557⟩,⟨(R u93 Z1493 93),Z5299,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6231 u64 64) u128 128),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3319,(R (R Z7144 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z960,(R Z4664 u106 106),Z960,Z960⟩,⟨Z1735,Z5464,Z1735,Z1735⟩,⟨(R u116 Z2663 116),(R (R Z6502 u28 28) u104 104),(R u116 Z2663 116),(R u116 Z2663 116)⟩,⟨Z3579,(R (R Z7346 u28 28) u44 44),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R Z7647 u88 88),(R u65 Z68 65)⟩,⟨(R Z1199 u88 88),(R (R Z5133 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2036 39),Z5719,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2856,Z6755,Z2856,Z2856⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4183 u14 14) u78 78),(R (R Z7790 u64 64) u128 128),(R Z321 u8 8)⟩,⟨Z1394,Z5210,Z1394,Z1394⟩,⟨(R u45 Z2305 45),Z6038,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3052,(R (R Z6975 u44 44) u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4382,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z5331,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),Z6350,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3372,(R (R Z7226 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z992,(R (R Z5063 u14 14) u78 78),Z992,Z992⟩,⟨(R Z1812 u103 103),Z5531,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u116 Z2679 116),(R Z6542 u44 44),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3635,(R (R (R Z7382 u44 44) u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4122 u14 14) u78 78),(R Z7678 u88 88),(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),(R (R Z5151 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2145,(R Z5800 u106 106),Z2145,Z2145⟩,⟨Z2953,(R (R Z6817 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z434 65),Z4216,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1444,Z5234,Z1444,Z1444⟩,⟨(R u109 Z2328 109),Z6092,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7021 u44 44) u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4470,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1581 93),Z5380,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),(R Z6404 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3488,(R Z7249 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u29 Z1051 29),(R (R (R Z5081 u14 14) u78 78) u106 106),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u116 Z1854 116),Z5576,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2754,Z6588,Z2754,Z2754⟩,⟨Z3696,(R Z7519 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R (R Z7580 u28 28) u104 104),(R u65 Z23 65)⟩,⟨Z1138,(R (R Z5102 u14 14) u78 78),Z1138,Z1138⟩,⟨Z1956,(R Z5634 u106 106),Z1956,Z1956⟩,⟨Z2783,(R Z6640 u44 44),Z2783,Z2783⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4143 u14 14) u78 78),(R (R Z7713 u28 28) u44 44),(R Z191 u76 76)⟩,⟨Z1343,(R (R Z5179 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2222,Z5954,Z2222,Z2222⟩,⟨Z3000,(R Z6848 u104 104),Z3000,Z3000⟩⟩,⟨⟨(R u12 Z515 12),Z4292,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1476 29),Z5265,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6186 u88 88),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R Z3233 u64 64),(R Z7109 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z928,Z4576,Z928,Z928⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5432,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R Z6464 u88 88) u104 104),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3547,Z7323,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3827,(R (R Z7629 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1167,(R (R (R Z5120 u14 14) u78 78) u106 106),Z1167,Z1167⟩,⟨(R u39 Z1987 39),Z5674,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2828,(R (R Z6708 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4168 u14 14) u78 78),(R (R (R Z7747 u64 64) u104 104) u128 128),(R u72 Z285 72)⟩,⟨Z1380,Z5195,Z1380,Z1380⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6000 u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3038,Z6907,Z3038,Z3038⟩⟩,⟨⟨(R Z561 u76 76),Z4346,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1497 93),Z5303,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2468 80),(R Z6246 u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3327,(R (R (R Z7157 u44 44) u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z969,Z4687,Z969,Z969⟩,⟨Z1751,Z5480,Z1751,Z1751⟩,⟨(R u116 Z2667 116),(R Z6516 u28 28),(R u116 Z2667 116),(R u116 Z2667 116)⟩,⟨Z3595,(R (R (R Z7352 u28 28) u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z87,Z3875,(R (R Z7653 u44 44) u88 88),Z87⟩,⟨Z1205,(R (R Z5137 u14 14) u78 78),Z1205,Z1205⟩,⟨Z2044,Z5724,Z2044,Z2044⟩,⟨(R (R Z2865 u52 52) u64 64),(R Z6768 u28 28),(R (R Z2865 u52 52) u64 64),(R (R Z2865 u52 52) u64 64)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4188 u14 14) u78 78),(R (R (R (R Z7802 u44 44) u64 64) u104 104) u128 128),(R u72 Z332 72)⟩,⟨Z1401,Z5218,Z1401,Z1401⟩,⟨(R u109 Z2315 109),(R Z6058 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R (R (R Z3078 u28 28) u44 44) u52 52) u64 64),(R Z6987 u28 28),(R (R (R (R Z3078 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3078 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4406,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1553,(R Z5345 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2515 113),(R Z6358 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3384,(R (R Z7231 u44 44) u88 88),Z3384,Z3384⟩⟩,⟨⟨Z1018,(R (R Z5068 u14 14) u78 78),Z1018,Z1018⟩,⟨(R Z1817 u103 103),Z5542,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2713 113),(R (R Z6565 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3644,(R Z7494 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4127 u14 14) u78 78),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u65 Z125 65)⟩,⟨(R u93 Z1292 93),(R (R Z5155 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2158 u44 44),(R Z5844 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2964,(R (R Z6822 u44 44) u88 88),Z2964,Z2964⟩⟩,⟨⟨(R u65 Z447 65),Z4242,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1452,Z5241,Z1452,Z1452⟩,⟨(R u45 Z2332 45),Z6118,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7057 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4487 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),Z5387,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6414,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3496,(R Z7257 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5085 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u116 Z1864 116),Z5586,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2764,(R (R Z6600 u64 64) u128 128),Z2764,Z2764⟩,⟨Z3707,(R Z7532 u44 44),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R Z7586 u28 28),(R u65 Z27 65)⟩,⟨(R Z1143 u88 88),(R (R Z5106 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1968,Z5638,Z1968,Z1968⟩,⟨Z2787,(R (R (R Z6651 u44 44) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4148 u14 14) u78 78),(R (R (R Z7726 u28 28) u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1348,(R (R Z5183 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2230,Z5980,Z2230,Z2230⟩,⟨Z3018,(R (R Z6856 u44 44) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z522 12),Z4304,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1485 93),Z5279,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),Z6194,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3255,(R Z7119 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z932,Z4588,Z932,Z932⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5439,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2614 113),(R Z6478 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3566,(R (R Z7332 u28 28) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R (R (R Z7636 u28 28) u44 44) u88 88),(R u1 Z44 1)⟩,⟨Z1186,(R (R Z5124 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u39 Z1998 39),Z5693,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2836 u103 103),(R Z6723 u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4172 u14 14) u78 78),(R (R Z7762 u64 64) u128 128),(R Z298 u78 78)⟩,⟨(R Z1384 u28 28),Z5199,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6012,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3044,(R Z6947 u88 88),Z3044,Z3044⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4358,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1502 29),Z5309,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2495 49),Z6258,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3335,(R Z7177 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z981,Z4726,Z981,Z981⟩,⟨Z1761,Z5516,Z1761,Z1761⟩,⟨(R u116 Z2671 116),(R (R (R Z6531 u28 28) u64 64) u128 128),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3615,(R Z7363 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R (R (R Z7660 u44 44) u88 88) u104 104),(R u1 Z91 1)⟩,⟨Z1212,(R (R Z5142 u14 14) u78 78),Z1212,Z1212⟩,⟨(R u45 Z2084 45),(R Z5737 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2907 49),Z6797,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4199,(R (R (R Z7817 u64 64) u104 104) u128 128),(R Z352 u103 103)⟩,⟨Z1408,Z5224,Z1408,Z1408⟩,⟨(R u109 Z2319 109),(R Z6070 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u116 Z3087 116),(R Z7001 u104 104),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u80 Z755 80),Z4424,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1557 29),Z5353,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2519 113),(R Z6374 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3437,(R Z7239 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z1029,(R (R Z5072 u14 14) u78 78),Z1029,Z1029⟩,⟨Z1825,(R Z5552 u106 106),Z1825,Z1825⟩,⟨Z2731,(R Z6570 u104 104),Z2731,Z2731⟩,⟨Z3660,(R Z7503 u88 88),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4131 u14 14) u78 78),(R Z7692 u28 28),(R u65 Z129 65)⟩,⟨Z1307,(R (R Z5160 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2189,(R Z5848 u106 106),Z2189,Z2189⟩,⟨Z2979,(R Z6829 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R u12 Z463 12),Z4252,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R Z1462 u76 76),Z5245,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2357 109),Z6134,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3180 u64 64),(R Z7083 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z883,Z4508,Z883,Z883⟩,⟨(R u93 Z1595 93),(R Z5400 u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2556 113),Z6430,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3505,(R Z7270 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z1096,(R (R Z5089 u14 14) u78 78),Z1096,Z1096⟩,⟨(R u109 Z1906 109),Z5593,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2771,(R Z6612 u104 104),Z2771,Z2771⟩,⟨Z3715,(R Z7548 u44 44),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3724,(R (R Z7570 u88 88) u104 104),(R u1 Z8 1)⟩,⟨Z1114,(R (R (R Z5095 u14 14) u78 78) u106 106),Z1114,Z1114⟩,⟨Z1936,Z5604,Z1936,Z1936⟩,⟨Z2776,(R (R (R Z6627 u64 64) u104 104) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z4136 u14 14) u78 78),(R Z7701 u28 28),(R Z164 u8 8)⟩,⟨(R Z1329 u28 28),(R (R (R Z5172 u14 14) u78 78) u106 106),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R Z2211 u44 44),Z5857,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2993 u106 106),(R Z6835 u28 28),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4268,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1469 29),Z5254,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2383 45),(R Z6143 u44 44),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3205 u128 128),Z7090,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z920,Z4532,Z920,Z920⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5414,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2587 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3536,(R (R Z7291 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3771,(R (R Z7604 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1148,(R (R Z5112 u14 14) u78 78),Z1148,Z1148⟩,⟨(R Z1974 u104 104),Z5647,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u39 Z2804 39),Z6680,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z266,(R (R Z4155 u14 14) u78 78),Z7736,Z266⟩,⟨Z1355,(R (R Z5188 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2239,Z5989,Z2239,Z2239⟩,⟨Z3030,(R (R (R Z6868 u44 44) u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨Z554,Z4314,Z554,Z554⟩,⟨(R u93 Z1490 93),Z5284,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z6218,Z2435,Z2435⟩,⟨Z3263,Z7133,Z3263,Z3263⟩⟩,⟨⟨Z944,(R Z4652 u106 106),Z944,Z944⟩,⟨Z1723,Z5455,Z1723,Z1723⟩,⟨(R u116 Z2660 116),(R Z6494 u28 28),(R u116 Z2660 116),(R u116 Z2660 116)⟩,⟨Z3574,(R Z7343 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R Z7643 u88 88),(R u65 Z65 65)⟩,⟨(R Z1196 u88 88),(R (R Z5129 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2032 39),Z5704,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2843,(R Z6752 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z4179 u14 14) u78 78),(R (R (R Z7775 u64 64) u104 104) u128 128),(R u39 Z318 39)⟩,⟨Z1391,Z5206,Z1391,Z1391⟩,⟨(R u45 Z2301 45),Z6030,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3049,(R (R Z6971 u28 28) u88 88),Z3049,Z3049⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4374,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1527 93),Z5322,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),Z6286,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3353,(R (R Z7214 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z988,(R (R Z5060 u14 14) u78 78),Z988,Z988⟩,⟨Z1789,Z5526,Z1789,Z1789⟩,⟨(R u116 Z2676 116),(R Z6538 u104 104),(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3620,(R (R (R Z7376 u64 64) u104 104) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3884,(R (R Z7669 u44 44) u88 88),(R u1 Z102 1)⟩,⟨(R Z1224 u8 8),(R (R Z5147 u14 14) u78 78),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u109 Z2128 109),Z5750,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),(R Z6810 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4210,(R (R (R Z7832 u44 44) u64 64) u128 128),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1440,Z5231,Z1440,Z1440⟩,⟨(R u109 Z2324 109),Z6086,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u116 Z3098 116),(R Z7012 u104 104),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4454,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1568 29),Z5376,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2529 49),(R (R Z6398 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3464,(R Z7245 u28 28),Z3464,Z3464⟩⟩,⟨⟨Z1042,(R (R Z5077 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1848,Z5558,Z1848,Z1848⟩,⟨Z2750,Z6582,Z2750,Z2750⟩,⟨Z3684,(R Z7513 u28 28),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R (R (R Z7577 u64 64) u88 88) u128 128),(R u65 Z20 65)⟩,⟨Z1127,(R (R Z5099 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1945,Z5619,Z1945,Z1945⟩,⟨Z2780,(R Z6636 u44 44),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4140 u14 14) u78 78),(R (R Z7708 u28 28) u104 104),(R u72 Z180 72)⟩,⟨Z1337,(R (R (R Z5176 u14 14) u78 78) u106 106),Z1337,Z1337⟩,⟨Z2218,Z5867,Z2218,Z2218⟩,⟨(R Z2997 u106 106),Z6844,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4280,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1473 29),Z5259,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6168 u64 64) u128 128),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3209,Z7103,Z3209,Z3209⟩⟩,⟨⟨Z924,Z4550,Z924,Z924⟩,⟨(R u80 Z1638 80),Z5426,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2591 49),(R Z6458 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3543,(R (R Z7319 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R Z7614 u44 44),(R u1 Z37 1)⟩,⟨Z1155,(R (R Z5116 u14 14) u78 78),Z1155,Z1155⟩,⟨(R u39 Z1981 39),Z5657,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2818,Z6696,Z2818,Z2818⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R (R Z4164 u14 14) u78 78) u106 106),(R Z7743 u104 104),(R (R Z273 u8 8) u14 14)⟩,⟨Z1359,(R (R Z5192 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2274,Z5994,Z2274,Z2274⟩,⟨Z3034,Z6887,Z3034,Z3034⟩⟩,⟨⟨Z558,Z4330,Z558,Z558⟩,⟨(R u93 Z1494 93),Z5300,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6232 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3320,(R Z7148 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z962,(R Z4666 u106 106),Z962,Z962⟩,⟨Z1736,(R Z5474 u106 106),Z1736,Z1736⟩,⟨(R u116 Z2664 116),(R (R Z6504 u28 28) u104 104),(R u116 Z2664 116),(R u116 Z2664 116)⟩,⟨Z3589,(R Z7348 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R Z7648 u88 88),(R u65 Z69 65)⟩,⟨Z1200,(R (R Z5134 u14 14) u78 78),Z1200,Z1200⟩,⟨(R u39 Z2038 39),Z5721,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R (R Z2861 u52 52) u64 64),(R Z6756 u104 104),(R (R Z2861 u52 52) u64 64),(R (R Z2861 u52 52) u64 64)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4184 u14 14) u78 78),(R (R Z7793 u64 64) u128 128),(R u72 Z328 72)⟩,⟨Z1395,Z5213,Z1395,Z1395⟩,⟨(R u45 Z2312 45),Z6046,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z6981 u64 64) u88 88) u128 128),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4384,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),Z5334,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),Z6352,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3373,(R (R Z7227 u28 28) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z995,(R (R Z5064 u14 14) u78 78),Z995,Z995⟩,⟨(R Z1813 u103 103),Z5537,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u116 Z2680 116),(R Z6544 u44 44),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3639,(R (R Z7391 u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4123 u14 14) u78 78),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u65 Z116 65)⟩,⟨(R u93 Z1281 93),(R (R Z5152 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2146,Z5803,Z2146,Z2146⟩,⟨Z2958,(R Z6819 u88 88),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z440 65),Z4220,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1446,Z5235,Z1446,Z1446⟩,⟨Z2329,(R (R Z6098 u64 64) u128 128),Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7030 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4472,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1582 93),Z5381,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z6406 u28 28),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3489,(R Z7250 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5082 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u116 Z1858 116),Z5577,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2757,Z6590,Z2757,Z2757⟩,⟨Z3703,(R Z7520 u28 28),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R (R Z7581 u28 28) u44 44),(R u65 Z24 65)⟩,⟨Z1139,(R (R Z5103 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1957,(R Z5635 u106 106),Z1957,Z1957⟩,⟨Z2784,(R Z6646 u44 44),Z2784,Z2784⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4144 u14 14) u78 78),(R (R Z7716 u28 28) u44 44),(R u1 Z195 1)⟩,⟨Z1344,(R (R Z5180 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2223,Z5974,Z2223,Z2223⟩,⟨Z3005,Z6851,Z3005,Z3005⟩⟩,⟨⟨(R u12 Z517 12),Z4294,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1477 29),Z5267,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6189 u28 28),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R Z3234 u64 64),(R (R Z7110 u88 88) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z929,Z4578,Z929,Z929⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5434,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R (R Z6466 u44 44) u88 88),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3550,(R Z7324 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R (R Z7633 u28 28) u88 88),(R u1 Z41 1)⟩,⟨Z1170,(R (R Z5121 u14 14) u78 78),Z1170,Z1170⟩,⟨(R u39 Z1990 39),Z5676,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2831,(R (R Z6712 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4169 u14 14) u78 78),(R Z7749 u44 44),(R u72 Z286 72)⟩,⟨(R Z1381 u28 28),Z5196,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6001 u44 44),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3041,(R (R Z6916 u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨(R Z562 u76 76),Z4348,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1499 93),Z5306,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2474 80),(R Z6250 u28 28),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3328,(R (R Z7166 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨Z971,Z4688,Z971,Z971⟩,⟨Z1757,Z5496,Z1757,Z1757⟩,⟨(R u116 Z2668 116),(R Z6518 u28 28),(R u116 Z2668 116),(R u116 Z2668 116)⟩,⟨Z3596,(R Z7354 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3876,(R Z7655 u88 88),Z88⟩,⟨Z1206,(R (R Z5138 u14 14) u78 78),Z1206,Z1206⟩,⟨Z2047,(R Z5732 u106 106),Z2047,Z2047⟩,⟨(R (R Z2866 u52 52) u64 64),Z6770,(R (R Z2866 u52 52) u64 64),(R (R Z2866 u52 52) u64 64)⟩⟩,⟨⟨(R u72 Z334 72),Z4190,(R (R (R Z7811 u64 64) u104 104) u128 128),(R u72 Z334 72)⟩,⟨Z1404,Z5219,Z1404,Z1404⟩,⟨(R u109 Z2316 109),(R Z6060 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u116 Z3080 116),(R (R (R Z6991 u28 28) u64 64) u128 128),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R Z747 u16 16),Z4410,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1554 29),Z5346,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2516 113),Z6362,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3385,(R Z7235 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u116 Z1019 116),(R (R Z5069 u14 14) u78 78),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1818,Z5545,Z1818,Z1818⟩,⟨(R u113 Z2714 113),(R (R Z6566 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3651,Z7498,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4128 u14 14) u78 78),(R Z7688 u28 28),(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),(R (R Z5156 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2159 u44 44),(R Z5845 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2965,(R Z6825 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z455,Z4247,Z455,Z455⟩,⟨Z1454,Z5242,Z1454,Z1454⟩,⟨(R u45 Z2334 45),(R Z6122 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7059,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4490,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),Z5388,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2553 113),Z6416,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3498,(R (R Z7264 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5086 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1866 u104 104),Z5587,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2768,(R (R Z6602 u44 44) u104 104),Z2768,Z2768⟩,⟨Z3708,Z7534,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R (R (R Z7587 u28 28) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z5108 u14 14) u78 78) u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1969,Z5641,Z1969,Z1969⟩,⟨(R u39 Z2795 39),(R (R (R Z6652 u44 44) u64 64) u128 128),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4150 u14 14) u78 78),(R (R (R Z7729 u28 28) u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1349,(R (R Z5184 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2235,(R Z5982 u88 88),Z2235,Z2235⟩,⟨Z3023,(R Z6858 u104 104),Z3023,Z3023⟩⟩,⟨⟨Z524,Z4306,Z524,Z524⟩,⟨(R u93 Z1486 93),Z5280,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),Z6198,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3258 u128 128),(R (R Z7120 u28 28) u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z933,(R Z4596 u106 106),Z933,Z933⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5441,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2615 113),(R Z6480 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3568,(R (R Z7335 u88 88) u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3856,(R (R Z7638 u28 28) u88 88),(R u1 Z45 1)⟩,⟨Z1187,(R (R Z5125 u14 14) u78 78),Z1187,Z1187⟩,⟨(R u39 Z1999 39),Z5694,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2837 u103 103),(R Z6737 u28 28),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z300,(R (R Z4174 u14 14) u78 78),(R (R Z7765 u64 64) u128 128),Z300⟩,⟨(R Z1385 u28 28),Z5202,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2297 45),Z6014,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3045,(R Z6948 u28 28),Z3045,Z3045⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4362,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1504 29),Z5310,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2497 49),(R Z6262 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3339,Z7178,Z3339,Z3339⟩⟩,⟨⟨Z983,Z4732,Z983,Z983⟩,⟨(R Z1762 u106 106),Z5521,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2672 116),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3616,(R (R Z7369 u64 64) u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R (R Z7662 u88 88) u104 104),(R u1 Z92 1)⟩,⟨Z1214,(R (R Z5143 u14 14) u78 78),Z1214,Z1214⟩,⟨(R u45 Z2096 45),Z5742,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2921 113),(R Z6799 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z380 72),Z4202,(R Z7823 u44 44),(R u72 Z380 72)⟩,⟨Z1409,Z5225,Z1409,Z1409⟩,⟨(R u109 Z2320 109),(R Z6072 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3088,Z7004,Z3088,Z3088⟩⟩,⟨⟨(R u80 Z756 80),Z4426,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1564 29),Z5357,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2520 113),Z6382,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3439,(R (R Z7240 u28 28) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u116 Z1030 116),(R (R Z5073 u14 14) u78 78),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1831,Z5554,Z1831,Z1831⟩,⟨Z2734,(R Z6572 u104 104),Z2734,Z2734⟩,⟨Z3671,(R (R Z7505 u44 44) u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4132 u14 14) u78 78),(R Z7694 u28 28),(R u65 Z130 65)⟩,⟨Z1316,(R (R Z5161 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2203,(R Z5852 u106 106),Z2203,Z2203⟩,⟨Z2983,(R Z6830 u28 28),Z2983,Z2983⟩⟩,⟨⟨(R u12 Z473 12),Z4254,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R Z1463 u76 76),Z5247,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2358 109),Z6136,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3181 u64 64),(R Z7084 u28 28),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z894,Z4510,Z894,Z894⟩,⟨Z1604,(R Z5401 u106 106),Z1604,Z1604⟩,⟨(R u113 Z2557 113),Z6434,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,(R (R (R Z7271 u64 64) u104 104) u128 128),Z3506,Z3506⟩⟩,⟨⟨Z1106,(R (R Z5090 u14 14) u78 78),Z1106,Z1106⟩,⟨(R u109 Z1917 109),Z5596,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2772,(R Z6614 u104 104),Z2772,Z2772⟩,⟨Z3716,(R (R (R Z7551 u44 44) u64 64) u128 128),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3733,(R (R Z7571 u44 44) u88 88),(R u1 Z11 1)⟩,⟨Z1116,(R (R Z5096 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1937,Z5605,Z1937,Z1937⟩,⟨Z2777,(R (R (R Z6628 u64 64) u104 104) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z173 72),(R (R Z4137 u14 14) u78 78),(R (R (R Z7704 u28 28) u64 64) u128 128),(R u72 Z173 72)⟩,⟨(R Z1330 u28 28),(R (R (R Z5173 u14 14) u78 78) u106 106),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2212 u44 44),Z5859,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2994,(R (R (R Z6838 u28 28) u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4274,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1470 29),Z5255,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6150,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R Z3206 u128 128),Z7091,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z921,Z4534,Z921,Z921⟩,⟨(R (R Z1630 u16 16) u64 64),Z5415,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2588 49),(R (R Z6450 u28 28) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3538,(R Z7308 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R (R Z7605 u44 44) u104 104),(R u65 Z34 65)⟩,⟨Z1149,(R (R Z5113 u14 14) u78 78),Z1149,Z1149⟩,⟨Z1975,Z5648,Z1975,Z1975⟩,⟨(R u39 Z2807 39),(R (R Z6686 u64 64) u128 128),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z4156 u14 14) u78 78),Z7738,(R (R Z268 u8 8) u14 14)⟩,⟨Z1356,(R (R Z5189 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2240,Z5990,Z2240,Z2240⟩,⟨Z3031,(R (R Z6877 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨Z555,Z4318,Z555,Z555⟩,⟨(R u93 Z1491 93),(R Z5296 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6229 u64 64) u128 128),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3317,(R (R Z7136 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z957,(R Z4662 u106 106),Z957,Z957⟩,⟨Z1729,Z5459,Z1729,Z1729⟩,⟨(R u116 Z2661 116),(R Z6498 u28 28),(R u116 Z2661 116),(R u116 Z2661 116)⟩,⟨Z3575,(R Z7344 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R (R Z7644 u88 88) u104 104),(R u65 Z66 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z5131 u14 14) u78 78) u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2033 39),Z5708,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2844,(R Z6753 u28 28),Z2844,Z2844⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z4180 u14 14) u78 78),(R Z7777 u44 44),(R u39 Z319 39)⟩,⟨Z1392,Z5207,Z1392,Z1392⟩,⟨(R u45 Z2302 45),Z6034,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3050,(R Z6973 u88 88),Z3050,Z3050⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4378,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),Z5328,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2509 113),(R (R Z6291 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3357,(R Z7216 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z989,(R (R Z5061 u14 14) u78 78),Z989,Z989⟩,⟨Z1799,Z5527,Z1799,Z1799⟩,⟨(R u116 Z2677 116),(R Z6540 u104 104),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3632,(R Z7379 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,(R (R Z7670 u44 44) u88 88),(R u1 Z103 1)⟩,⟨(R Z1225 u8 8),(R (R Z5148 u14 14) u78 78),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2133 u106 106),Z5785,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2942,(R Z6811 u44 44),Z2942,Z2942⟩⟩,⟨⟨Z406,Z4212,(R (R Z7848 u64 64) u128 128),Z406⟩,⟨Z1441,Z5232,Z1441,Z1441⟩,⟨(R u109 Z2325 109),Z6088,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3101 u128 128),(R (R (R Z7015 u64 64) u104 104) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4458,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1569 29),Z5378,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2530 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3465,(R (R (R Z7247 u28 28) u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5078 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u116 Z1852 116),(R Z5570 u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2752,Z6584,Z2752,Z2752⟩,⟨Z3688,(R Z7517 u28 28),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R Z7578 u28 28),(R u65 Z21 65)⟩,⟨Z1128,(R (R Z5100 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1946,Z5624,Z1946,Z1946⟩,⟨Z2781,(R Z6638 u44 44),Z2781,Z2781⟩⟩,⟨⟨Z183,(R (R Z4141 u14 14) u78 78),(R (R Z7709 u28 28) u104 104),Z183⟩,⟨Z1341,(R (R (R Z5177 u14 14) u78 78) u106 106),Z1341,Z1341⟩,⟨Z2219,Z5869,Z2219,Z2219⟩,⟨(R Z2998 u106 106),Z6845,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z512,(R Z4287 u106 106),Z512,Z512⟩,⟨(R u29 Z1474 29),Z5262,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2394 45),Z6178,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3211,(R (R Z7106 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z926,Z4556,Z926,Z926⟩,⟨(R u80 Z1644 80),Z5430,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z6460 u88 88),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3545,(R Z7320 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R (R (R Z7617 u44 44) u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1158,(R (R Z5117 u14 14) u78 78),Z1158,Z1158⟩,⟨(R u39 Z1983 39),Z5659,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2820,(R (R Z6700 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4166 u14 14) u78 78),(R Z7744 u104 104),(R u72 Z276 72)⟩,⟨Z1360,Z5193,Z1360,Z1360⟩,⟨Z2276,Z5996,Z2276,Z2276⟩,⟨Z3035,(R (R Z6900 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨(R Z559 u76 76),Z4334,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1495 93),Z5301,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6238,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3321,(R (R (R Z7151 u64 64) u104 104) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z967,(R Z4668 u106 106),Z967,Z967⟩,⟨Z1737,Z5478,Z1737,Z1737⟩,⟨(R u116 Z2665 116),(R (R Z6506 u28 28) u44 44),(R u116 Z2665 116),(R u116 Z2665 116)⟩,⟨Z3591,(R Z7349 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R (R (R Z7651 u64 64) u88 88) u128 128),(R u65 Z70 65)⟩,⟨Z1202,(R (R Z5135 u14 14) u78 78),Z1202,Z1202⟩,⟨Z2041,Z5722,Z2041,Z2041⟩,⟨(R Z2863 u52 52),(R (R Z6763 u64 64) u128 128),(R Z2863 u52 52),(R Z2863 u52 52)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4186 u14 14) u78 78),(R (R Z7798 u44 44) u104 104),(R u72 Z329 72)⟩,⟨Z1396,Z5216,Z1396,Z1396⟩,⟨(R u109 Z2313 109),Z6050,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R (R Z3076 u28 28) u44 44) u52 52),(R Z6982 u28 28),(R (R (R Z3076 u28 28) u44 44) u52 52),(R (R (R Z3076 u28 28) u44 44) u52 52)⟩⟩,⟨⟨Z724,Z4388,Z724,Z724⟩,⟨(R u93 Z1535 93),Z5335,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2513 113),(R Z6354 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3375,(R Z7228 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z1001,(R (R (R Z5066 u14 14) u78 78) u106 106),Z1001,Z1001⟩,⟨(R Z1814 u103 103),Z5538,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2682 49),Z6550,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3641,(R (R Z7394 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4124 u14 14) u78 78),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u65 Z117 65)⟩,⟨(R u93 Z1286 93),(R (R Z5153 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z5807,Z2156,Z2156⟩,⟨Z2959,(R Z6820 u88 88),Z2959,Z2959⟩⟩,⟨⟨(R u65 Z441 65),(R Z4227 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1448,Z5236,Z1448,Z1448⟩,⟨(R u45 Z2330 45),Z6106,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7042 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4474,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1583 93),Z5385,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z6408 u28 28),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3491,Z7252,Z3491,Z3491⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5083 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,Z5580,Z1859,Z1859⟩,⟨Z2762,(R (R Z6598 u64 64) u128 128),Z2762,Z2762⟩,⟨Z3704,(R (R (R Z7521 u28 28) u64 64) u128 128),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R Z7583 u28 28),(R u65 Z25 65)⟩,⟨Z1140,(R (R Z5104 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1960,(R Z5636 u106 106),Z1960,Z1960⟩,⟨Z2785,(R (R (R Z6649 u44 44) u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4146 u14 14) u78 78),(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1346,(R (R Z5181 u14 14) u78 78),Z1346,Z1346⟩,⟨Z2224,Z5976,Z2224,Z2224⟩,⟨Z3006,Z6853,Z3006,Z3006⟩⟩,⟨⟨(R u12 Z518 12),Z4300,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1483 29),Z5274,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2398 45),(R Z6190 u28 28),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3235 u64 64),(R (R Z7111 u44 44) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z930,Z4580,Z930,Z930⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5436 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2612 113),(R (R Z6467 u44 44) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3563,Z7330,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R (R Z7634 u28 28) u88 88),(R u1 Z42 1)⟩,⟨Z1172,(R (R Z5122 u14 14) u78 78),Z1172,Z1172⟩,⟨(R u39 Z1993 39),Z5679,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2834 u103 103),Z6717,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4170 u14 14) u78 78),(R Z7751 u44 44),(R u72 Z289 72)⟩,⟨(R Z1382 u28 28),Z5197,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6002 u44 44),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3042,(R Z6921 u28 28),Z3042,Z3042⟩⟩,⟨⟨(R Z563 u76 76),Z4354,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1500,Z5307,Z1500,Z1500⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6251 u28 28),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3331,(R (R Z7169 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z979,Z4716,Z979,Z979⟩,⟨(R Z1759 u106 106),Z5504,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u116 Z2669 116),(R Z6520 u28 28),(R u116 Z2669 116),(R u116 Z2669 116)⟩,⟨Z3613,Z7357,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3877,(R Z7656 u88 88),(R u1 Z89 1)⟩,⟨Z1208,(R (R Z5139 u14 14) u78 78),Z1208,Z1208⟩,⟨(R Z2056 u8 8),(R Z5735 u106 106),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u116 Z2867 116),(R (R Z6778 u64 64) u128 128),(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨Z340,Z4194,(R (R (R Z7814 u64 64) u104 104) u128 128),Z340⟩,⟨Z1406,Z5220,Z1406,Z1406⟩,⟨(R u109 Z2317 109),Z6062,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3082,(R Z6994 u44 44),Z3082,Z3082⟩⟩,⟨⟨(R Z748 u16 16),Z4418,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1555 29),Z5349,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),Z6366,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3432,(R (R (R Z7237 u64 64) u88 88) u128 128),Z3432,Z3432⟩⟩,⟨⟨(R u116 Z1024 116),(R (R Z5070 u14 14) u78 78),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1819,Z5547,Z1819,Z1819⟩,⟨(R u113 Z2719 113),(R (R Z6567 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3652,(R (R Z7500 u64 64) u128 128),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4129 u14 14) u78 78),(R (R Z7689 u28 28) u104 104),(R u65 Z127 65)⟩,⟨(R u93 Z1299 93),(R (R (R Z5158 u14 14) u78 78) u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2160 u44 44),(R Z5846 u106 106),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2973,(R Z6826 u88 88),Z2973,Z2973⟩⟩,⟨⟨Z459,Z4248,Z459,Z459⟩,⟨Z1457,Z5243,Z1457,Z1457⟩,⟨(R u45 Z2335 45),(R Z6126 u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3158,(R Z7061 u44 44),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4492,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),Z5389,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2554 113),(R Z6418 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3500,(R (R Z7265 u44 44) u104 104),Z3500,Z3500⟩⟩,⟨⟨Z1091,(R (R Z5087 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5588,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2769,(R (R Z6604 u44 44) u104 104),Z2769,Z2769⟩,⟨Z3710,(R (R Z7538 u64 64) u128 128),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,Z7588,(R u65 Z29 65)⟩,⟨(R Z1145 u88 88),(R (R Z5109 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1971 u104 104),Z5644,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2796,Z6674,Z2796,Z2796⟩⟩,⟨⟨Z244,(R (R Z4151 u14 14) u78 78),(R (R (R Z7731 u28 28) u64 64) u128 128),Z244⟩,⟨Z1350,(R (R Z5185 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2236,(R Z5984 u88 88),Z2236,Z2236⟩,⟨Z3026,(R Z6859 u104 104),Z3026,Z3026⟩⟩,⟨⟨Z531,Z4308,Z531,Z531⟩,⟨(R u93 Z1487 93),Z5281,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),Z6200,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3259 u128 128),(R Z7124 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z934,Z4608,Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5445,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2616 113),(R Z6482 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3569,(R (R Z7336 u44 44) u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R (R Z7639 u28 28) u88 88),(R u65 Z62 65)⟩,⟨Z1192,(R (R Z5126 u14 14) u78 78),Z1192,Z1192⟩,⟨(R u39 Z2001 39),Z5695,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2838 u103 103),Z6739,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z314,(R (R Z4175 u14 14) u78 78),(R Z7771 u104 104),Z314⟩,⟨Z1388,Z5203,Z1388,Z1388⟩,⟨(R u45 Z2298 45),Z6016,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3046,Z6950,Z3046,Z3046⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4364,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1505 29),Z5312,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),(R Z6267 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3341,(R Z7180 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z984,(R (R Z5057 u14 14) u78 78),Z984,Z984⟩,⟨(R Z1763 u106 106),Z5522,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 Z2673 116),Z6533,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3617,(R (R Z7370 u44 44) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3881,(R (R Z7663 u88 88) u104 104),(R u1 Z99 1)⟩,⟨Z1216,(R (R Z5144 u14 14) u78 78),Z1216,Z1216⟩,⟨Z2107,Z5743,Z2107,Z2107⟩,⟨(R u113 Z2927 113),Z6803,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4204,(R (R (R Z7826 u44 44) u64 64) u128 128),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1410,Z5226,Z1410,Z1410⟩,⟨(R u109 Z2321 109),(R Z6074 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u116 Z3092 116),(R (R Z7008 u64 64) u128 128),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4442 u106 106),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1565 29),Z5368,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),Z6386,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3460,(R (R Z7241 u28 28) u44 44),Z3460,Z3460⟩⟩,⟨⟨(R u116 Z1031 116),(R (R Z5074 u14 14) u78 78),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5555,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2736,(R Z6573 u44 44),Z2736,Z2736⟩,⟨Z3672,(R Z7509 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4133 u14 14) u78 78),(R Z7695 u28 28),Z139⟩,⟨Z1324,(R (R Z5162 u14 14) u78 78),Z1324,Z1324⟩,⟨Z2205,Z5853,Z2205,Z2205⟩,⟨Z2985,(R (R Z6831 u28 28) u104 104),Z2985,Z2985⟩⟩,⟨⟨(R u12 Z474 12),Z4258,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R Z1464 u76 76),Z5249,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2363 109),(R Z6138 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3182 u64 64),Z7085,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z906,Z4514,Z906,Z906⟩,⟨Z1606,Z5404,Z1606,Z1606⟩,⟨(R u113 Z2558 113),Z6436,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3527,(R Z7275 u44 44),Z3527,Z3527⟩⟩,⟨⟨Z1107,(R (R Z5091 u14 14) u78 78),Z1107,Z1107⟩,⟨(R Z1920 u103 103),(R Z5601 u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2773,(R Z6616 u104 104),Z2773,Z2773⟩,⟨Z3718,(R (R Z7563 u64 64) u128 128),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z7575 u88 88),(R u1 Z18 1)⟩,⟨Z1117,(R (R Z5097 u14 14) u78 78),Z1117,Z1117⟩,⟨Z1940,Z5606,Z1940,Z1940⟩,⟨Z2778,(R Z6634 u44 44),Z2778,Z2778⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z4138 u14 14) u78 78),(R (R (R Z7705 u28 28) u44 44) u104 104),(R u72 Z174 72)⟩,⟨(R Z1333 u28 28),(R (R (R Z5174 u14 14) u78 78) u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2214 u44 44),Z5864,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2995 u106 106),(R Z6840 u104 104),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4276,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1471 29),Z5256,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2385 45),Z6154,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3207 u128 128),(R (R Z7094 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z922,Z4538,Z922,Z922⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5421,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2589 49),(R (R Z6452 u28 28) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3540,(R Z7309 u28 28),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3774,(R Z7608 u104 104),Z35⟩,⟨Z1151,(R (R Z5114 u14 14) u78 78),Z1151,Z1151⟩,⟨(R Z1976 u104 104),Z5652,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2815,(R (R Z6688 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R (R Z4162 u14 14) u78 78) u106 106),(R (R Z7740 u64 64) u128 128),(R (R Z269 u8 8) u14 14)⟩,⟨Z1357,(R (R Z5190 u14 14) u78 78),Z1357,Z1357⟩,⟨Z2241,Z5992,Z2241,Z2241⟩,⟨Z3032,(R (R Z6880 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨Z556,Z4322,Z556,Z556⟩,⟨(R u93 Z1492 93),Z5298,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6230 u64 64) u128 128),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3318,(R Z7137 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z959,(R Z4663 u106 106),Z959,Z959⟩,⟨Z1730,Z5460,Z1730,Z1730⟩,⟨(R u116 Z2662 116),(R Z6500 u28 28),(R u116 Z2662 116),(R u116 Z2662 116)⟩,⟨Z3578,(R (R Z7345 u28 28) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R (R Z7645 u44 44) u88 88),(R u65 Z67 65)⟩,⟨(R Z1198 u88 88),(R (R Z5132 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2035 39),Z5716,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2850,Z6754,Z2850,Z2850⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4182 u14 14) u78 78),(R (R (R Z7781 u44 44) u64 64) u128 128),(R u39 Z320 39)⟩,⟨Z1393,Z5209,Z1393,Z1393⟩,⟨(R u45 Z2304 45),Z6036,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3051,(R (R Z6974 u88 88) u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4380,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),Z5330,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2510 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3359,(R Z7219 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z990,(R (R Z5062 u14 14) u78 78),Z990,Z990⟩,⟨Z1800,Z5528,Z1800,Z1800⟩,⟨(R u116 Z2678 116),(R Z6541 u44 44),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3633,(R Z7380 u44 44),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R (R (R (R Z7672 u44 44) u64 64) u88 88) u128 128),(R u1 Z104 1)⟩,⟨Z1254,(R (R (R Z5150 u14 14) u78 78) u106 106),Z1254,Z1254⟩,⟨Z2144,(R Z5796 u106 106),Z2144,Z2144⟩,⟨Z2946,Z6815,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z408 1),Z4214,(R (R Z7851 u64 64) u128 128),(R u1 Z408 1)⟩,⟨Z1443,Z5233,Z1443,Z1443⟩,⟨(R u109 Z2326 109),Z6090,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3105,(R Z7017 u44 44),Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4462,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1580 93),Z5379,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),(R Z6402 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3467,Z7248,Z3467,Z3467⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z5079 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1853,Z5573,Z1853,Z1853⟩,⟨Z2753,Z6586,Z2753,Z2753⟩,⟨Z3691,(R Z7518 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R Z7579 u28 28),(R u65 Z22 65)⟩,⟨Z1131,(R (R Z5101 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1948,(R Z5633 u106 106),Z1948,Z1948⟩,⟨Z2782,(R Z6639 u44 44),Z2782,Z2782⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z4142 u14 14) u78 78),(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),(R u72 Z186 72)⟩,⟨Z1342,(R (R Z5178 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2220,(R (R Z5950 u64 64) u128 128),Z2220,Z2220⟩,⟨Z2999,(R (R Z6847 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z513 12),(R Z4288 u106 106),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1475 29),Z5264,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2395 45),Z6182,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3232 u64 64),(R (R Z7107 u28 28) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z927,(R Z4563 u106 106),Z927,Z927⟩,⟨(R (R Z1654 u88 88) u128 128),Z5431,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R (R Z6462 u88 88) u104 104),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3546,(R Z7321 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R (R Z7626 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1160,(R (R Z5118 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u39 Z1984 39),Z5671,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2822,(R (R Z6706 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4167 u14 14) u78 78),(R Z7745 u104 104),(R u72 Z277 72)⟩,⟨Z1375,Z5194,Z1375,Z1375⟩,⟨Z2285,(R Z5998 u104 104),Z2285,Z2285⟩,⟨Z3037,Z6901,Z3037,Z3037⟩⟩,⟨⟨(R Z560 u76 76),Z4336,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1496 93),Z5302,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6242,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3325,(R Z7155 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z968,(R Z4672 u106 106),Z968,Z968⟩,⟨Z1750,Z5479,Z1750,Z1750⟩,⟨(R u116 Z2666 116),(R Z6514 u28 28),(R u116 Z2666 116),(R u116 Z2666 116)⟩,⟨Z3593,(R Z7351 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R (R Z7652 u88 88) u104 104),(R u65 Z71 65)⟩,⟨Z1203,(R (R Z5136 u14 14) u78 78),Z1203,Z1203⟩,⟨Z2042,Z5723,Z2042,Z2042⟩,⟨(R Z2864 u64 64),Z6766,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4187 u14 14) u78 78),(R (R Z7801 u44 44) u104 104),(R u72 Z331 72)⟩,⟨Z1400,Z5217,Z1400,Z1400⟩,⟨(R u109 Z2314 109),(R Z6054 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R (R Z3077 u28 28) u44 44) u52 52) u64 64),(R (R Z6984 u28 28) u104 104),(R (R (R (R Z3077 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3077 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4395 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1552 u78 78),Z5339,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2514 113),(R Z6356 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3382,(R (R Z7230 u88 88) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z1017,(R (R Z5067 u14 14) u78 78),Z1017,Z1017⟩,⟨Z1815,Z5541,Z1815,Z1815⟩,⟨(R u113 Z2708 113),Z6554,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3642,(R Z7490 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4126 u14 14) u78 78),(R (R (R Z7686 u64 64) u88 88) u128 128),(R u65 Z118 65)⟩,⟨(R u93 Z1287 93),(R (R Z5154 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2157 u44 44),Z5811,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2962,(R (R Z6821 u88 88) u104 104),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z446 65),Z4232,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1450,(R Z5240 u106 106),Z1450,Z1450⟩,⟨(R u45 Z2331 45),Z6114,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7052 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4476,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),Z5386,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6410,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3495,(R (R Z7256 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5084 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u116 Z1860 116),Z5583,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2763,(R (R Z6599 u64 64) u128 128),Z2763,Z2763⟩,⟨Z3706,(R (R Z7530 u64 64) u128 128),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R Z7584 u28 28),(R u65 Z26 65)⟩,⟨(R Z1142 u88 88),(R (R Z5105 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1967,(R Z5637 u106 106),Z1967,Z1967⟩,⟨Z2786,(R (R (R Z6650 u44 44) u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4147 u14 14) u78 78),(R Z7723 u28 28),(R u65 Z227 65)⟩,⟨Z1347,(R (R Z5182 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2225,Z5978,Z2225,Z2225⟩,⟨Z3009,(R (R Z6855 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R u12 Z519 12),Z4302,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1484 93),Z5276,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),(R Z6191 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3237,(R (R (R Z7117 u64 64) u88 88) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z931,Z4586,Z931,Z931⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5437,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6474 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3564,(R (R Z7331 u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3852,(R (R (R Z7635 u28 28) u88 88) u104 104),(R u1 Z43 1)⟩,⟨Z1174,(R (R Z5123 u14 14) u78 78),Z1174,Z1174⟩,⟨(R u39 Z1996 39),(R Z5691 u106 106),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2835,(R Z6719 u88 88),Z2835,Z2835⟩⟩,⟨⟨Z292,(R (R Z4171 u14 14) u78 78),(R (R (R Z7753 u44 44) u64 64) u128 128),Z292⟩,⟨(R Z1383 u28 28),Z5198,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2293 u76 76),Z6010,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3043,(R (R Z6931 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R u12 Z567 12),Z4356,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1501 29),Z5308,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),Z6254,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3333,Z7175,Z3333,Z3333⟩⟩,⟨⟨Z980,Z4722,Z980,Z980⟩,⟨(R Z1760 u106 106),Z5512,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 Z2670 116),(R (R (R Z6530 u28 28) u64 64) u128 128),(R u116 Z2670 116),(R u116 Z2670 116)⟩,⟨Z3614,(R (R Z7361 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3878,(R (R (R Z7659 u64 64) u88 88) u128 128),(R u1 Z90 1)⟩,⟨Z1210,(R (R (R Z5141 u14 14) u78 78) u106 106),Z1210,Z1210⟩,⟨Z2083,(R Z5736 u106 106),Z2083,Z2083⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z6795 u28 28),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z343,Z4198,(R (R (R Z7816 u64 64) u104 104) u128 128),Z343⟩,⟨Z1407,Z5223,Z1407,Z1407⟩,⟨(R u109 Z2318 109),Z6066,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u116 Z3086 116),(R (R Z7000 u64 64) u128 128),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z750,Z4422,Z750,Z750⟩,⟨(R u29 Z1556 29),Z5350,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2518 113),Z6368,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3434,(R Z7238 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u116 Z1025 116),(R (R Z5071 u14 14) u78 78),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1822,Z5550,Z1822,Z1822⟩,⟨(R u113 Z2720 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3656,(R (R Z7501 u28 28) u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4130 u14 14) u78 78),(R (R Z7690 u28 28) u44 44),(R u65 Z128 65)⟩,⟨Z1304,(R (R Z5159 u14 14) u78 78),Z1304,Z1304⟩,⟨(R Z2162 u44 44),(R Z5847 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2976,(R (R (R Z6828 u64 64) u88 88) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u12 Z462 12),Z4250,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R Z1460 u76 76),Z5244,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2337 45),Z6130,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3179 u64 64),(R (R Z7067 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4502,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),(R Z5399 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2555 113),(R Z6422 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3501,(R Z7267 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z1095,(R (R Z5088 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u109 Z1905 109),(R Z5591 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,(R Z6610 u104 104),Z2770,Z2770⟩,⟨Z3713,(R (R (R Z7545 u64 64) u104 104) u128 128),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,(R Z7589 u104 104),(R u65 Z30 65)⟩,⟨Z1146,(R (R Z5110 u14 14) u78 78),Z1146,Z1146⟩,⟨(R Z1972 u104 104),Z5645,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u39 Z2797 39),Z6676,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z247,(R (R Z4152 u14 14) u78 78),(R (R (R Z7732 u28 28) u64 64) u128 128),Z247⟩,⟨Z1353,(R (R Z5186 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2237,(R Z5986 u28 28),Z2237,Z2237⟩,⟨Z3028,(R Z6860 u104 104),Z3028,Z3028⟩⟩,⟨⟨Z550,Z4310,Z550,Z550⟩,⟨(R u93 Z1488 93),Z5282,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),(R Z6202 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3260 u128 128),(R (R (R Z7127 u28 28) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z936,Z4616,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5450,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2617 113),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3570,(R Z7341 u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R (R Z7641 u28 28) u88 88),(R u65 Z63 65)⟩,⟨Z1193,(R (R Z5127 u14 14) u78 78),Z1193,Z1193⟩,⟨(R u39 Z2003 39),Z5699,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2839 u103 103),(R Z6740 u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z4176 u14 14) u78 78),(R Z7772 u104 104),(R u39 Z315 39)⟩,⟨Z1389,Z5204,Z1389,Z1389⟩,⟨(R u45 Z2299 45),(R (R Z6026 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3047,(R (R Z6958 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4366,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R u29 Z1507 29),Z5313,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),Z6274,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3351,(R (R Z7187 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z985,(R (R Z5058 u14 14) u78 78),Z985,Z985⟩,⟨Z1765,Z5523,Z1765,Z1765⟩,⟨(R u116 Z2674 116),Z6534,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3618,(R Z7372 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R (R (R (R Z7666 u64 64) u88 88) u104 104) u128 128),(R u1 Z100 1)⟩,⟨Z1219,(R (R Z5145 u14 14) u78 78),Z1219,Z1219⟩,⟨(R u109 Z2121 109),Z5748,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4206,(R (R (R Z7829 u44 44) u64 64) u128 128),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1411,(R Z5228 u106 106),Z1411,Z1411⟩,⟨(R u109 Z2322 109),Z6082,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u116 Z3093 116),(R (R Z7009 u44 44) u104 104),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4444 u106 106),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1566 29),Z5373,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,Z6388,Z2522,Z2522⟩,⟨Z3462,(R Z7243 u28 28),Z3462,Z3462⟩⟩,⟨⟨(R u116 Z1035 116),(R (R Z5075 u14 14) u78 78),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1846,Z5556,Z1846,Z1846⟩,⟨Z2748,(R Z6574 u44 44),Z2748,Z2748⟩,⟨Z3677,(R (R (R Z7511 u64 64) u88 88) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4134 u14 14) u78 78),(R (R (R Z7696 u28 28) u64 64) u128 128),Z141⟩,⟨Z1327,(R (R Z5163 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2209,Z5854,Z2209,Z2209⟩,⟨Z2987,(R (R Z6832 u28 28) u44 44),Z2987,Z2987⟩⟩,⟨⟨(R u12 Z475 12),Z4262,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1465 u76 76),(R Z5251 u106 106),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z6140 u104 104),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3183,Z7086,Z3183,Z3183⟩⟩,⟨⟨Z907,Z4518,Z907,Z907⟩,⟨(R (R Z1627 u16 16) u28 28),Z5408,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2575,Z6438,Z2575,Z2575⟩,⟨Z3528,(R (R (R Z7277 u44 44) u64 64) u128 128),Z3528,Z3528⟩⟩,⟨⟨Z1108,(R (R Z5092 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1924,Z5602,Z1924,Z1924⟩,⟨Z2774,(R (R (R Z6625 u64 64) u104 104) u128 128),Z2774,Z2774⟩,⟨Z3719,(R (R Z7565 u64 64) u128 128),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39317 ok39317)
