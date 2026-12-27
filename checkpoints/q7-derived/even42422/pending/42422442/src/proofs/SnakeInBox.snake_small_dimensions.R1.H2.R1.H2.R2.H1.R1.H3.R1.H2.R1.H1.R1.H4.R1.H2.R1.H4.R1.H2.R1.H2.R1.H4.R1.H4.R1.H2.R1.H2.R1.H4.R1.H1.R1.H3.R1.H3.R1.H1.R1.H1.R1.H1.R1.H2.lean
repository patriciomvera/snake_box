import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s36277 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 882787995705966614) (lf 57349)) (node (lf 130304007577771) (lf 123157516910646) (lf 130304007577771) (lf 130304007577771)) (node (lf 119310502125705) (lf 8265060184905422045248) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104396091621) (lf 1130533262130511942) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13490004103) (lf 3408255) (lf 9076843009546522525732) (lf 13490004103)) (node (lf 12282388627) (lf 9297933719155262193694) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509764628) (lf 882790748243132424) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 112434676557187077582389300) (lf 8707601867903835865096) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 98966046916740) (lf 100066497314856) (lf 14497022032) (lf 98966046916740)) (node (lf 499763) (lf 1080969471201902632) (lf 499763) (lf 499763)) (node (lf 138553499295948) (lf 16845488142) (lf 138553499295948) (lf 138553499295948)) (node (lf 136904835801273) (lf 9076536751577721241612) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88255274414894044026257412) (lf 109961766567966) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028284) (lf 7896026214343152943150) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443547813) (lf 1062940781927301158) (lf 16443547813) (lf 16443547813)) (node (lf 3408159) (lf 972867689397911572) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 8707908120375079010326) (lf 7158066364012550996100)) (node (lf 1433647) (lf 117661166649416) (lf 1433647) (lf 1433647)) (node (lf 1925323) (lf 9371864833728054919240) (lf 1925323) (lf 1925323)) (node (lf 17114734827) (lf 138004280311912) (lf 17114734827) (lf 17114734827))) (node (node (lf 13758734477) (lf 12080930868) (lf 972886382303821862) (lf 13758734477)) (node (lf 103916265447589) (lf 8264961087021922041886) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571270) (lf 10402988040) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440377431) (lf 8560081958509419560968) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 118209782145171) (lf 864785697394393132) (lf 9076689904751377694788) (lf 118209782145171)) (node (lf 1564843) (lf 138546787287080) (lf 1564843) (lf 1564843)) (node (lf 17114587295) (lf 1130533258775068692) (lf 17114587295) (lf 17114587295)) (node (lf 14020088513050675347516) (lf 891789697402585100) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88859811120682653817520134) (lf 688168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 1135002771931168814) (lf 1663171) (lf 1663171)) (node (lf 1892519) (lf 138003206242352) (lf 1892519) (lf 1892519)) (node (lf 3457321) (lf 1044936278552674324) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 7305703376888051138596) (lf 10000375941)) (node (lf 7010555477762724118670) (lf 16643981396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1062970472097464516) (lf 9372026965513663807564) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1974385) (lf 1130537662727225452) (lf 1974385) (lf 1974385))) (node (node (lf 11745353871) (lf 14362632278) (lf 118759605272624) (lf 11745353871)) (node (lf 11437260579116744491030) (lf 9371909846634584522782) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 761939) (lf 1130512367516958732) (lf 761939) (lf 761939)) (node (lf 140204444672183) (lf 972886380290555912) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1269787) (lf 1144009973803499566) (lf 118760544010310) (lf 1269787)) (node (lf 8389107757) (lf 810742496564248620) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 10403102742) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 6051207674188580175886) (lf 3162371) (lf 3162371))) (node (node (lf 57727649128485) (lf 131952938975276) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026932878448541828) (lf 7896125296833490157620) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835915977) (lf 127555698122856) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359031) (lf 9932767252) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764917767) (lf 3408249) (lf 9002893903664964468772) (lf 4764917767)) (node (lf 11879702701) (lf 139654620758136) (lf 11879702701) (lf 11879702701)) (node (lf 12396716473473078755400) (lf 9372081032898448162936) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16443662547) (lf 7231790284410349322248) (lf 16443662547) (lf 16443662547))) (node (node (lf 11879424137) (lf 17047249022) (lf 1044953872617766960) (lf 11879424137)) (node (lf 7010591510958326464662) (lf 864786790262095912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 738675560569667598) (lf 1728715) (lf 1728715)) (node (lf 9372058511608756486326) (lf 78074720927756) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1843359) (lf 963880277192015907) (lf 1062977062656868432) (lf 1843359)) (node (lf 4228243487) (lf 9371864818334892130348) (lf 4228243487) (lf 4228243487)) (node (lf 7852597349) (lf 1107975678689460260) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 107761669537806) (lf 3227913) (lf 3227913))) (node (node (lf 11745452171) (lf 100067638165556) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 9371846809433940754486) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 1130531062973005892) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 90170020102166) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 107762206408726) (lf 1106053)) (node (lf 97318390243469) (lf 139650191573046) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595131529) (lf 8265105220901695832128) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091565) (lf 16845946950) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11476770955) (lf 3539327) (lf 972874287675736102) (lf 11476770955)) (node (lf 1482805) (lf 7527055295275178770462) (lf 1482805) (lf 1482805)) (node (lf 12617996332616565440534) (lf 1130512367248523272) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664576181) (lf 828753600028393480) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 112155286634531) (lf 127557845844072) (lf 1237015)) (node (lf 516147) (lf 963880277192015912) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 792718756500865044) (lf 6510338079) (lf 6510338079)) (node (lf 1121531562716496056) (lf 828759097855049740) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 125906229436549) (lf 123155906297886) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575609) (lf 7527136368864564609070) (lf 12953575609) (lf 12953575609)) (node (lf 7986815079) (lf 1107976778201088038) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 828753600833699860) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 135249997512726) (lf 2483101701)) (node (lf 25841409253391) (lf 138551887888456) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921869) (lf 9372026963314640552008) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974503) (lf 1769627) (lf 1974503) (lf 1974503))) (node (node (lf 25840603750411) (lf 12886237248) (lf 1044926379995037734) (lf 25840603750411)) (node (lf 134702591025301) (lf 8855337962174994251806) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 698139315498287116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827109511223) (lf 101164197216264) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118209782145159) (lf 1080958479508570156) (lf 1062957271447371844) (lf 118209782145159)) (node (lf 1466523) (lf 1144031961552699432) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 738675561106538518) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139104664527069) (lf 118756651696140) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 819750800901554310) (lf 16643981352) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 46734412128261) (lf 9298167915131978907694) (lf 46734412128261) (lf 46734412128261)) (node (lf 1908841) (lf 1130533260654116912) (lf 1908841) (lf 1908841)) (node (lf 3457325) (lf 7305793440084505690132) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 96768029491236) (lf 13221666949)) (node (lf 62125695688749) (lf 131955757547606) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854107422429315212) (lf 1117010363385823316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454063665) (lf 16510050422) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11745222795) (lf 15033720928) (lf 882802289357127728) (lf 11745222795)) (node (lf 11437512784544503480342) (lf 9150666011339979096094) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1007711) (lf 138003205947404) (lf 1007711) (lf 1007711)) (node (lf 140204310421719) (lf 1044909887320621064) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1269899) (lf 1080962877555081268) (lf 13288210502) (lf 1269899)) (node (lf 12685058221) (lf 7896026213243641315372) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 792723704772952100) (lf 1876131) (lf 1876131)) (node (lf 3227907) (lf 6493992582353198022670) (lf 3227907) (lf 3227907))) (node (node (lf 10920940888539839889416) (lf 98967723868206) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12027736542807803314182) (lf 8265105214304626065460) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136905372803273) (lf 1507483) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359035) (lf 14496727060) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3539321) (lf 8560181053094384680996) (lf 11208302727)) (node (lf 16174686383) (lf 864777994169024542) (lf 16174686383) (lf 16174686383)) (node (lf 1513271053890756680) (lf 1130480481410842632) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16309182643) (lf 8559955857719852957704) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 878297595452440606) (lf 127555160834096) (lf 1204243)) (node (lf 9076653869361651826838) (lf 918833285130780712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1663131) (lf 101165472792590) (lf 1663131) (lf 1663131)) (node (lf 206716307161204) (lf 6124994649384040972300) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 319523) (lf 117653516222531) (lf 15838576720) (lf 319523)) (node (lf 12953575599) (lf 9371909854331165917228) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 1130500274633703462) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 127552879132686) (lf 3244301) (lf 3244301))) (node (node (lf 26941055131685) (lf 12080283700) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453641) (lf 9298077847537477845046) (lf 44535120453641) (lf 44535120453641)) (node (lf 68727060930637) (lf 1130537660042870852) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342661) (lf 9076545764274534137878) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 108861718052886) (lf 1597573)) (node (lf 130304812884133) (lf 117660629778496) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044945627757707400) (lf 8855446067257749012544) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307497500845) (lf 129752774836304) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1207006482449645572) (lf 1335336) (lf 96768163708966) (lf 1207006482449645572)) (node (lf 11363464594523139899412) (lf 8855220868584682405918) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 119311441748167) (lf 118757658787848) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664461493) (lf 8560036922513145774088) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2080563207) (lf 123156241842216) (lf 1062977067757174888) (lf 2080563207)) (node (lf 417835) (lf 112155823800360) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 1130511268542185492) (lf 15101321431) (lf 15101321431)) (node (lf 1040507) (lf 96766418878476) (lf 1040507) (lf 1040507))) (node (node (lf 1026919682161262724) (lf 139648580960286) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953526449) (lf 9298023799943902789678) (lf 12953526449) (lf 12953526449)) (node (lf 7986798631) (lf 101166882185264) (lf 7986798631) (lf 7986798631)) (node (lf 3260709) (lf 7231916391796985692180) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 7305658340891777351716) (lf 4630618117)) (node (lf 11142112670088899674126) (lf 123158993305676) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 59928820162573) (lf 1008918473160163404) (lf 59928820162573) (lf 59928820162573)) (node (lf 2089195) (lf 1130533264412213352) (lf 2089195) (lf 2089195))) (node (node (lf 1215997190170861578) (lf 13422362691) (lf 8707908129171172032550) (lf 1215997190170861578)) (node (lf 9002857885867424759972) (lf 8265060166213724373022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043081) (lf 747682759690207244) (lf 136903762043081) (lf 136903762043081)) (node (lf 69826975162455) (lf 12349145096) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 963870385950048390) (lf 810743601377476654) (lf 1044953873959944260) (lf 963870385950048390)) (node (lf 2056347) (lf 1117024657037197352) (lf 2056347) (lf 2056347)) (node (lf 15101305049) (lf 101165472858134) (lf 15101305049) (lf 15101305049)) (node (lf 1139548160517701820) (lf 1044953870201847820) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8486322024707295297670) (lf 98967589650476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943859833552900) (lf 9372080992216517935150) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500509225) (lf 11812429872) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244337) (lf 107762072190996) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1006706695) (lf 3375473) (lf 1044936279626416164) (lf 1006706695)) (node (lf 35737416605737) (lf 131956428636256) (lf 35737416605737) (lf 35737416605737)) (node (lf 1663119) (lf 9371954913417183887446) (lf 1663119) (lf 1663119)) (node (lf 13577312604388730732592) (lf 828739306377019400) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11745353871) (lf 16107044931) (lf 972886382974910512) (lf 11745353871)) (node (lf 105015777091751) (lf 9372080983420424912926) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810643) (lf 1130533258238197772) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 1062968268442927112) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10551960982613777399830) (lf 963877534855512118) (lf 9076843028238220197958) (lf 10551960982613777399830)) (node (lf 1564735) (lf 8265006130714777223212) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 1130511269615927332) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 972867688995258382) (lf 3350935) (lf 3350935))) (node (node (lf 3154485291) (lf 112161863598126) (lf 3154485291) (lf 3154485291)) (node (lf 15503794375) (lf 7896071254737473241142) (lf 15503794375) (lf 15503794375)) (node (lf 1117020816129425608) (lf 891820488761327684) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3350935) (lf 6125057705276382412822) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3391869) (lf 108862657576996) (lf 13355835527)) (node (lf 16174817457) (lf 1116979577059868702) (lf 16174817457) (lf 16174817457)) (node (lf 14430134419) (lf 1130493675550572552) (lf 14430134419) (lf 14430134419)) (node (lf 68727329415221) (lf 972859992011096072) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161191059) (lf 963877533244899358) (lf 107764488208452) (lf 14161191059)) (node (lf 136902151184567) (lf 1135006070465789992) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321741) (lf 85221681266702) (lf 6510321741) (lf 6510321741)) (node (lf 136905775554777) (lf 82472767504396) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1368227) (lf 1144031966183538774) (lf 16376332404) (lf 1368227)) (node (lf 12819292319) (lf 9371954890327439704108) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 891803996086911014) (lf 15906709733) (lf 15906709733)) (node (lf 3293455) (lf 6493929535256949604372) (lf 3293455) (lf 3293455))) (node (node (lf 59926403915789) (lf 136351522422836) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 9150593966940080570422) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 16845930564) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293511) (lf 8560081966206000955414) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 10066984982) (lf 1597575)) (node (lf 8707655931444491223180) (lf 138551351017536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7181279307) (lf 9298239982621621616704) (lf 7181279307) (lf 7181279307)) (node (lf 8855504637150434525356) (lf 135250333057104) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11610988683) (lf 13087637548) (lf 1062950678270148646) (lf 11610988683)) (node (lf 101716973740197) (lf 8264952079822667284510) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 1062934733338279944) (lf 119311441649815) (lf 119311441649815)) (node (lf 1117027414004498612) (lf 828759097586614280) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5838921751) (lf 783720904101576748) (lf 16510287990) (lf 5838921751)) (node (lf 1548459) (lf 1135019264605519912) (lf 1548459) (lf 1548459)) (node (lf 17114587351) (lf 118757658886164) (lf 17114587351) (lf 17114587351)) (node (lf 2056435) (lf 1062950676525318156) (lf 2056435) (lf 2056435))) (node (node (lf 56628003282983) (lf 12214255656) (lf 56628003282983) (lf 56628003282983)) (node (lf 614467) (lf 9298077843139431333934) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 891809493645049904) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 882806691967041556) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3195235) (lf 9002758795676143108132) (lf 9463472261)) (node (lf 11745452199) (lf 139651667968076) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 8855446073854818779212) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114652847) (lf 1130538761970434152) (lf 17114652847) (lf 17114652847))) (node (node (lf 1171595) (lf 13691805772) (lf 135251071254566) (lf 1171595)) (node (lf 9002857885867424645268) (lf 1080950779504394270) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136354006221000) (lf 101165472776204) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905775538391) (lf 8560172030501967134728) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 153933104447496) (lf 900827139535339566) (lf 9076843027138708570180) (lf 153933104447496)) (node (lf 4362575917) (lf 6715398563727063498796) (lf 4362575917) (lf 4362575917)) (node (lf 876647) (lf 85222218137622) (lf 876647) (lf 876647)) (node (lf 14093884496544902398014) (lf 129751768203276) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 26940786663433) (lf 112161729380396) (lf 26940786663433) (lf 26940786663433)) (node (lf 1026932878649893058) (lf 8265006135112823734324) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 108807751488355205487591464) (lf 108864000450630) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424565) (lf 118757188567060) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543626759) (lf 3277173) (lf 7305793448880598712356) (lf 1543626759)) (node (lf 11216124826914795126824) (lf 136355548954736) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 53331750395977) (lf 9298240000213807661152) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057856689) (lf 76974940848136) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1171593) (lf 16912449603) (lf 1044931877553176624) (lf 1171593)) (node (lf 135802102669479) (lf 94563637493800) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827027) (lf 1130538755796418572) (lf 1827027) (lf 1827027)) (node (lf 9372063017957968363702) (lf 127552476479496) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14966579351) (lf 1008911880586788928) (lf 129756868477008) (lf 14966579351)) (node (lf 8523358271) (lf 918828887621337132) (lf 8523358271) (lf 8523358271)) (node (lf 1990819) (lf 1044925283906158628) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 90169483231246) (lf 3547567) (lf 3547567))) (node (node (lf 7181033515) (lf 131953073193006) (lf 7181033515) (lf 7181033515)) (node (lf 14430036103) (lf 7527172402059630149686) (lf 14430036103) (lf 14430036103)) (node (lf 1941739) (lf 118760409694235) (lf 1941739) (lf 1941739)) (node (lf 3473729) (lf 7305649325995941199894) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 1098997067341004836) (lf 7305658333200028598407)) (node (lf 92487031301390908245950482) (lf 7084324430306089467934) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308438262509879364) (lf 1130500272620437512) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727329300565) (lf 828752500516749320) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1220629) (lf 94568939094056) (lf 1107993272821661764) (lf 1220629)) (node (lf 136351858475188) (lf 1008906378532012072) (lf 136351858475188) (lf 136351858475188)) (node (lf 8389369933) (lf 1130531059349127182) (lf 8389369933) (lf 8389369933)) (node (lf 136905775325369) (lf 7231862344203410636812) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 29140078370853) (lf 95668115193886) (lf 135255768875116) (lf 29140078370853)) (node (lf 17114325151) (lf 9372080991117006307372) (lf 17114325151) (lf 17114325151)) (node (lf 16443613413) (lf 118758397141030) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 6493992585651732906004) (lf 3424537) (lf 3424537))) (node (node (lf 90673421238059478307651596) (lf 109963377180726) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119310502125765) (lf 9372026953419035902006) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057873069) (lf 118760544624710) (lf 132507057873069) (lf 132507057873069)) (node (lf 3539273) (lf 101165136740374) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 90117) (lf 3244369) (lf 972885281718435862) (lf 90117)) (node (lf 95119232770189) (lf 131953610063926) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147913) (lf 9150503900445091135552) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057823949) (lf 1130537660177088582) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13490004101) (lf 3441023) (lf 127554355527716) (lf 13490004101)) (node (lf 16308953267) (lf 9371720695450234617886) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 1130511267736879112) (lf 1761367) (lf 1761367)) (node (lf 112434528969722038816768052) (lf 9002749773083725561864) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10000416900) (lf 109955994943523) (lf 127555697705040) (lf 10000416900)) (node (lf 499755) (lf 1116998268757737512) (lf 499755) (lf 499755)) (node (lf 1826911) (lf 738675560972320788) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933528) (lf 90169349013516) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 99517413499013) (lf 112160789856286) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702576) (lf 8264961095818015064110) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15369543845) (lf 1130533259983028262) (lf 15369543845) (lf 15369543845)) (node (lf 3440927) (lf 8560027921910960783380) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3490139) (lf 127553416003606) (lf 1089541)) (node (lf 26941189349415) (lf 123158724870216) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663115) (lf 963880277192114248) (lf 1663115) (lf 1663115)) (node (lf 1974507) (lf 129756868862060) (lf 1974507) (lf 1974507))) (node (node (lf 112711552835717) (lf 12080144436) (lf 8560181054193896308774) (lf 112711552835717)) (node (lf 103916265447573) (lf 7896071241543333707806) (lf 103916265447573) (lf 103916265447573)) (node (lf 8191327264458147414166) (lf 16845438984) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440377399) (lf 9002803816279254106120) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 100615985488007) (lf 918828892922937388) (lf 108864805060676) (lf 100615985488007)) (node (lf 1564827) (lf 1008923970718318632) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 1098963531162615828) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675216444) (lf 972886380558991372) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88859811120685952352403462) (lf 14362001448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 8265105211006091182126) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1044931880975925296) (lf 16577781959) (lf 16577781959)) (node (lf 3506473) (lf 1062950677062189076) (lf 3506473) (lf 3506473)))) (node (node (node (lf 11074117765) (lf 3211625) (lf 972874287541518372) (lf 11074117765)) (node (lf 1450033) (lf 16912449620) (lf 1450033) (lf 1450033)) (node (lf 990904631520952460) (lf 9372062994310682837068) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722695761) (lf 15838961772) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302671) (lf 14362001475) (lf 1044936280431722544) (lf 1302671)) (node (lf 11437512784544503578662) (lf 8855446048566051340318) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1007709) (lf 85221547048972) (lf 1007709) (lf 1007709)) (node (lf 136905775440087) (lf 8560181037701221892104) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 253979) (lf 819754099167117364) (lf 1044943972181082182) (lf 253979)) (node (lf 12953559221) (lf 9297969755648862617644) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 16845553686) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 972859992413749262) (lf 3187075) (lf 3187075))) (node (node (lf 57727112224777) (lf 136350985551916) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 8265060178308352278580) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 138004280049768) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408183) (lf 1044953870738718740) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 9076680879959936892964) (lf 4765048839)) (node (lf 132503030849709) (lf 139654889193596) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513262256791060552) (lf 96767426125872) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16443662515) (lf 7305577260705321746440) (lf 16443662515) (lf 16443662515))) (node (node (lf 1450125) (lf 89620801191966) (lf 1062968271127281712) (lf 1450125)) (node (lf 9076653869361651925158) (lf 900815587817930792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 747682759824424974) (lf 2056403) (lf 2056403)) (node (lf 2039929) (lf 8559955859918876213260) (lf 2039929) (lf 2039929))) (node (node (lf 1843393) (lf 1144024269602144328) (lf 1099005860212703312) (lf 1843393)) (node (lf 8523341871) (lf 1080958476085788716) (lf 8523341871) (lf 8523341871)) (node (lf 7047258181) (lf 11007123492) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 108861181181966) (lf 3293449) (lf 3293449))) (node (node (lf 15772016811) (lf 105565196386356) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 7896125297933001785398) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930667) (lf 1062957274601717828) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195205) (lf 6494001593950499291158) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 891795194960723990) (lf 1138821)) (node (lf 130304007577765) (lf 109964048269376) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906121) (lf 8855401031261475225664) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057627309) (lf 14496784464) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11476787339) (lf 10940039198) (lf 8560081975002093977638) (lf 11476787339)) (node (lf 64324987412517) (lf 783713202218582046) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104422856248672278) (lf 85221278613512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028069) (lf 7305658325498614562824) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2080563219) (lf 112163272884264) (lf 129756869099628) (lf 2080563219)) (node (lf 516139) (lf 1117002666804314152) (lf 516139) (lf 516139)) (node (lf 8523604055) (lf 101165002088468) (lf 8523604055) (lf 8523604055)) (node (lf 1121530463204868280) (lf 7305703363693911605260) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 810742502000967812) (lf 131951999451166) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575601) (lf 864786791604420654) (lf 12953575601) (lf 12953575601)) (node (lf 7047274567) (lf 1130538757541249062) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 747678907372978196) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 6494001601647080685604) (lf 4630585349)) (node (lf 34637770711055) (lf 139651399532616) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551710789) (lf 9298276015816687157320) (lf 59928551710789) (lf 59928551710789)) (node (lf 2089201) (lf 1769595) (lf 2089201) (lf 2089201))) (node (node (lf 9961448981879698046982) (lf 12885450816) (lf 11140726822) (lf 9961448981879698046982)) (node (lf 103915996881045) (lf 9150485867354883948574) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 1130484879725854732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440148023) (lf 118759604944904) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 819742003734659206) (lf 1116987276527599660) (lf 1098986069003206724) (lf 819742003734659206)) (node (lf 2056371) (lf 1080987063388209192) (lf 2056371) (lf 2056371)) (node (lf 193520556818512) (lf 747682760361295894) (lf 193520556818512) (lf 193520556818512)) (node (lf 1139548161054703836) (lf 1044912086343876620) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1035927981531652258) (lf 16912449576) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926090784102505085681668) (lf 9371954891426951331886) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642313) (lf 1098975076504469552) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359023) (lf 882786896194338836) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221798021) (lf 3359083) (lf 882806693040783396) (lf 13221798021)) (node (lf 35737416622121) (lf 136353804124246) (lf 35737416622121) (lf 35737416622121)) (node (lf 1062970472097415308) (lf 1144031961552699476) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1657386792527921200) (lf 16846340214) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 96217938911367) (lf 15033172035) (lf 972885283463266352) (lf 96217938911367)) (node (lf 101717107957927) (lf 9298239963929923944478) (lf 101717107957927) (lf 101717107957927)) (node (lf 778267) (lf 1044920335097200652) (lf 778267) (lf 778267)) (node (lf 140204310421687) (lf 1062924286098538504) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1302559) (lf 1116991674574110772) (lf 1044953874094161990) (lf 1302559)) (node (lf 16980091061) (lf 8264961094718503436332) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 1130500274499485732) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 828752500919402510) (lf 3293443) (lf 3293443))) (node (node (lf 10920940892388331929608) (lf 100067235512366) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 98531217821732469624815622) (lf 8855446060660679245876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063176) (lf 1507451) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391803) (lf 8707908119275567382548) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 8707755005684329529380) (lf 13355786375)) (node (lf 12953460909) (lf 900806791724859422) (lf 12953460909) (lf 12953460909)) (node (lf 12396716473473078755400) (lf 698136016694919176) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9224480056519836713138) (lf 8707529810309797806088) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 810737553727979550) (lf 129754184122416) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 98961684070440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 882790748645785614) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1693419988264583272) (lf 828744804203675660) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 352291) (lf 136350381572180) (lf 1062977069904658536) (lf 352291)) (node (lf 12953575583) (lf 8855446056262632734764) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 101166211096614) (lf 7852564549) (lf 7852564549)) (node (lf 3162383) (lf 134149948997646) (lf 3162383) (lf 3162383))) (node (node (lf 26941055082509) (lf 117659824472116) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 9371864823832450269238) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930605) (lf 1107993270875504708) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162439) (lf 91269531746326) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 118757322784790) (lf 1138823)) (node (lf 130303739076749) (lf 123158187999296) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296258696) (lf 9150593972437638709312) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104127393965) (lf 138004547862608) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9887797121270128132100) (lf 548904) (lf 101166210482214) (lf 9887797121270128132100)) (node (lf 11363716799950764785700) (lf 9297942726354516951070) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804250415315) (lf 138003205914632) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135043461982863588) (lf 8707610875103090622472) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3691241495) (lf 136350381572136) (lf 15570763880) (lf 3691241495)) (node (lf 94905178124558540946620442) (lf 1008918473160097832) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843423) (lf 891797948303196180) (lf 1843423) (lf 1843423)) (node (lf 1007723) (lf 882806691430170636) (lf 1007723) (lf 1007723))) (node (node (lf 8412526040113556504708) (lf 11543085096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118384) (lf 918829987132964910) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6912794663) (lf 138001058758704) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 792714903646765076) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 972868789983297572) (lf 2483200005)) (node (lf 11142112670088899641358) (lf 131955086458956) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 59928551661581) (lf 1135019264605585484) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114685615) (lf 1099005862830047336) (lf 17114685615) (lf 17114685615))) (node (node (lf 1215997190170861574) (lf 13423370312) (lf 127554489745446) (lf 1215997190170861574)) (node (lf 9002857885867424759956) (lf 8855355976573503766558) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930377) (lf 1130494775330652172) (lf 136904298930377) (lf 136904298930377)) (node (lf 69826975162423) (lf 7305793433487435923464) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 963870386419851398) (lf 819750800632234030) (lf 1062968272469459012) (lf 963870386419851398)) (node (lf 9224227824150015983770) (lf 1144046255204073512) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709958095064) (lf 882790749182656534) (lf 123709958095064) (lf 123709958095064)) (node (lf 9335178535360133824700) (lf 1062968268711362572) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 26940786663461) (lf 100067101294636) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907840344261) (lf 7084369478396991160372) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751488355205487820872) (lf 16845766704) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3277107) (lf 891794095449096212) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1543577607) (lf 3408241) (lf 1062950678135930916) (lf 1543577607)) (node (lf 62125695672361) (lf 136354475212896) (lf 62125695672361) (lf 62125695672361)) (node (lf 1827015) (lf 9150666042126304673878) (lf 1827015) (lf 1827015)) (node (lf 16175177961) (lf 7305541231908302716936) (lf 16175177961) (lf 16175177961))) (node (node (lf 9597722761) (lf 16644333688) (lf 8707755012281399296048) (lf 9597722761)) (node (lf 105015777091735) (lf 783720896249823272) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810635) (lf 1098963530625744908) (lf 1810635) (lf 1810635)) (node (lf 140204310192311) (lf 1098997065461956616) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10551960982613777399822) (lf 1116992774085738550) (lf 127556637229126) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 8855301941074556616748) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 891802896575283236) (lf 1990891) (lf 1990891)) (node (lf 3416479) (lf 8560027918612425900046) (lf 3416479) (lf 3416479))) (node (node (lf 3020251147) (lf 11677630510) (lf 3020251147) (lf 3020251147)) (node (lf 13490512007) (lf 8265006136212335362102) (lf 13490512007) (lf 13490512007)) (node (lf 1117024664621465800) (lf 1130512371275055172) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3375425) (lf 6493992586751244533782) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11006509092) (lf 11208417415)) (node (lf 1080969475564880044) (lf 1134993975837786142) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16309182611) (lf 747682759421771784) (lf 16309182611) (lf 16309182611)) (node (lf 68727597867093) (lf 8707538817509052563464) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013723795) (lf 1080971123556745246) (lf 118760410644548) (lf 12013723795)) (node (lf 136902151184565) (lf 864791188308672552) (lf 136902151184565) (lf 136902151184565)) (node (lf 8389402717) (lf 118757658837006) (lf 8389402717) (lf 8389402717)) (node (lf 136905775554745) (lf 6125057699778824273932) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1400995) (lf 1135043456478969976) (lf 16510550134) (lf 1400995)) (node (lf 17114325175) (lf 9150666019036560490540) (lf 17114325175) (lf 17114325175)) (node (lf 16443580645) (lf 1130512369261789222) (lf 16443580645) (lf 16443580645)) (node (lf 3326223) (lf 828744804740546580) (lf 3326223) (lf 3326223))) (node (node (lf 90671650296583557193433100) (lf 138550545711156) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874249) (lf 9298167919530025418806) (lf 57729796874249) (lf 57729796874249)) (node (lf 110016382146554406048989228) (lf 108862053679174) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3342663) (lf 9076590800270807924758) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204363) (lf 3539287) (lf 1044953870872936470) (lf 1204363)) (node (lf 8707709976289488486540) (lf 139650862661696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679563) (lf 9298276011418640646208) (lf 1679563) (lf 1679563)) (node (lf 9298240007368015970476) (lf 1269840) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13758472331) (lf 11678277678) (lf 12349390886) (lf 13758472331)) (node (lf 101716973740181) (lf 7084369466302363254814) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 1130533257969762312) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513980596) (lf 7231916385199915925512) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47832447049751) (lf 878297596391964716) (lf 891820483728162884) (lf 47832447049751)) (node (lf 1548443) (lf 1144026463994478632) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 1044920335634071572) (lf 14967038111) (lf 14967038111)) (node (lf 2056427) (lf 12349177868) (lf 2056427) (lf 2056427))) (node (node (lf 30239321546759) (lf 12885426216) (lf 30239321546759) (lf 30239321546759)) (node (lf 680003) (lf 9371864819434403758126) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 1130512369932877872) (lf 15638257831) (lf 15638257831)) (node (lf 3227943) (lf 891813891221798932) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3260771) (lf 91270471270436) (lf 10000343173)) (node (lf 11745452175) (lf 14362001492) (lf 11745452175) (lf 11745452175)) (node (lf 130306960629957) (lf 9150593979034708475980) (lf 130306960629957) (lf 130306960629957)) (node (lf 1892527) (lf 15570526312) (lf 1892527) (lf 1892527))) (node (node (lf 10671480967) (lf 1335380) (lf 882806693846089776) (lf 10671480967)) (node (lf 1499191) (lf 1134993975838146590) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570696) (lf 138001058463756) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775538359) (lf 8707745983091911983112) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 18790662164) (lf 918841538044854318) (lf 127556503011396) (lf 18790662164)) (node (lf 8389140541) (lf 8264925065921484406828) (lf 8389140541) (lf 8389140541)) (node (lf 843843) (lf 118757658902550) (lf 843843) (lf 843843)) (node (lf 1720444884831944766) (lf 6051198666989325418510) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 57727649128487) (lf 11543412780) (lf 57727649128487) (lf 57727649128487)) (node (lf 918844288368394372) (lf 9150449850652492824628) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751488355205353373736) (lf 12349300816) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473717) (lf 1044916484390387732) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2617368583) (lf 3309941) (lf 972885282657959972) (lf 2617368583)) (node (lf 11216124835161333678124) (lf 138554572243056) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62127843418185) (lf 9372063005305799114848) (lf 62127843418185) (lf 62127843418185)) (node (lf 132506990739632) (lf 972855593964519432) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 11879440521) (lf 16913031292) (lf 1062946276331094064) (lf 11879440521)) (node (lf 135802102669463) (lf 1008900880973791272) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827019) (lf 16845471756) (lf 1827019) (lf 1827019)) (node (lf 9372063017957968232630) (lf 129751499767816) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12819095695) (lf 1080969474624847936) (lf 134154915053648) (lf 12819095695)) (node (lf 4228309039) (lf 7896125292435443646508) (lf 4228309039) (lf 4228309039)) (node (lf 8929278100447367282850) (lf 1130531060825522212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3383707) (lf 828759097989267470) (lf 3383707) (lf 3383707))) (node (node (lf 11745468587) (lf 136351119769646) (lf 11745468587) (lf 11745468587)) (node (lf 15503777927) (lf 7896107283534492270646) (lf 15503777927) (lf 15503777927)) (node (lf 15906726091) (lf 118760410406980) (lf 15906726091) (lf 15906726091)) (node (lf 3506497) (lf 972867689532129302) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 3539325) (lf 1108004266595762212) (lf 1122313)) (node (lf 12282405043) (lf 7527046288075924013086) (lf 12282405043) (lf 12282405043)) (node (lf 12544200348022960848916) (lf 101165472743432) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727329300533) (lf 7305649318299359805448) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3556941843) (lf 107213926793256) (lf 13154844740) (lf 3556941843)) (node (lf 136352328261814) (lf 1080963973643681832) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 1062934733740933134) (lf 15101305037) (lf 15101305037)) (node (lf 136905641238745) (lf 7305649320498383061004) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 55528357437477) (lf 98966650126366) (lf 55528357437477) (lf 55528357437477)) (node (lf 1581121) (lf 8264952088618760306734) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 138003206160422) (lf 15906676933) (lf 15906676933)) (node (lf 3490073) (lf 828752501322055700) (lf 3490073) (lf 3490073))) (node (node (lf 90673421238057828838834188) (lf 112162400469046) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595147973) (lf 7896107289032050409536) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639757) (lf 1044943975603830854) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391821) (lf 118759605059606) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90119) (lf 3293521) (lf 8560172038198548529174) (lf 90119)) (node (lf 130303739125925) (lf 136351656640566) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 1116998268757901376) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057823917) (lf 13288824902) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 109960357789828) (lf 3473791) (lf 828759099599880230) (lf 109960357789828)) (node (lf 16308920467) (lf 7084333437505344225310) (lf 16308920467) (lf 16308920467)) (node (lf 65426780905495) (lf 891787497707888648) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028083) (lf 90169080578056) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12080816274) (lf 109962102112296) (lf 129754720993360) (lf 12080816274)) (node (lf 499739) (lf 918844280247222312) (lf 499739) (lf 499739)) (node (lf 6510338135) (lf 747682760227078164) (lf 6510338135) (lf 6510338135)) (node (lf 1121531563521933496) (lf 6494001588452941152268) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 125906229502117) (lf 10603888670) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028272) (lf 9297978763947629002798) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074085041038983332) (lf 1098969578946330662) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473695) (lf 90169885884436) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3539291) (lf 129752439291926) (lf 872488965)) (node (lf 26941189349391) (lf 131954818023496) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 1080973869248577608) (lf 1679437) (lf 1679437)) (node (lf 16175161519) (lf 138004548747372) (lf 16175161519) (lf 16175161519))) (node (node (lf 918828891447050372) (lf 12215148598) (lf 108862791794726) (lf 918828891447050372)) (node (lf 101716973625493) (lf 8265006123018195828766) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 698136016963354636) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827109511271) (lf 96766150443016) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 118208171532423) (lf 918841537910636588) (lf 118760409792580) (lf 118208171532423)) (node (lf 2056383) (lf 1080981565829988392) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348688) (lf 1107970730417373204) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050138345532) (lf 8707754992490189996044) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100617059360903) (lf 15033172008) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 8855446057362144362542) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 1130531061630828592) (lf 16577781927) (lf 16577781927)) (node (lf 3375405) (lf 1098979474081218580) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221601413) (lf 3228009) (lf 8560081973902582349860) (lf 13221601413)) (node (lf 26941189365801) (lf 17046683732) (lf 26941189365801) (lf 26941189365801)) (node (lf 1062962225558880396) (lf 9372081008709192351820) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129722695729) (lf 16846258284) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1433743) (lf 14362894422) (lf 1062950678941237296) (lf 1433743)) (node (lf 11437512784544503578646) (lf 9150593953745941037086) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761883) (lf 137998105182220) (lf 761883) (lf 761883)) (node (lf 136905775440055) (lf 108860778528776) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1302683) (lf 98966985932852) (lf 1062958370958999622) (lf 1302683)) (node (lf 12953559213) (lf 7084369473998944649260) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 747687708499165220) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 82472901722126) (lf 3195139) (lf 3195139))) (node (node (lf 57727649128457) (lf 138550008840236) (lf 57727649128457) (lf 57727649128457)) (node (lf 56630687899719) (lf 1116991671688134708) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789388489) (lf 129754721378412) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424567) (lf 1062968269248233492) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 107763145932836) (lf 9597689991)) (node (lf 12953460911) (lf 774706000279437342) (lf 12953460911) (lf 12953460911)) (node (lf 1513271052884082760) (lf 2056219) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16577880275) (lf 666607517010395144) (lf 16577880275) (lf 16577880275))) (node (node (lf 1450121) (lf 774708756708950046) (lf 14496956464) (lf 1450121)) (node (lf 9076653869361651925142) (lf 1008901980485435432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728667) (lf 1130494775464869902) (lf 1728667) (lf 1728667)) (node (lf 66528440393833) (lf 81373255860236) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15033958558) (lf 112163272949836) (lf 1108013059601662032) (lf 15033958558)) (node (lf 8523341855) (lf 8265105209906579554348) (lf 8523341855) (lf 8523341855)) (node (lf 7047258149) (lf 16845668388) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 9530114062) (lf 3326217) (lf 3326217))) (node (node (lf 8633859947400709554314) (lf 109963242962996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 8265060179407863906358) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722712141) (lf 1130533261996294212) (lf 62129722712141) (lf 62129722712141)) (node (lf 3227973) (lf 828753600967917590) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 972886381230080022) (lf 1204357)) (node (lf 130304812916909) (lf 112163071557696) (lf 130304812916909) (lf 130304812916909)) (node (lf 1044953874296258756) (lf 9150548936441364922432) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104127590605) (lf 127553751547984) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7453250302387237781643) (lf 10603749406) (lf 9002803832771928522790) (lf 7453250302387237781643)) (node (lf 33538661720085) (lf 7895990176750040891422) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419007622332438) (lf 137997836746760) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104933028021) (lf 747672310303211528) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3691175955) (lf 5637693480) (lf 135254427238518) (lf 3691175955)) (node (lf 516123) (lf 1135017065582231592) (lf 516123) (lf 516123)) (node (lf 6376054815) (lf 101165472841748) (lf 6376054815) (lf 6376054815)) (node (lf 2056315) (lf 792710505600253964) (lf 2056315) (lf 2056315))) (node (node (lf 1026919682631049378) (lf 136350046027806) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953559225) (lf 7896071250339426730030) (lf 12953559225) (lf 12953559225)) (node (lf 7047274535) (lf 11141341222) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 972868788909555732) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 828753601907441700) (lf 1409392645)) (node (lf 11142112670088899674150) (lf 13690896460) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 59928820162629) (lf 9372081006510169096264) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114734767) (lf 2056408) (lf 17114734767) (lf 17114734767))) (node (node (lf 1215988393071165446) (lf 13087801408) (lf 1044953871946678310) (lf 1215988393071165446)) (node (lf 134702322458773) (lf 9371846796239801221150) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509769) (lf 698140415009931276) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975260759) (lf 1044936277747367944) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 963857191810515078) (lf 1135001675037114412) (lf 1107993268392165444) (lf 963857191810515078)) (node (lf 1400987) (lf 1117015860944044072) (lf 1400987) (lf 1400987)) (node (lf 193520556802128) (lf 1130494776001740822) (lf 193520556802128) (lf 193520556802128)) (node (lf 1139548161054703804) (lf 1062926485121794060) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1035923583015338118) (lf 17046683688) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681079912863791333380) (lf 9150666020136072118318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642281) (lf 1130537658700693552) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408175) (lf 972885281584218132) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7231862348606289805445) (lf 3195245) (lf 891813892295540772) (lf 7231862348606289805445)) (node (lf 62125695688745) (lf 138552827412566) (lf 62125695688745) (lf 62125695688745)) (node (lf 1663175) (lf 1144037459110920276) (lf 1663175) (lf 1663175)) (node (lf 1657386792527724592) (lf 5460866824533992112136) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10671480967) (lf 15033983072) (lf 107763951239216) (lf 10671480967)) (node (lf 101717107957911) (lf 9372026940224896368670) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608356753915930) (lf 1130531059214909452) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805995245751) (lf 9127460872) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10551816850382935736334) (lf 1135006073083625524) (lf 1062968272603676742) (lf 10551816850382935736334)) (node (lf 16980091053) (lf 7527136367765052981292) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 101166076878884) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 7231862345302922264590) (lf 3318163) (lf 3318163))) (node (node (lf 10920940892388331913224) (lf 105564793733166) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12027736550504384708614) (lf 9150593965840568942644) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117024664621465828) (lf 2056376) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473723) (lf 127553281785876) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10134610055) (lf 3219847) (lf 9002902910864219226148) (lf 10134610055)) (node (lf 132504104607917) (lf 86867056066590) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 1130481580922486792) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 81372987424776) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 900827138461597726) (lf 135251742343216) (lf 3422724115)) (node (lf 106115288719541) (lf 1008905279020367912) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 891797947900542990) (lf 1810525) (lf 1810525)) (node (lf 206716307161192) (lf 675616915288408076) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 417827) (lf 136347495596099) (lf 15571026024) (lf 417827)) (node (lf 17114341567) (lf 9150593961442522431532) (lf 17114341567) (lf 17114341567)) (node (lf 7852564517) (lf 138001058676774) (lf 7852564517) (lf 7852564517)) (node (lf 3211535) (lf 135249460641806) (lf 3211535) (lf 3211535))) (node (node (lf 59926672416805) (lf 123157382692916) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 8265105215404137693238) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722466349) (lf 1130538759554515012) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211591) (lf 828759098526138390) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1044917583902015510) (lf 1204359)) (node (lf 6936768500368374268044) (lf 131954281152576) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044953874296242312) (lf 9371954901322555981888) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9298240007368016167116) (lf 134150821412944) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1207006484530044938) (lf 11544059948) (lf 118759605190694) (lf 1207006484530044938)) (node (lf 11363716799950764785684) (lf 9371729702649489375262) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 122610110881991) (lf 1044920334828765192) (lf 122610110881991) (lf 122610110881991)) (node (lf 9298276040563618513076) (lf 9002758780282980319240) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5838725143) (lf 138549404860456) (lf 15839199340) (lf 5838725143)) (node (lf 1564861) (lf 1080976068271767592) (lf 1564861) (lf 1564861)) (node (lf 17114603743) (lf 1130512368053829652) (lf 17114603743) (lf 17114603743)) (node (lf 2072827) (lf 101164465651724) (lf 2072827) (lf 2072827))) (node (node (lf 1368103) (lf 11677319208) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 8265060175009817395246) (lf 565315) (lf 565315)) (node (lf 1908967) (lf 882802294390292528) (lf 1908967) (lf 1908967)) (node (lf 3326245) (lf 972874286467776532) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 8560036937906308562980) (lf 4630683653)) (node (lf 11879702695) (lf 136353133035596) (lf 11879702695) (lf 11879702695)) (node (lf 100344827939109294114947140) (lf 1144026463994544204) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925295) (lf 1130537662458789992) (lf 1925295) (lf 1925295))) (node (node (lf 10671480971) (lf 13691543628) (lf 129753513033766) (lf 10671480971)) (node (lf 9002839869819446395028) (lf 9150503881753393463326) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159866687688) (lf 792718755963994124) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975031351) (lf 882780299124572168) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7896026205551422750854) (lf 878301994572759086) (lf 1098997069488488516) (lf 7896026205551422750854)) (node (lf 1548349) (lf 1135043453861691432) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 1130511268676403222) (lf 843877) (lf 843877)) (node (lf 2089087) (lf 14496661516) (lf 2089087) (lf 2089087))) (node (node (lf 22542605918217) (lf 105564659515436) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713432342661) (lf 819754093865517108) (lf 112713432342661) (lf 112713432342661)) (node (lf 108807456308923179341512744) (lf 107764488822852) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375413) (lf 8560181044298291658772) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617319431) (lf 3457393) (lf 1098979475154960420) (lf 2617319431)) (node (lf 62126769446957) (lf 138553498501216) (lf 62126769446957) (lf 62126769446957)) (node (lf 1630351) (lf 9372026971011221946454) (lf 1630351) (lf 1630351)) (node (lf 16175177905) (lf 972854494452875272) (lf 16175177905) (lf 16175177905))) (node (node (lf 1171597) (lf 16643981379) (lf 108863462883376) (lf 1171597)) (node (lf 135802505339063) (lf 900814488306286632) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056413) (lf 1130537656284774412) (lf 2056413) (lf 2056413)) (node (lf 135805189939383) (lf 14496628744) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 86441664369572064459407374) (lf 1144014371850010678) (lf 129755660517446) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 7527172396562072010796) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 1130512369127571492) (lf 1925315) (lf 1925315)) (node (lf 3449251) (lf 9002749776382260445198) (lf 3449251) (lf 3449251))) (node (node (lf 7181017131) (lf 117659421818926) (lf 7181017131) (lf 7181017131)) (node (lf 118210990497927) (lf 8855301946572114755638) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117024664621449416) (lf 107762542051396) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3408193) (lf 828752501456273430) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355901063) (lf 3441021) (lf 1044953871812460580) (lf 13355901063)) (node (lf 1466419) (lf 1144001175226744862) (lf 1466419) (lf 1466419)) (node (lf 1089988771729391762) (lf 1130494775062216712) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867061) (lf 82472499068936) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161207443) (lf 1116982328389730334) (lf 1044942878038360132) (lf 14161207443)) (node (lf 105565532897460) (lf 900819985864507432) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820749) (lf 138003205963790) (lf 6241820749) (lf 6241820749)) (node (lf 136905775456473) (lf 6493992581253686394892) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1466531) (lf 10603528222) (lf 129757942218856) (lf 1466531)) (node (lf 12819226783) (lf 9298239971626505338924) (lf 12819226783) (lf 12819226783)) (node (lf 15638241477) (lf 91269867634726) (lf 15638241477) (lf 15638241477)) (node (lf 3375385) (lf 972859992816402452) (lf 3375385) (lf 3375385))) (node (node (lf 90673421238059478307651620) (lf 139650057355316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12101532530700077023300) (lf 9371954895824997842998) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 139104396091627) (lf 138001997496390) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375433) (lf 96767089967126) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 1062968269382451222) (lf 1335443)) (node (lf 8707709974640019669132) (lf 112163608428616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 918844280784126024) (lf 15772262603) (lf 15772262603)) (node (lf 9298226494919463764140) (lf 2056272) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11610988677) (lf 11677491246) (lf 972885282792177702) (lf 11610988677)) (node (lf 99517816152213) (lf 7379517371482252951582) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 1130537656016338952) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982748852) (lf 792708306576998408) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 100615985488019) (lf 810742501865848876) (lf 972886384317087812) (lf 100615985488019)) (node (lf 2056381) (lf 123151745450024) (lf 2056381) (lf 2056381)) (node (lf 2089183) (lf 1130531059751780372) (lf 2089183) (lf 2089183)) (node (lf 2072701) (lf 972885281047347212) (lf 2072701) (lf 2072701))) (node (node (lf 88858040197222780681601030) (lf 13422362664) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1614019) (lf 963865983540953134) (lf 1614019) (lf 1614019)) (node (lf 2023655) (lf 96767425773616) (lf 2023655) (lf 2023655)) (node (lf 3309863) (lf 101165002522644) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3309923) (lf 828759099465662500) (lf 11074084997)) (node (lf 12819226791) (lf 15033172052) (lf 12819226791) (lf 12819226791)) (node (lf 121509793800333) (lf 9298167931624653324364) (lf 121509793800333) (lf 121509793800333)) (node (lf 2089135) (lf 16846225512) (lf 2089135) (lf 2089135))) (node (node (lf 11745222791) (lf 688195) (lf 891813893100847152) (lf 11745222791)) (node (lf 65424633258023) (lf 8265105202209998159902) (lf 65424633258023) (lf 65424633258023)) (node (lf 136354476007624) (lf 882790748511567884) (lf 136354476007624) (lf 136354476007624)) (node (lf 140204444672231) (lf 107761266884616) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 18790662152) (lf 1080971124630487086) (lf 129755526299716) (lf 18790662152)) (node (lf 4094074925) (lf 9371729710346070769708) (lf 4094074925) (lf 4094074925)) (node (lf 843811) (lf 1044920335768289302) (lf 843811) (lf 843811)) (node (lf 17114783935) (lf 828743704826249230) (lf 17114783935) (lf 17114783935))) (node (node (lf 57727112241161) (lf 117659287601196) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 9298023803242437673012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803303) (lf 16845832272) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506485) (lf 1062930883168305172) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4764852231) (lf 3252619) (lf 8560172045895129923620) (lf 4764852231)) (node (lf 11216124835161333678120) (lf 139654083887216) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 62128917192781) (lf 9372063014101892137072) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986913395) (lf 6493920521460625080328) (lf 7986913395) (lf 7986913395))) (node (node (lf 1450127) (lf 17046986878) (lf 1098975073886928944) (lf 1450127)) (node (lf 135801968418967) (lf 1080958476085461032) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056415) (lf 698139315632504846) (lf 2056415) (lf 2056415)) (node (lf 9150697582724241866934) (lf 135249057988616) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8191210140077751713934) (lf 109956800512067) (lf 135254426697808) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 8265060173910305767468) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 1062939682415673380) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 96766553096206) (lf 3178761) (lf 3178761))) (node (node (lf 11611234443) (lf 138550143057966) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 8855337975369133785142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925323) (lf 138003206406212) (lf 1925323) (lf 1925323)) (node (lf 3522881) (lf 8560027923010472411158) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4899282953) (lf 3359103) (lf 14496858148) (lf 4899282953)) (node (lf 12148170899) (lf 8264916051025648255006) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262509879316) (lf 138001058430984) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727329169461) (lf 972867688592605192) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3556941829) (lf 95668450738216) (lf 108863999836230) (lf 3556941829)) (node (lf 136352328261812) (lf 963875879145439272) (lf 136352328261812) (lf 136352328261812)) (node (lf 16980386013) (lf 1130533258372415502) (lf 16980386013) (lf 16980386013)) (node (lf 136905641238713) (lf 972867688861040652) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88255274378863047984037892) (lf 100066161770526) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702576) (lf 7084369475098456277038) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 1044926383417786406) (lf 15906676901) (lf 15906676901)) (node (lf 3522841) (lf 7231862348601457147924) (lf 3522841) (lf 3522841))) (node (node (lf 90673421238059478307602444) (lf 12214501430) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 110514274869385) (lf 9150485886046581620800) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127639725) (lf 1130531063107223622) (lf 139104127639725) (lf 139104127639725)) (node (lf 3490125) (lf 12349259798) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 8707745990788493377558) (lf 77978150488493595035746308)) (node (lf 103915728511141) (lf 138550679928886) (lf 103915728511141) (lf 103915728511141)) (node (lf 119310502109321) (lf 1135012667535818816) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091597) (lf 13288562758) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1006739467) (lf 3506559) (lf 792724799251415078) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 7379481342685233922078) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248672326) (lf 891797947497889800) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905641320629) (lf 6494001586253917896712) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12080816260) (lf 109964249595944) (lf 1507408) (lf 12080816260)) (node (lf 1007677) (lf 109956800512040) (lf 1007677) (lf 1007677)) (node (lf 8523620447) (lf 1130494775867523092) (lf 8523620447) (lf 8523620447)) (node (lf 1121531563521802424) (lf 91268860657676) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 125905692565637) (lf 117658348077086) (lf 125905692565637) (lf 125905692565637)) (node (lf 175926223011888) (lf 9371765740242601426990) (lf 175926223011888) (lf 175926223011888)) (node (lf 1892455) (lf 1130537658029604902) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 6494001592850987663380) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 134150485868566) (lf 1409359877)) (node (lf 26941189316623) (lf 136352864600136) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921925) (lf 8855401035659521736776) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114734823) (lf 138005085618292) (lf 17114734823) (lf 17114734823))) (node (node (lf 1171471) (lf 12214362166) (lf 118758396526630) (lf 1171471)) (node (lf 134702591025317) (lf 7896107270340352737310) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 1130481581190922252) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827109511255) (lf 882806691161735176) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118209782210711) (lf 963877534184423468) (lf 1044942872669454404) (lf 118209782210711)) (node (lf 1466539) (lf 1117010363385823272) (lf 1466539) (lf 1466539)) (node (lf 193520556818524) (lf 16845537300) (lf 193520556818524) (lf 193520556818524)) (node (lf 114852565098911132447113276) (lf 108861046964236) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 127005875364007) (lf 16107044904) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 9150593962542034059310) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 1062946279485440048) (lf 15503777959) (lf 15503777959)) (node (lf 3391789) (lf 12349243412) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 9002803831672416895012) (lf 11074183301)) (node (lf 35737416622125) (lf 123159664394326) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062970472097464460) (lf 1080981565829988436) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722499121) (lf 16846323828) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 96217938911371) (lf 15033172003) (lf 12349472816) (lf 96217938911371)) (node (lf 11437512780695877238806) (lf 9371954882630858309662) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 778323) (lf 118757658820620) (lf 778323) (lf 778323)) (node (lf 136905775308983) (lf 118756383260680) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1269907) (lf 963877534721294388) (lf 1107994367903793222) (lf 1269907)) (node (lf 16980123837) (lf 7527091331768779194412) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 1130494776941264932) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 6125057700878335901710) (lf 3219847) (lf 3219847))) (node (node (lf 10920940892388331929636) (lf 139649520484396) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12027664485213765386246) (lf 1144013269855010868) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136904835899593) (lf 138004548485228) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473719) (lf 1108004265522020372) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10134560903) (lf 3506553) (lf 972886382169604132) (lf 10134560903)) (node (lf 132504104607919) (lf 783713199668396062) (lf 132504104607919) (lf 132504104607919)) (node (lf 1513271053890756684) (lf 698134917183275016) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16577880243) (lf 972858892499451912) (lf 16577880243) (lf 16577880243))) (node (node (lf 96766553849992) (lf 783715955963707422) (lf 9003056039848619868208) (lf 96766553849992)) (node (lf 9076626847213796245654) (lf 864790088797028392) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 792718756098211854) (lf 2056395) (lf 2056395)) (node (lf 1693419988264583272) (lf 6051207673089068548108) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 303139) (lf 963882483530252364) (lf 15570108496) (lf 303139)) (node (lf 12953575607) (lf 9150548925446248644652) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 792724804284579878) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 14496677902) (lf 3195149) (lf 3195149))) (node (node (lf 1417261) (lf 112162266251316) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 8855355989767643299894) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792478765) (lf 1098986071620747332) (lf 68726792478765) (lf 68726792478765)) (node (lf 3293509) (lf 747680006884605974) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 8560181045397803286550) (lf 1335429)) (node (lf 130304007577741) (lf 12885590080) (lf 130304007577741) (lf 130304007577741)) (node (lf 972888033719779464) (lf 9371909865326282195008) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104127590573) (lf 138004279394384) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155085) (lf 13087522846) (lf 9076590809066900946982) (lf 1155085)) (node (lf 64324987297813) (lf 8264925058224903012382) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248573974) (lf 118756382826504) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641205941) (lf 972868788104249352) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5838659603) (lf 13086916648) (lf 1769656) (lf 5838659603)) (node (lf 1007679) (lf 1144024264971190312) (lf 1007679) (lf 1007679)) (node (lf 8523603999) (lf 882790749048438804) (lf 8523603999) (lf 8523603999)) (node (lf 1024123) (lf 972874285930905612) (lf 1024123) (lf 1024123))) (node (node (lf 1026915284114751620) (lf 138549069316126) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953559217) (lf 8265006131814288850990) (lf 12953559217) (lf 12953559217)) (node (lf 7986798663) (lf 16845684774) (lf 7986798663) (lf 7986798663)) (node (lf 3227941) (lf 828759098391920660) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 7231871364596804927524) (lf 2483134469)) (node (lf 11142049619144025096206) (lf 117661435084876) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 44535388872717) (lf 963882476215369804) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974447) (lf 1062977065811017832) (lf 1974447) (lf 1974447))) (node (node (lf 1215997189164187654) (lf 13422362659) (lf 14496874534) (lf 1215997189164187654)) (node (lf 6936804533563976614036) (lf 7896125284738862252062) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136904298930391) (lf 738675560435449868) (lf 136904298930391) (lf 136904298930391)) (node (lf 69826975260727) (lf 1062950676256882696) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 963870386419851410) (lf 1144008874291871788) (lf 13153992772) (lf 963870386419851410)) (node (lf 2056363) (lf 1135030259721961512) (lf 2056363) (lf 2056363)) (node (lf 15101321433) (lf 792718756635082774) (lf 15101321433) (lf 15101321433)) (node (lf 1139548161054572732) (lf 9395896332) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1035927981061849222) (lf 95669054717996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115941660810297348) (lf 9298239972726016966702) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129453998121) (lf 1130538758212337712) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457327) (lf 8560172037099036901396) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3285391) (lf 118759605174308) (lf 1105927)) (node (lf 62126769446959) (lf 139652339056726) (lf 62126769446959) (lf 62126769446959)) (node (lf 13624729743) (lf 9150593984532266614870) (lf 13624729743) (lf 13624729743)) (node (lf 1657386792259289136) (lf 6493884492663606050824) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 11745222791) (lf 16107462768) (lf 891809488611885104) (lf 11745222791)) (node (lf 135802102669491) (lf 9298275992726942973982) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827037) (lf 1062934733606715404) (lf 1827037) (lf 1827037)) (node (lf 140204310323415) (lf 1044953869933412360) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10551960965571011592206) (lf 963870386754863158) (lf 14497136710) (lf 10551960965571011592206)) (node (lf 1135012671898681516) (lf 864785692092792876) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892547) (lf 882795697320525860) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 7305649321597894688782) (lf 3326211) (lf 3326211))) (node (node (lf 1400875) (lf 109962840309806) (lf 1400875) (lf 1400875)) (node (lf 14430052551) (lf 9371954894725486215220) (lf 14430052551) (lf 14430052551)) (node (lf 1080992019110461640) (lf 891820483057057819) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506491) (lf 134150351650836) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 9076689887159191650340) (lf 11208351879)) (node (lf 16174686381) (lf 1008893184392364062) (lf 16174686381) (lf 16174686381)) (node (lf 16309215443) (lf 738675560167014408) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415253) (lf 828744803935240200) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10134659219) (lf 918841536971112478) (lf 891820490707484740) (lf 10134659219)) (node (lf 136901614297269) (lf 1116991671687872552) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510321749) (lf 1130512367651176462) (lf 6510321749) (lf 6510321749)) (node (lf 206716307144808) (lf 8559964867118130970636) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1351843) (lf 138549404860500) (lf 15839461484) (lf 1351843)) (node (lf 12819292335) (lf 9298167914032467279916) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 882796796832153638) (lf 6778560549) (lf 6778560549)) (node (lf 3244303) (lf 6124994653782087483412) (lf 3244303) (lf 3244303))) (node (node (lf 59926672416781) (lf 131953475846196) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 8855401025763917086774) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792429613) (lf 13154607172) (lf 68726792429613) (lf 68726792429613)) (node (lf 3227975) (lf 972874286601994262) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1062931982679932950) (lf 1335431)) (node (lf 8707709976289488486564) (lf 136352327729216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 9150666030031676768320) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167084) (lf 138005084799056) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1207006484530044932) (lf 11543273516) (lf 1044936279760633894) (lf 1207006484530044932)) (node (lf 11363716799950764670996) (lf 810734799982854174) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 135804250415303) (lf 1130531058946473992) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135043461982863540) (lf 91268592222216) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 3691175943) (lf 139648916504616) (lf 16376070260) (lf 3691175943)) (node (lf 1548467) (lf 1117004865827602472) (lf 1548467) (lf 1548467)) (node (lf 1827031) (lf 85222083919892) (lf 1827031) (lf 1827031)) (node (lf 2089211) (lf 1044936278015803404) (lf 2089211) (lf 2089211))) (node (node (lf 30239724216359) (lf 12080021544) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 9150503890549486485550) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 1130511270421233712) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 96766955749396) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 8707610890496253411364) (lf 4630814725)) (node (lf 96218744414351) (lf 138552156323916) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 8265105227498765598796) (lf 130305886871749) (lf 130305886871749)) (node (lf 2089191) (lf 1108013062084804712) (lf 2089191) (lf 2089191))) (node (node (lf 11745222795) (lf 13690830915) (lf 134151559610406) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 9298077834343338311710) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136354476007638) (lf 1130500272888872972) (lf 136354476007638) (lf 136354476007638)) (node (lf 140204444672243) (lf 972885280778911752) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1543675913) (lf 864786796906020910) (lf 14497120324) (lf 1543675913)) (node (lf 4362575925) (lf 1144050653250650152) (lf 4362575925) (lf 4362575925)) (node (lf 827427) (lf 891797948437413910) (lf 827427) (lf 827427)) (node (lf 1720444884832141374) (lf 127552744914956) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 57727112241189) (lf 109962706092076) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840311429) (lf 864790090139303988) (lf 125907840311429) (lf 125907840311429)) (node (lf 108807751456828358694338600) (lf 138001864130628) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391797) (lf 108861583835156) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 12349374500) (lf 4764803079)) (node (lf 62126769446953) (lf 139653010145376) (lf 62126769446953) (lf 62126769446953)) (node (lf 122059348295822) (lf 9372081014206750490710) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175145137) (lf 8559919828922833928200) (lf 16175145137) (lf 16175145137))) (node (node (lf 11879440525) (lf 16912769148) (lf 118759067615280) (lf 11879440525)) (node (lf 101717107859607) (lf 918828887084204072) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810587) (lf 1107970729880502284) (lf 1810587) (lf 1810587)) (node (lf 9372063017957968363734) (lf 8707908112678497615880) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12819095703) (lf 918839888039215168) (lf 127557845188688) (lf 12819095703)) (node (lf 4362592287) (lf 7896107278036934131756) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 118758262923300) (lf 1925283) (lf 1925283)) (node (lf 3482023) (lf 9076536752677232869390) (lf 3482023) (lf 3482023))) (node (node (lf 3154468875) (lf 123156980039726) (lf 3154468875) (lf 3154468875)) (node (lf 15503909063) (lf 9150449851752004452406) (lf 15503909063) (lf 15503909063)) (node (lf 13355992207901063725098) (lf 138001863278660) (lf 13355992207901063725098) (lf 13355992207901063725098)) (node (lf 3440961) (lf 7231862349700968775702) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13356032135) (lf 3473789) (lf 1062968270321975332) (lf 13356032135)) (node (lf 3691421747) (lf 6420241643651337650206) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 792718755695558664) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305913909) (lf 6493992579054663139336) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7748434236364146507923) (lf 1144003926154002462) (lf 1062957276547874884) (lf 7748434236364146507923)) (node (lf 1116998273120780468) (lf 963870381587218472) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8389369941) (lf 1044920335231418382) (lf 8389369941) (lf 8389369941)) (node (lf 136905775456441) (lf 828752500785184780) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1351717) (lf 94568603549726) (lf 134156257230956) (lf 1351717)) (node (lf 17114325167) (lf 9372026947921477763116) (lf 17114325167) (lf 17114325167)) (node (lf 15638241445) (lf 137999850012710) (lf 15638241445) (lf 15638241445)) (node (lf 3408153) (lf 82473304375316) (lf 3408153) (lf 3408153))) (node (node (lf 90673421184014633310388236) (lf 105565330604086) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12101532526851584983048) (lf 9150666024534118629430) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 132507057873101) (lf 118760543928347) (lf 132507057873101) (lf 132507057873101)) (node (lf 3457353) (lf 882806692101259286) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597587) (lf 3391835) (lf 14496743446) (lf 1597587)) (node (lf 8707709976289488437388) (lf 13422461000) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 8855355999663247949896) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007367613317292) (lf 127557845606504) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13758472325) (lf 13087653934) (lf 107763280150566) (lf 13758472325)) (node (lf 134702322573477) (lf 7896026205547059920926) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116066455) (lf 1130538755527983112) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 972874285662470152) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532435) (lf 819749701120606252) (lf 8560181070686570725444) (lf 118208171532435)) (node (lf 1564851) (lf 136347495596072) (lf 1564851) (lf 1564851)) (node (lf 1826975) (lf 1062934734143586324) (lf 1826975) (lf 1826975)) (node (lf 14020088513050675347548) (lf 107761535320076) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88859811084653856798556166) (lf 13690830888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 1116988373153251374) (lf 1630403) (lf 1630403)) (node (lf 1892551) (lf 118759068229680) (lf 1892551) (lf 1892551)) (node (lf 3326247) (lf 118759605043220) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3342691) (lf 7231916400593078714404) (lf 13221568645)) (node (lf 11745419407) (lf 16107044948) (lf 11745419407) (lf 11745419407)) (node (lf 130305886822541) (lf 9371954907919625748556) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144046262452797614) (lf 1099008061853302892) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 1171591) (lf 1597524) (lf 101166881570864) (lf 1171591)) (node (lf 65424633159703) (lf 8855401012569777553438) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 891797947766325260) (lf 778333) (lf 778333)) (node (lf 140204444672215) (lf 891787498379329544) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 18790645768) (lf 1116988376039227438) (lf 135253084520516) (lf 18790645768)) (node (lf 8389107765) (lf 7084360466799689891884) (lf 8389107765) (lf 8389107765)) (node (lf 106994141370981130044981282) (lf 1062934734277804054) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1148555360443547838) (lf 81373390077966) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 26940786647049) (lf 123156845821996) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026930679425286276) (lf 8265042163909842763828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404873) (lf 14497022107) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522869) (lf 1107966880113098772) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2617434119) (lf 3375481) (lf 8707745998485074772004) (lf 2617434119)) (node (lf 106114751783085) (lf 138555109113976) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192777) (lf 9372081028500401651824) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577896691) (lf 828743704423596040) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155209) (lf 17046683715) (lf 11811815472) (lf 1155209)) (node (lf 135801968320663) (lf 1116987273641295912) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 698140415144149006) (lf 1826971) (lf 1826971)) (node (lf 9372063017957162926262) (lf 6051171644292049518604) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1581215) (lf 109964249694280) (lf 1769552) (lf 1581215)) (node (lf 8523341879) (lf 8855355984270085161004) (lf 8523341879) (lf 8523341879)) (node (lf 7315726437) (lf 1098968479434702884) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 12349194254) (lf 3211529) (lf 3211529))) (node (node (lf 15772000427) (lf 139649654702126) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 9298059833138968330294) (lf 1646665) (lf 1646665)) (node (lf 1925291) (lf 1044942876092203076) (lf 1925291) (lf 1925291)) (node (lf 3547567) (lf 9076536757075279380502) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205152082650513412) (lf 3383707) (lf 8707908128071660404772) (lf 9740205152082650513412)) (node (lf 16308936883) (lf 8855211861385427648542) (lf 16308936883) (lf 16308936883)) (node (lf 12544308434414017740820) (lf 882780298318929928) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 112434676557187077582389332) (lf 8560027915313891016712) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5704687637) (lf 98966985670696) (lf 13289062470) (lf 5704687637)) (node (lf 516157) (lf 1008911876090232872) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 1107970730014720014) (lf 16980353229) (lf 16980353229)) (node (lf 136905641107641) (lf 8560027917512914272268) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88255274414891845003001860) (lf 105563719991326) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702576) (lf 7527091332868290822190) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547845) (lf 1130531060959739942) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 7305649324896429572116) (lf 3359007) (lf 3359007))) (node (node (lf 97318390292645) (lf 117659958689846) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906183) (lf 918839882737614912) (lf 128107668906183) (lf 128107668906183)) (node (lf 130307900154029) (lf 1062958374113345606) (lf 130307900154029) (lf 130307900154029)) (node (lf 3178833) (lf 7305793441184017317910) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p36277 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ce28391f2909b21b44265305883613aa341c56b08ee1a0a981c03f01094c0605792ff90d61daa97ec03b01091f2643f87c906254bee1ef8084a58f166496352f98a961732958c16903724ac297bc5130a654bd632f86d6a5e715c42ec86530c314bc629a83c8a5df05c48dc52eda51202ba975c6c705cd4ba61a28214877f0e741df52e7879202bc972c76f0fdd4b262cb85cc8c4b1734312855a8fc71f8c436806325914af620492bca5af0e7402292d6a5c7126c16d812ea5c30b6c17d429b85460a6c19952df8aea1732943c599073e0ffc94352dd8a9e154401052db872e0afc94a92b925534aa43f852d9873e15c402283fb25af10fc1de52c78aea4b1a96ac51709d54b4e35b855aa5a319642e652cf8a6a48e241cc3fb0b9d1f9e43688390a7d1d363a687e6a59b16641fd92bca5970aa434c52c98fda494a959c57525654b1e1fd85caa58b0b640d752c3872a00ac1d752c189060aec09852b3873a4aca95fc59324714af62ba85d0a577078c1995241a4821f8a959c04925654ae60b4859303414ade2cd91e8a56b05c40d752b3880a0efa958c227033d4abe020920ca31f002400c918ea55b46ec3f652ab8012005408152a9904e1e72953d2670fc14a962a9863ea5434a842db52a387924a8690d8840a53f154c349522b8eca1f443f983c8878f0e5c1e344a9873e0ff491544a7894e1364254529d8cbe15fc2ad529b897a0f3c25b52998afe48b294bc39d231d4a0615f9280a52b163c24283ca8ec7209c3b142e980ce0212173c2e7063e0ba2949c5730df61742948c5730dfa1742940c16925014a3e01e928d80d60212945c0ab25131e6c3b7c85d0edd4a1e24c83dca50b0034004812aa507002409652818b1a017c0d042b98d7e1b0409742b585720c5c15a527f8a2e0f3c25051b980ee46e293ecb43177a0d0459f4b4386760cdc19c8b428267135426783730e7d04be0998015025d49ee0b7804303151a761ab850924051a5e20d84568c3f1a742a286968c37187c2a1861a8f53215c3d44c078cea19dc60352798b1616da93bc1d1046149d62c18192a4e715fc34a527186de0b82937c0ef025949b62a0926b8a8618fa8c4c2310e224622424c7d1109149a62bd8854a4cf21ac3f583c882fb059c01781f102f949962ec861ca4c746b41998667050d1b7e32f86988db71b6c2a686de836316940d85261873a13ec1e0525f858a220c3e2c8650f8949763538bf4a4b70e742c183c0a4b30b6c251525782e60774010523980ae48e292ac0170ab5494e2c983c9872e0f22928c39700c60f2a42cc84f10b1493e13d8332a49b0124081524b82e216842ad5249a3161d72923c51308ad49162d080690359490e03f878d8f1a4906436875ea47f21143d8c85d0f6148f68c58840900b209c402523ba4361ffa91cc397079248de03f87eb246b21ac3ae523383b60902918c479245f21d4406c865101948b61ce8407245700fc1df52298ab61c6433284eaa44f10142e552258b2a1732911c3130fa621fc3e4487186aa0dfa3a9c8710ea620ac293486390ea1ba43aac75510c5488619d8720a43f13cc38f43ad872a0eb290ec78b243721ac3f5521989ae13a4221521782ce05f2390c70f0e411c7e387871ea42b1c3c19f8720a41f1c649075213872a158c1f683aca4231da43c7520f8cc213aa906c0ef0205480e9018526a4171c5c28c86d30e7d48260a1835d02260542903c5c90cb5477e1aa91dea40b0d042f88724a4070e0c900c83110661f6a398c71706da145439f859d068e13f439885d923f147fe24591fd902e1e0a8fdc4ff0e6147e638a872f0e62197c2bc855a820b04140068106a3ef05bc01e8581054e06423a3c04907751d1600387470e8947d638b86b70e7e136433551f38a521cec8f8c87d10511de64328778a3df15d41dc51ed8aee173a8f5c56502f947a60b882d7035d479e0b8859b035947962b985cca3c70a0c19951e184f60b8a8efc33b070547764358840a3b703bc098485b873a05bc02580208e9b1d3442d51d98f2a210a8ebc58300960ef28eac8270fcd1e56436878c8ea31d443ca408d829202328e9c4fb239b106c221477fa39a1dfa3adc77f0eb620a429451d18b4a06ba8e7c0ef0255473643f8828a397154c34a51c9a36e14a28e3c1710b4e06c28e2c7e50ed321743b451c389fa28da3dfc4fb08851d663ac87bea38313f48dfc34b237b1c5439851bb90da1f8a8dcc5a7035d204e43f88128f4f21cc3d351b7a30e20aa40cc8331031205e3aa8816a36b1f9c4138792a3671f8c4368842a36319d419f872290ab176430b45d58f72219443a45d38ba615042ea47578eae21528d7c87d10dd46b60b98175066546ae0ed821aa3531c541a686130e65193e2d6864ea34f0d4c8c851a5a32a0e028d1d19506fd1ede43987b6a3430e841d184eaa33f11b4245519d8532465a429c8530ca1466e13d9196a3330cec514519783b60d241995195a30e1f528c9c75b1026122a8c8c2770589463e2bf83bea31b1e2c8c5c86b0f2d20de1c383848fbb1d643ee47438e8620dc29f51898e7622143d7c8570f5d1eae43f87aa90a7214c8c3c87310e146163e9918390fe1dfa8c0c8870f0f20cc3c3487d90fe21f28bfc31705c545f61a482168a5b0e0c1c3c87d10fe1f4a1c2c38705fe0e12295c52d097e14aa8bdc3530709) (ReplayFast.packedGroup 6 0x4d76828902d037640f260ec47718394d6e29a83aca6b33f641f08fd6800f1dbc00352a780624b2c2c592a6a6af01a490253559dce3f747ec8fd70b16017401892a725954d4e40187e4a36346c4035885d20b60fb483a45bb908216e62dd85350b714d3e4398464a68f15ec98e532780d6217296bc52102b94b4620f808c9aab354c6aa84ea9e033f741f38fd8833b41cc03382e9001a008c01f8039033a4c9c096813102960aec9a380e51e023b7c7a68f49085e418c95b8f4aa0c74b5c7a392d124a6164c3f787f310061e5c232824d03453c0602e933f269e47442cd81ad044202cc3b6876f23761fbc1e485350b1e418c7809351885e0eb29a7c05d1de640bc9a28087015a4d363b6876f23761fbc978d2f107594d1e174800d00ce04b40ce885d02c24d1a9a5c5712693194c2e75347896a419a993c067033a2174174803f20e641c41f090648f373d3c1f08f4c833b4c9c83982e9001a00fc01c879b0046019c0ce8f531e9e3b7c7a6842f25961f843f2921b1006494c2328f47115f19249028f48833b019c174800d02620aec096814b264e41cc01f80390f3600ec011851f01ca1a5c0ce91d105ae16840d68221209a017445780b30b161dbc3f783c8833b0674994805d267e3bcc8179035010e4b2c10f80aca67f017492987ef0ede02b40598087044e3bd2994d069206206ec820419d833a2c149689344a64f019c999479b80ce4cac99f8f83010e0f7443285872652016c096813102960aec07280ad264e1dbc113879b03454d16779842f205d4d0e8d99334a47b48f499a5341a09610bc77b4f839f0641a41f69058a67f3bfc1f68ef8a67b4cd42b18035108646ec1d7533ba306054299cc42508c94cde02d82270b1a067a99ac5630b694cce2cf83dca66341441f3904ca65f3d4c1f38f4ea65b41041f39044a6573d4c1f68f4ca65340d41f6902ea64f41141f6903ea5db162c32483c925b748ec23452d1a4a64aa695492b8a2ff45fc1c9453b8ae2172a0cecf4f1df6021c8189041044e016c29d80af01de1dbc098879b05760672965c42f24253e0e1f383e120b922be1cb8f5321023bfc7c1805d0b1e021c01683c90fde1fcc3b780ad029604b407488af0e9d4ac60168744a53b136427084568a7741047a790311efe3bec0b4822700b600b404380af0eda1dbc3cd819d033e0aec29d813101d21d1294ac575077d489e9298593044e489a944c0af2512067a92dd06707ce41d2913c7f30f2e067a902c23523d716840d651b1a0ce0f8482d4857899e215a43fd2ed034521ce820864920d121b6289869690d70aec09748658b4e0f7242ec59907b9215e2698456909f012c92d484b80a24ac241fc57125a120f61ce929c90771bfc965483380c64b6a418c3972529209e0b391ea904b1c3c90248238aea489a0a6c1430299054e0a181528e4f1c3c393418182ce06020bfc16702fd0eae1ca83aa87630e541d84155828605520a8c14302a1053e0a1814e834705a40d1419d82d206721e5c3970795067e0b4819e8e6f1c4439b47398e221ce23efc70f23611c8e3878722879b0e5c1e647258e1e1c9239dc7110e751e263ef87888efb1f7c3be47cd90661f32407c83310611ff6419880e8fa320cc3fe477b90661dea3a7c7d10e9d1dce3e887728ecb1f443b2474b904e1d2a3f8c8270fe11dc641387708fef215c3fb47a190ae1e823dcc8650f711f2e43987ca8e9321cc3a447fb90e61fea2ebc87f0bad1f3e43f87ce8f8321fc3e04279909e09e2401c85d10051d9e43687668e8321ac3a045d79096175a29fc83f0a7d208641e853e903f20ec29f44cd904a133240ec82109991f3e40e84cc8f9b208c26647cb903e1332189c7cf06251ece3e683128e931f2c18942798f6609e2003c749000d1d063a080068e971d2c003474f8e9e001a992c5530c2d4ae603192b8a4eb05bc93a524582e249120bec56902f9494e0319252a3f71c548fd4747873a1d1a8f7c39d23dd47a603991e8a647166c8f651c389f6470a07bc14701ed19ae38c866a83cb05cc0f2473f8e2e1cfa0d6c171035906ae0b881aa832705bc0c9419182de06420c6c16f0319063e0b7818e835305c40d443bb873a0eea1e0c39d07811cbe38a872e8e5b1c54396472b8e2a1caa1eec39f07b90a1e0ba828688eb0e8c23a418b82de062a0aec14502b91cce38a8732877b0e741de43b9873a0ee28e8c07323a14c1e2d19306a56f01cc95b532186e6482a8e3c077238d475e1ce91d6a35313fc8d452d780ba018c7a352c1864e0c84171421fa5fe1f8205ac0b50041086610c8319043d477601f83fd0109466e2ec86148343162c0d091dd24f11fae2bd92d6847b0dbc8cd423981e604c20d7c06902e249142d08239047a06ba3cfc06924691e5e3e8879e834305a41cb87970fd6068496083ca835f06bc98fc2cb06654c7620d8446a63748f42da5319807e101c17451d182e20b7c8e85317844202ba98ac221025e052c059531385b21be417d42a382e20b642d281aa820f0a8c083523582e248d2988c82b101721cc40543af872a0eba987c6ff09714c360b481a0a457162c91541b180e605c416f81b0a58b162c1e451b982e20b5c8dc52b18b1a4ac2951c58b254548d62d292c48ed748d43b5530ba36649e2424c765109216d2984c8490ec94a1e03a9286a60f0e7c03a849f07b9)) (q (ReplayFast.packedGroup 6 0x17402f83df24a61fcc3cb85931de6089c0d187ef0ede02cc089887300ba017c1ef92530fe61e5c2c98ef3044e1fbc3b780af010e21ac5ab4ef390e6039402f83df1de63f4c7a38409207e037c92987ed02d201741cb933f1dea021c018810b0e893d1e02f83df10e6494c3f987970fde1dbc2c9805d078603947a382270166068c43581131fb93d1e07290489de7494c3f6816900ba0e5c03380df267e3bd40a5808724de04b47bc80e9256121ae43580b290e7039402f83df20e621cc815903108060ff481a80df205e19249a28ef31df311949a981c8953b159c043803103de024c8e283ac90e741cc02f80e51df221cc204905920820f7c54e822700b63d22439d04107be41a4994887326d24cdc8c58841266a0eaa77cc3df08060ff406f805b1e8e3d2c2c681bb0c924cdc8d8918b010e210499a8ef89e97089c02d905d1dfe3d260438031085e02bc3b692ff23761d9c3ff83ad0126119429a825323613d1e81f8ef5085e021c0189045039202463f2876901213d060a58f3b8a460592435c14b10d6068a773c5950ae2194c2e64c238a4612da016d1bb00ba0e5c7be8ef901d6021c016874497f710b49094bdba6a611921d5cbdb08020eaa5edd06707fa416a553c6572449258620d844092070dcc199402d839200b47be47a389fa1caa3cdc85725ed16ee2af86430b650ec62bd83c08757101c82c421fa66e192491e419d9082486c92940a989f6110202fd073033a1e6c02f806910ca02a47a08f4f00c20214011803f007200ec7a68edf1e7610bc10f8f530b36240c9498f4b1eaa1e7c2b584771eae0ec49568830843f018495340a9a0e606743cd805f00d221940548085004600fc01c859b035a08842dd803b0f46240c949821f0e0218bc2e9421f80b20884839904b1dee4d047bd9055010e11dc057821f0755240e2cd905b209e1e7c9488f8120f641e4242847718451e8e02c90591df63dfc8268087265a4a44057906d0eda11dc2b591bb076116ee7ec8fd71dce0174043842f09774d3405740a980be01a4432879b033a41cc0548059010a008c01f8039007616ec07287a312062584841858b0c920f243f7921b10062104234852309761b8c37f85b30ac2158c8304961a0b641d42c583c90fda46ec0e48efc9207414477b92a720951e8e822903f254e3bd22ddc05920d2416477d8f7f072a0724217808701d61f843f292ff0e821da44b089030126045405580e5048a41020e4c031259502a60348865010a00fc01c935480bf02a40728f4900be4c9c7a78f47033a3d043cd907324a61fbc401905f01be3b7c0e4906308ca0aec08c82570b76057c5fd41c9884a10bc9728f4c8153017c2d4879b033a01ec83980e5154e0e5c02e80a91fa240ac82f80df1de6021c0e487a30ef62f6c056876d0ede1fbc1e483c70a7a043c3a2802d027d2f6e043805d072e042c08a8961078e1fb43f787450ede200c01880af205e093499c92e481532a9c02e9073072e06743cd805f01ca05a42c992530fda1fbc3f988030f2e2f6c06f933f0226042c0d18595044e02a477a8745006240fc2ba92e50b9e10943208464984f15ac1d74bdba4a61fbc3b7805d1fa6089c057808716af037c7734aa780be4c9c8384a9d81be3bea2ddc5bb154e044c5ed45bb8232045454e405f8f3606748398b571e823d1c7a9805f0b1a03947a4864903762c24837811902c24c347a884bb23161b8c2dd4b578f360674839928901ca037c7ee805920be4ca499590351de640ac2c580870c920f243f7876f100602b40578465022a091421293450862309c5ab803f206e18141de532b80b24da4929933f0fe6044c3cb81a3044e412282fd05f1e0241ba981d075037640ca837cb09022a29aa82fcb0902322bd2780c51f06e2057243fc227033d1e6e839887f1e023d1c034886526061e6a780c19d10fe3d04837907300be3c049938f4f0f36164c2ba92e5084a417c38093670976174c7ab85230c8212141e6923b08cd417e43f8f4a9e034cbc913932a90ff41bc0ce907310fe01a44328f010b3602140d6803f007208849ac805926be1c0425d85d30ba2148c320857120e20f8477c905f010e10c49984f0190fe01a4432906f20e63e0c01f84b526c20eea43fd06f033a41cc9448f0101ca037c7f0805920e20f849b187010976058c17e82fb05764d9477c903f010e40bc2c9822710fd4d9613d92990aea4acc9b382b7062a0baa9b1d02d20e641bc9448f01033a037c7f0907126be0e5c07292b3209205a402c82271dee3dec04380eb005a001e00380aea6634d8c057532d884a10bc82c92e5807e15d41de4f01a51241bc0ce90731e0201649b2936926624db406f80e525ca4cb49948087044e06ec057876f0fde0f3424290810df212e29b6d36920e60674780805901be0394972932d26d7021c8d853698b1a164c8345365a0620f9c81a53618a5e1a5a972ceff07ce3bea944c06b266546c61139288a0df41cc8d8906f1ea146c68d8803f24b701a4042506fa0e646c40ce904f26c2496c7ed857500b2039406f90431dfa021c9b3906f206641ec2c98227090a02bc97283cca0df15d49b380592062089c9b2906f057e21fa9b3c5970dee17429b2c5870b22174437b906ea6c7119c3b98806a6c346c4913c03f25193f767e8805b1fb23f747e981bb244d4d7e82683e12095) (q (ReplayFast.packedGroup 6 0x21dc3dc87a927b550261c38738a80f13f48de54058b4a06aaa01c4f30fbd500623880f6a7ff0f6434b53fd868e46f29fdc1d1032e08b29fcd30710ca0b8a406c80d10e94fde1b2850f0e754fd62d686eea7974f2c37753f3867a05e414b53f1884602329f7c57d031d4a962a692a4a7db13e439253eb83d20a429f4c49509714f9e37493870e71055639c918102a94f9618082c0a7c701cc0d453e18afa06329efc6c10e7d4f763a487c305814f6e129817903ea0c4414953d984ee0a4a9ebc1d110de21dc3d587a90eae08b40fa81b70c954f562778524a7a706342c0857d0e654df6283937ca7a313e441253cf86120a529e6c68d0e5d4f2e3ac8868901b203423e53c9884602e40465271834a49c29e3c6050bf317e42ad53998a164e629e2c3590e714f0e2ec85790c294f0619f867d0e454efe9bb848a90cf203c43353a389fa0d3428a8373237a1cfc2fe93a2a74f0d349d353bb813a4eea9dec25706fd4eee04c8020a77309ec15953b789b6111a213c42708f14ed62bd83bea767468c391537f8a1e4dfa9bcc4f70dd24de439153b186fe4ebe8ca8724a75b0d3427e872e8fa31f4421a53ab867e175439153a98f8a1e0a9d3c4fd27294e962d081aaa74716748fc53a190fa1cea9cfc2d90949422e0da908aa73b20443ac8296a7371f7443453998d4e1ce2429c8530e3d4e5e33b86e88587065c16147c78f5e1f1a9cac60923794e4e30580a10435473e03a91ce950f0d8c1b28a86a72346040a94c538d521ad462945d58baa0a529c7d1870fbd4e3627b86730e454e2e2f88a5aa7131ba49c3c75511054e164068478a7071ad439c538182320b129bfc35f26fb1aa439c537b8b2a173a9bcc75510e94dde40c88868fa31f4443c53758b0206329b9c8750eaa1bba9b8c21503be18529b7c04703154db603e8ecea6d7042434f82e4a6d315dc0c65367831a062c2a0800903594d962b79032a6c715dc9b0c03d031d4c9e2019326907315d441c535fa48640ca9acc535033d14de03785368f6700a4921932e8463163402a844b261a09dc1ad82310f5e1eca9aac58d0aca19242da53518a2a1cfa613c477184d12ee03784ba84570a240bf41f98aca00a42c680510ebe1d743ca918b104e05fc425844b261a09dc19e822904561f243d281f8a69f1f4c1c152b18f3a0f7c958534d8f1a05fa91fc047247d041e083817ea68b010c07353438b06012c76f5341808a0eea99fc3f9077d4ce61fc83baa66315fc1e0532f8aca40ca12cc7b104b14cb62c583eb00521594424532b83ca0cca994c5df03c94c5e28e931586e61cfa985c02500a201fa980c047055a3f7297dc58300960efa978c02500fd4b2e42392b18ec601fa424c84900fd125624a849109d54a9e21283aca4df03bc922c2a5020148fe2bb923d854a06428e2c56f075946c61f283c8a10315bc9a8507b8b32173a83cc27b05c941be0229294a0db1664380906387fe1742830c0731de5417e2d381aca0bb07fc19950598c920f9c2da505590061192826c42f160940fe1d691b30b6940d602d936aa06700bc0f59216a05f102c01e82e89fbb16040c84fdb806e0f8c0bf91d924f13f6612c923f0b713f5e26784a49eab00f40424f53869246aa7a8c0a108893d3601e92fa9dff15dc0c74ef38b3615dc76fd2b5035a064411e818e9aa3160c0c84b578b06063a457c209031d21ae01e818a89a7145c250421f8b1a087a225c58d037a067a222c44509a6112a3cfc5632616072229bc23f035112ee11f91ea87574d0c0e441af86e20b92083c2890209017e342855a805b00b402f8f508123052c0b2405f805a017c2038f4d08163d4c839886b07be01a406f8edf085e07243f28803115e1192016c86b005a01a406f859b035a088402f840908160f7c839809100ba416c77e8087085e00c425d4091805a017c2d48ef2805b21ac02f83df012201741d5879f01be00b48408eff0b1e021c1e487ef0ede3f6a016d0730122017402f83df0b160f2490d88410fde200c3b787ed075621ac03480df07863d547eb840726aa3f642348523005a2d5c2d9402d81be14dc2b18d511a9e00b40d7803b020d3f6606f80e51fb13f5e02e83df0b160f243f7876f01be3f5c77e4fdb815e08849224fd98c923bd47ebd245010e4c5a7e8c36707253e06018842f1df13dfe29387cb10553be623288010ffe46ec90d92f0875741cc1d5805f07be024477c8407210601742c583c90fde200c7bf846501be4d027bfc64920793df62bd8f57887e0f0277cd0750122017c02e886b00d20f7c2c583c90fde1dbc2d080df035a088405780871ded0eae9ab886a83c716940d6409190d6017c1ef9073012210041d58ef301be3bec0e4842f0fca200c9ab934e8123419c02f907310d6024403480df0b4e46e40d6822107563bcc77e8fdb010e072402c93010fc10246826805f07fa039406f908300be0f7c83980910c92412c9a08ef91ded024681f8ef5010e0724018842f012102ce0f1855a816302cc00280b09eab0b5c98a81a89e9f48ec1e44f4b89be13a422b4f498a9618527a3c51f02b902262ef808903c93bce77990690816419a779c401080641d2439c1c9085e2f6a435cf5901ca017c1ef907310e60174435902b2066102c2039035205e162c324856307921fbc90d8803108211a42d9852316af1b8c25b486b90e6) (ReplayFast.packedGroup 6 0x368c6ce843107e6024c002807e9247101427484d7088e47ba48dc625196a369c1de831b065a086c27484d7074a10cc224891b03e235246cf80471a12248c0c685811b5611dc5164923807a31dc023831b0652062464c83f107ca368c6cc859920da248c1594c99943a011c684803d18ee051c0a281371a5e3644942812d05da12b40b2492387be4a4c6cf491b89ae13a41d284490c4a32d46d3843306360cb410d89b88c4b248c18d832d04360ef4a228de30c4a326401e891b09ae13a42248ccf1c2210bc4dc462592460c6c196821b077a51146f18ccf0046003c008944f1aba011c3128e2f19f634fc22a8dfe9a7f0fc468fc1c5286d33ee491831b065a086c1de94451bc600440078023199e513c6ae80470c4a38bc1f881c519f64c2c3af91bb03923842312cde3289e3574312944d1a3d18962bb81b9031a36046e2859b035a50fc31292b49a3f378ca278d5d0aee347c69f875f2376309c71f942d1b8934fe09b807f1c4634fc02b92871bfd513e0df93650f264754a2690811c2151361f78e10a88b333c011804b007e012448d8d5d1932347c0df9445289a388c09b8d3f289e38bc413878b2316051c0a29285025a371415d849905ae37fc95c8d80a89f008c09b8d3f250e37fc02b807f07d23842a26c1bf0ebe1e5490b855d09d2135c22383b8a88b00fc64c804b1aba06fc01194450ebe1e549978e2f080a388aa22c3df00fe015c71183f91bfd2d06043809292470c6c196821b077a248c5a08ca096b30f7c5ac4b41968213a426b803f089200fc0f7943b13712d060118c67007e00f401d8cbd123632bca228ccb0b2a2d04663840b25252d066548caf197a0c6c1948b40a89715cc37d85caa88b0704413879323aa2fec6614b5997b60eb2491c92316b232fc03d903296b3248c1de802316b2332c2ca944528960fa4661544b8046015c03f875f23761e54a268caf0ad2512aa26c023028e052442d8cbd0ace50ec1d6544599960ef4007801106360cb410d81b9037e32c46579445197206b495a8577031a154c312c2ef0c49512e48d9217195d2d6602b86450abe07141f5858b1091248e03d8b59124610c4a24cdf320671154073492389d2135c223831b065a086c4914b5989d2135c2238b5903de0ef418d832d043626e402b8431287638340258645038a4cb48394b59877a2d640df856920661e3c3b481ef00465124049800526be01ec07384551c360fa47024df99bf20fa47055449837e15a40118431287651241ef83fb26be015c6f95449884a47baa23c3ad24cf490403f4b59a88e358c0f783bd06360cb410d84e9028e135c0a4885b008e15dc2249267285a51240dc8d6f1a0a3614219847716b15126a1d8ad6a4cf07bc6b58db50372499a54ec4331539511e25d807b01cd50fe19484e5246a50faa22c32909ca32bc6658cb90aee166c91a855b287f50b43354b4199a60adc23b828f168150f616b9284a867051c0a281371a9a34a416b812aa8631424181542f8092340a656cca9026e32b2933c43315ad248e0f789b89237246ca178cce923707ac0f78d5c877b0c6c196821b09d2135c1de8da7196a246c2238d4903e2248c2188d9c92370c6c196821b28790ef618d832d043650f4191831b065a086ca1883bd048250cc274814709ae0524a1f81ef24ce246c010839d0892248c21994439ade089c675543f99623294657822703da246a933d43303de0c6c196821b286623e4a1884e909ae50fc2239266a8830e7c22b543d828e0524a1e43bda8660c6c196821b286213a426b8447077a499ca1fccb1036606ec6578eff1995499e0a3814903de248ca1d843110b635d40d99072877b11540a38149287e07bc491943b08620e7442d8d751be60084839859300c615240be83bd0f160f7c933543f828e0524a1f8caf03da248ca1d839d11f20082a1fc147029205bc42d80212876242a924d24900fd50f60c7816f0a8e0082492c3570701248e0a3814912462494010543ba87610c42168cbca877330c2198dd4a87350e40d981bf18e550e66a281b918dd50d6a1a81c103763512a1acd59036635f2a19c31b065a086ca1881470292333c6c09433004205bc6ae81eb036623e2a19c31b065a086c66784e909ae0e742248de3286a50cc6ae54358a8e063aa18c4e9028e135c0a4817100420e742a384492862333ca1a818f1ab950de2c59238a86b0e746f1943383d624942178e10a863135c274839d089250c426b84e9073a11240f68925286632f42168cc2a8670e74a1954318a8e0e74a1881ef124a50ce21984311ba950c60c78cae9237051c0a4891b12320082a17c1ed195d053e08a814ea687169c03b9342a85b0a9c0c645f78bee180c2ad542b89e64694392542986a60b041c094278f8a1f5a2eec71b0bba13aaa12c17302e20902a11c11f024a0082a10c39d07421102a0fc6010bea156aa0ec6890d22156aa0dc50726fa47c429354198a9a150434c537d86be4df2181c15303fb1dfc29341f783fa0c0c0fb541790fa4fdaa0ad1271d920f948a1541387de0fb476c5411a25e3af41f9913aa45f13dc33e8727245e40daa07c49508ad41fe2368488a06f11b423e4e819d0241fc0de9036a81b16040c9540b86ee4f6e35f85190e7d209627891c9104921de303844090eb1a7c17147b98e724e1c9cb47218cea0d042f5872110ea)))) (q (q (ReplayFast.packedGroup 6 0x8545ad87b31b620014274814709ae052465f8cb1194a32bc1cf81b31c22008401f8443197a32b4979821f19953846191832d0482321c6578db1196206cc6528df9844e23f2656c4e909ae110c65e92f307da332a645c1eb1a9d321e3d984e9028e137c0a4816f007a00841cf8457190303643d94c678816174249dc39f0f6636c465f8dd1085e03641cf8d71065a0c8c1208ced044e24ea5adc7b3028e05244938df3073e2d6c0b7803d00412d6e6ba8cc30f6636c4196831b0646085483981eb036603641208cf1044e2b4a493c3c30f6613a426f80d908ad23ee0a3814911f223ec01047b3924e322c8198df3195a36c427484df08ae1ecc69484bb1ae91ece81989271be6322c6d887b326be00141968147063605241ef8df907ca2d6c6ea885b0429249e0028db10f6640cc9af84e9065a051c18d84df0292249c2128c67195a115c979821510b6321c25d8c81085e37446b78d2983724afa640ccbf1962164c6404cad828e052496e885b289d320691c81b9037e32c46578cb9247e4adc6564c67924e10946d887b320664d7c002832d028e0c6c0a48c67085e320442d821525e5249e4938ca0999f03140734b5b8ae22d6a493c0051b621ecc819935f0ae20cb40a3831b0292249c1ef83e907de37e46e8885b042a2d6e2ec86530b2a333c30b49279b6200143d9903326be15c40a38149124e32fc02b8b5b037206fc6588caf1972216ca34944f197a190477c4b5b80ae051c0a48b5b195e216ca278cbd19d301fc3af91bb259e0eb25adc057000a15c4196831b02ee00a410a807f0ebe1d748dd921b238a32f42ec865325e6185ca3692531961249ea298db1124e06fc18d832d02ee08540a3814911f22b5c47d8ad51c224862493d4531b621ecc819935f000a13a419681470636137c26b84e5029233a410a8d551c9250e4a268171256e48d469484ab1ac212144938b5b28660084a1792189c93015c012857100fe1d742ec865325e6486ca384ce99b621ecc819935f09d2051c26b814910b6110c674899f037251ac6b84ce9804a36c4819805719d21fcc3b2807f03723922699cd3319d5392627484df08ae12ec6c64ce989d2135c0a4814710b6110ca298db10f6640cc9af8ce9000934ce25d8d6e99d3015c0a4814710b600946748e491a66494c1e4935b1add34ce91f80570292051c42d8571256e51a43208f811a66343a724d23f00ae1fa43b2807f037239240a381451a0a04dc6958d7925c604b46c484830b1e37fa724c057246a3922a34c59b26461734380840e9c930f242c78e4899d300944cf81b91ad651a43f28769168212ec67454698292051c42d8db5028a0eb429a8dff1bc6120c686812d026e34c2a29cdb1000a1ecc819935f03d651a43ae921b28a613a426f84d709ca35546a6805728de4adc91a8d2910623582a38c617243251b4a37d2531a8951b61ce8595028e0c6c26b814902e2492c01083b528ae172aa29c1e709d2051c26b814910b6514aa34cdb10f6640cc9af946900ae01540298d711a6e4adc6dc54699b6207ac01287b320664d7c03f81b928d235c46a9946b9b724adc91f8d37026e344aa34cdb104a606e40f587b320664d7c0028147029211943ff921b0792161ca34839d10b63514a318d4ca8d336c40f387b320664d7c00284e909ae514e22192f2a6bf332c64a8e0d1bf6514c1f484e9028e135c0a4935f1ab2216c221841114394d7e02b83e9004a4d7aa29c05707d200940a38149085e377c42d8d5926bf06fc967935ea5970fbca2992caa8cf1a1433554658ae20e7c2ec924b0ca6169c27484d70652139497788391dce1aec221866b0d0a1852a31c17128b551866ed83ef1c15517e0a28164820f1d7c3ca8106a8bb04dc69c545b8ae20ca427285d91dce156c37e86f70cd551662b885cea8af1a1439754559a0a04dc69592871af1514e8da9080a8a350f469e544f804a00ac65e51cba396185aa26c1bf1a9951261c98164a65f48440494ccf8636135c66752dd8052009465752cb837e4d92643cdef07ca38123d9c0050f660f7c6d881470292347c2bd885b2596319c6378c8b03d600bc0e0932f07ce1e3c643876908aa31ac5a0842507714b2e3d983f307d6512268fcd1f07e20fcc6ea4d1f99160fb464047b39b6232840e287b31986192481992dc8f6736c465087b320664b2c3248e1a8f6736c46508d1f2066071427484df09ae13946aa87b300aa01446b884bb19d951166e88e3f1a9d4b2e01281c50b5213a40a384d70292216c2218411259650fea1b8dd0a5970094a1f8df30b16015c965543f885e2872996cdab1a6704dc69952e78aa6187296ec147029232fc96e858b00ae216c65e802b25974b2c99a4d1f804a347a96eccaf197e38fe02b932c9c5f021c02e92e69c4707049974e11876a00826ffc0570795378e0a38047020537162ec924a9b57051c0a284990259369e2b185651b2a012c6a44d81830608526aec477051e2baa69fc1c31b2248f46a44cfb83921f94401842f07da1192667d44b0e5d32d60a3814925b932662a5861c923710bc4cf46258f3a1fc41e643bd880a1c042e84005877a189448d8d95009600fc6a48c771b3e00140e181b51b4636446b38575080a1c04491c59b0ba100161de86251b4e32d448d8d951b3e012c6a481f1007e31dc011817d0f1e1e4c3b487631246) (ReplayFast.packedGroup 6 0x31dc6948d7c996b47e464ac4df06461cfa640c58b07d604d491c4c7b8ac60eb263bc3e91c1931be7a58c6b80f6001456cc07101cd17e68e48724826b390c09a85f904b631ac4938c77192a20ec0e08c6e8bf3096c64085a10bf247a456c81c5037e34f46ac857d107600140048191054a04dc68d4ad984b634bc6d181c31a9215f441d8005001234fc09b8d088bf337040e28d9084b7096c41d800518d6249c2fc8c7b00de039a2fcc5f90ae2096c41d8c87236923ee177812e8bf3165412d883b000a17e456c88fa98f735ac0dc8d9091f70c8c26f831b09ae051429994488bf3096c41d800500123bfc2b8819100323b9c2fc831b06521bec6f182b28bf305bc2b8832909ca0a9c380866b0bf2173241dc043245d096e6358ca11ac606fc6d8418da872359c6a481b518ed04d6721813504b623ec41d86590636135c70c820b0086216c0c6872f18f506362b8820b1c32216c0218659031a152c90c8618831b15c4105818d1c32216c02186590b9a1a3463dd2190c3523ee2cd9205046a006403988fb0355096e635825b1921216e0258e18826b390c12d8c6b026a324470f81bd1af104d6721885b18f6096c70c804718d604d46488d3b026e346242dcc6b18e6216c9024135828e137c272814500e6474416b91b9094204d263dcdbf04b731ac274831b09ae0ca412d8cb50afa386410580470086012c0c684430566335c6698c7a99af196483d86fb25f131ee9228c7a99a732d470c8009240932d612d8c6b18f631ac12d8cb519ae13a426f92c924860ffc22b4cb59a9a31ea12dc25b15b2096c0048e1910b731ac27484df19a631ca41dcd63036a363212dc1470636135c0a4825b10763864105804310b650b49678c870e5e186a41dc25b18d60c6c26b92bf0cb21c042e985cd080a15342a58cb5259e186430a820f009a20ec39752bf98d64814639425b98d615042a1857b0ae215f412d92cf18e606b41348261206531ce95f8c7319294b3e27484d7013e110a3a6c6d305d51a0e3a686829a9b35ac0da8d4ca59337040e18d4ca57f4afc6be81b51ab14afe0de81c31a8949166e081bd1ad531ce63981b718dd490e32c859b28b148be2be8213031d46d637b92c8a0f719642b88618a0bf19642b8907a84b7051c0a4825aa0670c6c26b861b0c3215e43974c6b81ca31ac7174e4980ca3d2a717c0df000931ae27484df00ca31aa70cc20b27dd385601d81029c2316641dec575077937460a3814902e201dc0104d398ade00dc92192169a67029c22b4cd380de334a66bc06f2409334e03b8456999701cc16b81a89987143c0a94cbfa6a60eb265ec5a307b932c62af81bd0b6932be2d991b3039132b68c28380994b01dc82f4c8789d2137c32a8005190e31ac0734c8b87ce4bb2643c655017e0012640cc811ace07146be4c81837206f46d14c6b80d6115a5adc50f26fe46049044add817e039a56cc01700321654a2d4927800a249c05f8c6a95ab15c42ca9348924f029c07348fb8bb2168419183290ae2518c773924b0d760b923d9c147004e4b749228ca88f1f00dc2b7878f26c9096e2a3854900410016002892704b61ecc6458e0c8f671ecc49381711276096c6ea85a1000a051c26f84e502924ad447d857d007a0644010839f1be636ec91a91e923ee0a941778e191a7212ac70a8d17090a1b9423b8c4891f7096c6d889270f6605c449d8dd509d2135c221832d063608546409073038223ec56b808310e72b541d38ad88f1f46d41d6425b8f66249c0b8893b194a2b7412d83e707da374212dcadd194a249c2d081ad04421e3c3d981711276065412d8dd11a66162c717425b8292051c493817110e600842a38add1b62329432485a1035a088495a84bb0f1e13a426b87b31276110c18d84df064613940a2842f0392242c3f281c10f62200c235852302ca0dec1c9825b246a47a417681e70956064c01648739b6232943248005124e1ecc0b8893b19161e3c196831b007a08544394add9b6232943248005124e1ecc0b8893b0b42322c0d6878f065a051c18d8149073e008401e821515ba21ce439803d16b6321c0418ad495bb19241f6862f16b6321c56e4ca5800a249c27484d70f6605c449d8443191612ec6d8878f065a051c18d81491bbe10bc7a5839f004200f410a8d5903d626e2645c4bb09d2137c645478f924e001427484df09761e3c6658c8ba8ca115a3c7cdb1124e12ec2d081ad04421ecc0b884e9028e137c0a4878f007a322a3c7c171127632f41f6864909d2051c26f81490f1e322ea2080208f1f32bc0e08171127632f401b8563007632a465c923519ae162499a933d1086211423b87950f62334c663817f04ba1bfc144837b05f9096671182590f1d321e6ef81c11a9d320666181eb20e52d6e6458cbc95a703fc917492799020c6c1968c87042a2d6c3d98db1000a32944938ad3286a2b8c0f58cad1c461e4c8ea8cb10392510a658c03f11f532b667b82271af92b8e6a2822719c12b4e27484df0ae24bcc90c84a908ad249e191832d0482226c5ad8db1194a0c8c19682410636321c10a87b3000a13a426b893b0886249c979943515a607ac6a783ed1ab124ee0a38149073a00fc010492796b636c4191832d0482249c18d8c87042a1ecc00284e9028e135c0a484431276008457192f328692b8e0418ae2994b0cb4493831b190e)) (q (ReplayFast.packedGroup 6 0x18fc2ad83d30762172a21fcd451ade00a493391c4819f31ac002843f002e0064721804f0ae217643298595019e185221fc00500f6112c56c843f0009112e90c844b009e0fec702444b809e112c012802709d24b74654923f1971112e22584e987860b7a272c01924a9112e1e18e43009e001400c80170bb2194c2ca844b019f033c2ec831b09ae32d2225c0051c86013c1e1844b1e9601bc2b885d90ca636c430a8d29243210146bc444b800a0f0c21fc04f1c86005c00c85710bb2194c2ca855b0b96033c1d8c4df06461adc39f40cf89d2137c067863e85bf13a426f80d508ad033e06784568463109468c41939c86013c118859b09be13a4004800505be08fc0c98456846300240028e43009e0cb4191859505be07e6062824083270024002804f1c8616640fc82310b320104022800903260114a3080550086008c09a8e4300fe1d7c3ae91bb23160ec41d68d57084a34e40f392f2876304d47218535033e088416fc00f002215c418d84d70bb2194c31f8cb50c2a028c30b41f99c86013c0fc82df1b7e166400894631c850b7e2cc823187fe4d2a0fcc04f0012001402094548327343c9968dda809f01ec72187b3009e0f7c3f58d1f009e1ecc72183df0fd6377c1f78e0c809f04d402782311afa064c6fd81f90b2631da0fcc04f046235f402a87b31c8607e441d8d588327013c1188d7d00aa1ecc6d181931bbe00ac09a8e4302920b7c004807103f233dc03f8d590ebe1d7410991bb2316029443f842526b50b7e1cf804f0f66051c0a482df1ab205bc021802085bf1ecc118804f1afa04d402a81931bbe00ac03f875f0f2a46ec2b781f9075e05fc02080ff1a3508c602787b3028a08c41cf8dd105be3704029945085bf013c3d981931bbe08c41cf8dd1008635642b780411a3601dc015813500fe1d7c8dd879505be0eba118c1931bbe00ac09a8e43029237ec02b82311ab2084c02180a5084a33a2118c0570326377c0fc80411a3615bc02b802b026a390c0a2807f0ebe1d746e091bb0f2a486c613817f1c66387c14485790dfe1a6432f8e37106251420fcc1931bbe15bc0158135029201fc69c875f03ce46ec95380a48327390c0a0c57b008a3d5a027c7b31c8605240278141004600ac0148cd68283013c0c987b3028207e41cf8dd1008a37520a0c141009e064c0fccd7500aa367409a845519e2492442541418f66064c1cf8dd10082013c68b813503261ecc2b1804f02821d7c8dd8795075e01dc1cf8dd10086158c16f414180fe11540288cf0809f064c3d983b1009e05040fc845504610b7e69e943284631924022804300820e7c09a8e4305be353c6878ceb0aca014403f875f0ec61e54423817f0b6a0a3c2c48de7046237aa16fc6490012010c0208135087e05143f491bb0eca210c03f933500a2014c2c48cdf19fe0b7c942443f8c9204d421f875f00fe01440298cdf1b5633ca21fc563075e04d43ca843f108e1d8c03f805119c234f466e443f8f2a158c1d781351c864cd42dc85890dc610fc6818d2502fe0a2433b8d230af21b7a21fc135266a16243ca8563075e0e7c7218c271a7a35846af82318bb2197c2bc924a83f31ecc1d8804f008a010c02081351a9236546d38d0901aa339c028807f0ebe46ec3ca8d3d075d050602780090762064c09a814100fe01540298d2b1b5635e20a0c7b3009e010c0208045001e0ec40c9808f026a1d8c423843f03f201540a041f98ec6211c3af91bb073e04d47218d671ade341432485d90b3e309c99a8d850b1215e46c4865f0ab505062b281350ebe1e540bf8827067a1d8c423875d231605049aa844b18c607440fc8230887f353c6a48d450ac619242c685b4809f0ec40c9839f0f6604d47218147029237442728425087e334c027807f0ebe1d748dd918b1a7e484c6a78d6f02de212c01080711901013e0a38149009e0154010816f1a89334e3d983b109ca064c1cf8dd1026a334c721843f084a04d43af87632376211c69f921326aa35ba272c193073e37441d887b3026a052405281e709ca209c3c9876319a701fc02a805101aa338a272ce4302920294109839f1ba204d46a48d450c9201542c6807f0eba1d8c8c5884710964cd427243b18f66390c011802b00523df41d844e588aa32021d8c83b1a9d064e3d981351c86176466984e5004600ac014802719da19241d8843f288a343c2be821303260a946da43b182920ec2676ce430292335e66b83b1814a084c1d88d4e89cb139469d8df289cb344c09a84e50ebe01fc02b805101aa33b2272c1351c8613a426f84d709ca05248dd87951a9a34dc9098425014a079c10988271a7635526a6cf7d1c8534de09a943e9a27390c2ec809d013e010c0208045026a0514689875f00fe015c02a80531ae234dca1e8db89a2704d472187951a26343ca228d4f0c8215940bf8619051e15e46f34d138f2a46ec09a8563075e34ec6898d531a7b03fc0bf4cd3826a390c0a48d9900ae162c669807f0ebe1d8c8dd8795108e34f469f80a51b4e16d432090329a7f109421f8d9d2426365269ec1351c86079c10988271a91334e0a48cd29a7704d4a1b4d1983ce029266bc43f1ba932060a48ceb19023382669c023005600a46ca8d49190310fc10980a498ef008c91c4c6f804a34a23d9c005001231bc01287b3197131be0028c6b18de01bc7028c811b46) (q (ReplayFast.packedGroup 6 0x146c0ae544f8d820b92a26c5c90e1546261b19188a89316ac328543786da0e4a845c6290ab617dc2bf8440a08b1aac815c46d15c714345714ea18c6250da341c65d0d0539de73b904521163a8273bce77037a070c815429f864e0a7c10b52158e2a249c290859d2429511638a83491ac6085c26b82a70e65510e1ad92bea883037c9f6cea5212206d48244e8786920a649f64e779cee06dc743543f821232d2a1ec5a10c7d50e628e873f0c623562a1bc637283950d61a486910c1e1cb29dbc59b276d50ce0e281b9212d36e66dc8782a85f11bc35c86871bc547161b2850f238a4fdaa16ced903823a1275fc3e31d7d4d2e1b2934aa8573a5c75281bb1db1502675294079f2e04dc7fa53ed840a0cca9dbc5cd06924eda9e0c32704294b5e96b8e96a76f06142b982b0a727040c1575383832e426a9bfc5970db11af631b86bca6f314341b28cc9023647129b5c36327310a7614e8332a6cb202c81b535f84f61b04171535b8b3a4a9436c53598d3e1ce29aad3f7110e1e1c972534b83b60904053933719854d2603492b4a68f483465a533f81f20ada99bd18127ed4cb63608926a6373a946ba9090a62b142c68f519786ea465a97cc6c7024e0b92976c11305894b962879208a5bb13e42188724a5b34a7425152d79d0a06dc76c4e0d86a60e025f9c52106f23832597cb2f17e54b4e19d8722a59f1f4c1c252cb867226fa964c6090fd54afe3548736a54f167437052758b92104a92ac6c102661cba924c60b0431112e310844aa48b0f44207522f8b561bba90cc3cf081d48568d091f8a3ff0c8410e51f58c0e47ea597cb2f032e2ea28f9cd55111147168c08150a363334c9b58150a34705d46e0519d886643c2840c4cf276d41ee38d81df066541761a481850d1e0ac282cc2bd045940ce3608df8819b061434782b4816b033405a4fdba30a05427c0d1870e49032e0a3827d232d031e06580c69efb19cc9bc4f5793ae065c4d24dd58d260ac2272c0730359007e1b9827b0b9237543608dbf26421884313892705c60b94272924b003e04b2780d1850299392633686e89c7f0d5c6c28ad89c6f0d5c6568ad89c670d541ab8a8e9a7712c469d4e0d8a6e06a4039815c9bf7046409d4df98a3a1cfa6f9c1191ff902ce1938319065a02ca6f5c32706320ac2063c0c700412a865f681151541379e27b87249bc709fc33546838d06309a6efc2b10566011c0c74ddb8bd62d726eac27f0d0e47d26e8c4f91461370613e80209b7f1a3c3824db98ef204f26acc6d11ab136d620e841f03c902ce8d680b3066536c690489889b570d5c1a98aa09b4f010c77f4da386aa0d4c5c14d9d84fe0cca6ccc5450a821b726cacd45056d364619991ad03be156a6b1c3491ac536360c282189b1332b49044d85a30a0df26bec349053241726bcc01b02611996332855a9aeb01a40d44d7183b60d24027919d042935be188822c9ad7022c0f24d67830608626b1c2171ac30a641994d5f8c72156a6acc6cb0ab5355e1a991a49aab1f741c04d5386ae054a6a7c371066522be02188ae9a9b046c28681509a9317a49f64585876616120d3c55b0d8a069c1714d45864e0872362c6bb0d8a156a69fc275056534f631186290ab506be13d81ae9a770f3c2534d3787c23e02658c58d196134ae19d942a9a5313bc23e4d258ade3f6a3cfc3e70f3d348e2c5905887570fb41d5421f87da087a68fc3630e75320620d8c809a3714148cf43b18ac20ec216fc56d05bd346601492ca9a27015c8d84ad3867e2b4a0a7c50d029d343e13793929a13070c71f487f805e4202389c05b10fd175e38985d684f305b413c4cd38a1e334a664c35f199134162898c628fd70d2c3f54d0389f64c7267fc037238933de27b93c09073166441c4c27806a309a679c049267d33c62bb819099db06ec99b483f8b3620fa418c061106133ae8d19214996b147c65a4ce9873e37425abc04b16ad339e1a3940699c71024972486580ee2192670c04b24e9337e1b2918310fa143c66981510d3e04242524cdd89e211742944cd7a82e21ba669c3650e7133262859382998f142c1ac86a728120e1265cc515262932d61ba80d102b932a6283852699034d1c2214c779992331c2754c6b824e3c02631c4fb0a652b8e8ff8150857b21f439d873709960af43e44ad98a1a04540a849638e2247ca49cc52723e21ce2493c52106f21cfa425d2010a511fae346872c8f670cec9c6475b80924ed236fc61323f51af6318855a8b731d6c0a944e98d7a4b4a225c3790a421cfc31392d2887f0de496b443b886e10ec27542c98af23712163c2c906120b1a1d8c5890dca16da16fc28f02fd08c68dd8c7a833f4c6c0cf4193927218f44b1404f809e064c0358e2e809f013c65041938326013c16f89268327392471740cf806e15bc90b404f9c86013c06783df15a9033e0c982df019d064e06780d5073e064c6e8823100aa0144671423186460e7c0c98dd1065a09046d88149028e0ec401080cf009e390c96c8135046233ac6fc8d6e846305bc0278e4325b20e7c0c98dd11b6204d4015807f0ebe1d748dd918b046210fc21291c5075a2b8c9ac443f826a064c1cf8dd102de0c8c19682411b62052405281e71a722b8c47e42318292351421f82311a710ec60278e43073e064c6e8832d064601c412080170b320e7c2b885d90ca6) (ReplayFast.packedGroup 6 0x4f7c9908a510c7a057c1b6873f0d3e52541a2826b07260b6c4d289890dce54dc082830b096e514c5d38c4f049a04547b846e794a616b452a86750dce217c8c189d7148e0d8456c54958e72147452893df134a4c849fd9537020a0c2c25b8a5328a716b47e1472196762ea43908ba6a7f7294c52a8721137d1e9612287a4a69752544424f87832a4d2a39cc73913d936c612993fa8f4b0744116473994ae1ce43d28a0104ee057c4c4850f2a122944a2981131f0e0da406281db048254146d84f87934a275ca91824d020a0c2c9d28f868e731e943888a5128a626fc19e89a502f2280413b815f13125424a99873906d2031408994e50f6a0c2c14854538f4a057c135826514a21ce652b873913111e963d289ec97472d5c9f0927b08891e963d2836714a2514c38a83472a3a0e4ca9389a514a6539c2d68ba329aa275a5d1c0c51745539e26b94e70269549e3d29453068e29449ba89bf134a54860bc825320915356126952721d1514e5289453068a5352a29c7a502be53cc52b898914aa294c19f941710de514aa6bc3d709555356a908a548f4b295c132826b0486057c528898913ae26fc4d2850f03a205e419e952114aa0d1ca6a81f529ae1e92a90c9a5137e05e4390952105e2294a935d2250b2a49aaa90c5eb2a411f0e3878361140226fc97682772a0e1f0aaa3c11528e62b62a86c35f2a1a294a39cca01137e1ce44eb5545a3061f043e4814d04520b0239cc50f028609dc1af87110492541c0e888810f021ce2a8dd1af0e491eb612489d68e731eb439c951b0459498e0828fa68017002c00681e524c52e8e0ed82cb86660b2c1204b8396f62a3c5c194bf17452a8655e8aa0aa170d74a8548558ae22152aa1c5810d2955062c0869aaa7f12dc872553d8c86437aa9ac379265a4f6c09842dd85ba54d2a62c353298954ee76686431db519968d0866509d53dee7c48fa1036e3deaa9cc60f0d161cb290ac1450e2e46b490a5537868e549aa9ac0f30cce0a1aa5fc2771adf0d74a5f42c3832e35bc161553382862622a98c52d199154be19d8cf72a5b46544385387a62a1a9c2d693870dd940ce0899032aa5706f4848552985fa431aa93cee7244a15cc39655058f060654a825525836e3b22a91c9d7032e2802a90d11527c2415a9bad37527c21cb2a8fc6c7025954761a394f386ce53ca14ac3370529546e15f8150aa33049c65a5517866e0e0aa50c33b0e4917562ea94a0aa2b11bc27555138d7211bc25055118d721b0c9e3550f84460b02914c5a3245140de07f9036aa1b4b94354950b8f061f14976550986ba0d945fa550783a20cf43a452ed84ee4bb2a50c33f0e4d51561b294549bb72b6427a80ff26ca1e0261ed1871a910a2e3d38749051607d25b5cb6b187a2dbc2f68c5896d72dac2f48dda96d752845b546df869a1b7aa82c7c50581515e1a69456aa070d3419955018afa1852a7fc6370ab552961b294a4a92f0d64a4b54fd88e619aaa14c277285150961ba80d128494eae33e84f701fe4eaaa7dc33729e153e61e78412a9ef0cfc6a454f58c16196aa79c2f10725497e08c925ea997532c3e954f186b20e02a77c6070e5553b63e9887d273153ae1a9835917e953a627494e389fe538aa73c5e127f953963e087c90582073c0ca8240a9c71834a70c68b0e55017e27f91fb0e5e17ec306805ea9bf19dc14a54dd8b32156a119c66d0465536e27f86072639536618b82e4a9af21f468f54d58bc217b48fd8a30a2ff0d9c360917ea0670d743e09183058205340ca80a7048108ee1b99032811708ec045525f86be1ad492f8cc88ef71dec3de51cb8af2472aa69c35706f9534610a857d0321533e1408332a99b010c67854cba306330aa5dc1c32185064601e8190861703fc51e42938cea16b488b94bb222508ce0bb8292845f08cc185822ea99315dc10c54c78cda1c1aa62d1a7284e0df26a6c35d1a99530e43787dea90b0dd4a4254c18386444a6a8c04b1aa152fe08d850d058a4ea40a854bd84ce0da41c954bb8ae61a52a5cc21b042e010c7ee4c51a972316c3558c50a9731aa435a8c4ea96f0ce40fa4d5f8c66357aa5ad20d28d552ce1a58011283a52c61598047056152be287836502a1330e1b28cc2a95b0f4420854ab807e1112a54d1b10fa5528e2d694a32719529e2b986930a9a1732a52c381230a4b92a51c67326e552862f88c38a93f15dc2b982b4a93b0f3c96cc51725b12af608c81131579526e2a9854b0db949c60919270a93315e430b5497a3e61cea9f8c1e127e152563ab864aa927431481e81f11e1152469d482c0a7234fdc1b2850f272151ae157946b031d523e2be8616834f09ec3478687034d4aee38d92baa91b142c39d548b8c6a18ec2ad54898ae217342a58616a90f048c08e8020a90b034465a9483a8fa52060398240a8ff0ac4023920c9b3b1c646ce547d848251ee2d092b4a6530d2c9e6408b81164ca290ac4ff23f617ec90a53818d564e02a3cc47109d551de19c8382a8eb065411654738f0651c63bc813aa5f30dc497c546f90de1c928d8c50f06ca46c2a36c86f271946c68c1887d23614f7e1b993dea8d70abc2c082b2a8d301d4098508b8836188c8454d4f84f6353aa32c2b10afa377aa31c341271951860788102a8b713fc3038732a8ab4e64443878715b141661b187ab20b1514e9c68a3ca8a3))))) (q (q (q (ReplayFast.packedGroup 6 0x57b61f18c26abcf1c6438a95e6abd71924646548f8b46125c36b4cd98e361c548bc8cd90426523aaa1c7190e2a0a9c37f9542aa831c6438a82a72a8157a6af48cbf2bda57ac6d655ed876216746d755eb8b061c6438a82a70d3557a665f80551082486c2cf92c51b354c262da93092b81579e1539542abcb0fbc70755e38b3e32faaedc6552bb5578638c87170dae1b6424182bb2551577e3538e4aa5534aa492854dd8e361c641cf94dca5470fac02b92a2a4530e7c9144cab804a009c65555dd88660eb2aedc71b0e2a082ca4755d9892e1b828c6d2fb190532fe38d871902de0e742c1855a8e27162c2c68d7288d710b42b38cbf08d5033e2c981b30e26463406755d7868e1cbaaeac1ed242d067e02d81bb044e067a77ec1ed1df9574e17994bc8bf311742f485f8aba3158c1f192788b6f16342db55cf87c210b42b383c900020eb20cfc58d033d57361ab833704ee0df439087d2a40332a49008e0ca7ab0d6427993d4ab970d042f585f8a79b0d2c27e93ccab930db439f55c7822651cc90455c586520c8c17055bda29e56f489b4f5fa18e089c7af55c384122d5aae0c055037201fa928c59324a156fe32390e4ab7b0f848af55bb806e0602adcc257133947ce8f993c4ab6f136429955b5868655d41c950999d5e414c0da9098ab6701a40d655b181c61112ad7c6f70dea443aad6c3470e5933ae19b82550bd633aaad5c11306ba07f292fc27724bd532ea658384ab530954a3b53d5867632a46aacd55106910ae33984f90e1e11b428293d5105220ac405918708f21c8c38f830508561f3a9d7c33b04aa17ac9d79476ab4f19343ab882eab4b1f0c1c055a3868e47d23e1c7c30fb556861b29398ab3f0cdc1c0559d8a0a149a406ccf70cfa2032a9cc06f23cd53f61b18938a6bf0bbc9af401f85de007a645c05d1915087e0dd821ea7e30d34a9c4dd189e6374216fc03305bd032606493f0850b0a14a7e559b865a013c2f0831b0435566601490728343018c0d0559786ca258a9ebc24d27ad0af61af82bca81f145ca074ef987c23be22fcc4f30bf14fe603a93f88f730d643dc559586be2df2ac9c4ef2aef141cabb8526ab231264abf556faade149aac7c35906aa0d4c5c3558d9d6e0fb4767558b81aa4c72ac4c3410e453e0619d8f808027004c00480a4a10f3a740da9086ab0f141c28485051581561626e8456ab070d5c56c55818a2e128aabfc07507b91dfe3bf8528aafb169c2ad50a9838606d48545215a42a0eeaabdc54107b955e61a58732aaef4e844145575863e0c541585573a74a06b41b881231e8d55c6295956fa4020e12ab6c1b3037e3a32aacc16f2ab155ae4278410aad339dc6b08da518f206f46b4556786b2258aa19d4331b25559603e813caac70fc489255618af601326a7c1451a9d557e97d82090889028e0519215088950ce63e81c51b853fbea198feeaabb01141df555b9d8e404c09b8fb8aab305cc10b4bff89e213bc5ff4b9389e213bc5c955578afa1872aaad2fb0889554e2f0804e98f74cd48d98c7a9e5b07b40f58f2caaa342fc0df8ea8aa9f475c1dc87470afe0ad294fc579253e1872425c5071095553635486b51819552e7fd910d057e4252aa4c7fd0fb5551627884ef145948560259214853f0d2414f496589e213bc4b2553789e2506aa93c34b283a1cca49cc507127150cea19952703763a22a93d4331d59548e27f8440a8d7040ca3552e78a8a4b9aa84c36103f9541604f8020a9d309ec1b982e0a9cb0d8457054d58afa4d8264cc541193136461a48d90a97f11bc36484a4a92b13cc2778a42a33b46748825453a282455c1f58ec6a87750ec72154498af60ee29fdc31f062a0ada534c03b056d299e5338a6896ab10cc5aa53b386720cec4e2477f8efe05420fec50903fa05426b0c2a11ac1240e38b827b12054b3e96793b3036e070c74453b39cf206f481652cfa0a2425c0da8eaca42b0d2402280491b2946961938ff186320ada7f7d0851d3206f48614fd387ba153423a4f7b8ce6487a7b8c4f325a53c3e8c192089b8346b46e083329cdf46541c24dd58a9a15043494a7982de05d453c4d79832e424a698c33b27652a168c192ce94f315642a48dd494d329a4542824514f134be3d9833b2349313e8c393d098673c3c0f8904297070d84a184a7789e613c42778c3294cf29dc533824714c929de125825114ed0c0e28483570605217e7f78e9f026e3e523e1c80f0a551ce60098d788e430d840a195448dcf116ca24452d86b214b49cc438f86f2485202fc6370a3a18c402f42b98a5a347a149c35906ae2b1a02fc05f29d20c5439f400b93da1ce431e836d0dce294428e815f0e7e1a7c005834504d60e4c17c82b927b62a8442f8b83049a3fd2005c00b0e7218f428e863102be54cc3738a5106da1cfc34f82f9134a0e3c3648721068e26243e18a5305262ea2390c36d0e7e1a7c4d282f92a664e944c48c4f0f861c82627d3752a6e04141858f7a8f871f0c52a438f85f20db49d28717025e2a849fd8347189e0e4a005c7390c7a1474318815f06da1b9c9d28a510e7e1c5c9ed869f025e2a8442f8b83049a002c1c7838d1fd9002e34f8b83025e2a8434f885f049a313c1c98d2f1fc61bdc0058ff1031606dc7e94c4f872203946988fe51cde002c0da818b1fa9217e5378af9297e2c8a373c7390a3a) (ReplayFast.packedGroup 6 0x21164228e250be70e7c38d871902de17ca1d5c1bb0755241e1cf871b0e3205bc2f98de4908b01ac01e884c8be715f42cf855a8abf01942f9855f1bc2036467c80e501be369454e8ccc8abf01ac01e855f109a37722afc06b007a157c45792050abe019427384dd09aa138c25d8da119ea2a7406f8c768abf3874216803d073e3d34032871b0e3205bc072859f0ab616042af8d7b1b0e01ac20092fd183a341a2afc06b0abe06ec4268da08abf163421686430abe21142da48af80d6213620080848be717841cf8e1d1e9a019438d871902de325c64186430b3e10b42ad8581193a17cc42688450b75213664b858d0b1231d464f8077240a48d4a19865b162917ce3728c9f1926348c63e45bf854a4dba29ccc271a420a946e340af8e361c54aab40119c3a37c42df8f4d0786019438d84e70e32137438b816f0a7215dc2ca855b00223bfc2f980af0c7e031422b40af865e0c743208657043621342168db3015e340425d8c8d01a6328a426c6571b52241c25d8d830372034c64d45f38e361c54af945399be214e4216842f0be638c441d8ccc8be717cc6f88539085e31a22f9cdf10a7210b42178f4d00ca1d0c7188cd1041222bc06b927b0b0233f46e382a5247a185229cce3d0a723d341e180650be6213460f841101b6241a426c5390be657647a689090b7e0f0c27384dd0c86360c0de8c9b0fc7036c22b45f39e9a14e44848df1078601943cf84bb17f607243f087e52436200c92984650c86360a29ccf4d0fc6243c41d8743199a246c5fd8ca6815f159c02e84651df220043ff8003109a46ec90d92ff2b9e02bc29c82450be531a61e184e709ba115c5fdc5bf09762fec6348d69038a034c63a4c698b7e06f40dd80d318f12fee65b81bb1965243e3f185bf0786139c26e865b0bc6243c48d8bfb01ae32cc0de80db18d12fee6728ca7037a0384636491b8786139c26e8d32921f0f0c27384dd199a035c22b47e38c8237c41e1806509ce1374487865b0bc6246c7188d7f0ace1f8caee491b89ba139c1e185e31be2246c0e491bb108637c42b1858b00ca340406d9542921f37c43208065121e38f42c58563195d243e7a687430afa16fc4878d8f17f606f4af34bfb9b1e16fc6d981bb192e1b8c2df80650376370c8fb918d1c6a37d468e95e51c71246e02e8d36921f0f0c485c4e709ba178a484c71b0e2a5402483c3c30f3f139cac247438e361c542be820b0c39185602e92c48bc712ec22b45bf9be23d3438d871902de16fc2f185771c3a10b448595f88bc716fc6de80351e9a019438a85e30b0218542c587431c2e11dc5908b110bd24cf23a1cbfb23664b0a30ace0f1c6a10b423b8b108bc716fc2b38dbd006a3d341cb80650e361c6438a871702de18543cf8e0f085a2c64485890916360eb458a85e30ab61f842c3918b0e86492c2ce8d7f1c721abc95c479f8c2a16fc7a68e1d085a190c58a46158b7e17846de803500ca19043cf8615115e196a3cfc5bf1e9a1c640b78e0f085a242c69e46158ace162c2da884323762fecaee8cc48b7f38747a6806502de33642df85811bae1b8c3cf871b0e321c547128e210c2a16f42e489070ab51e7e27384dd09aa138c3cf8e25107631da2dfcdbd19b20f0c03285bf0b52103458384771c4d16fe6de8cd91e9a0f0c032891b19aa11dc583890f081e10342df95f699b336f47a680652bda336448d8cd50ad611dc583890f0b7e38c4afb92668b7f1c6c38c871502de20ec2be8ccd0ab616fc30a4cd99e9a57b46de858b19b210bc1d58b110c9211dc6d695db1c8133666de95ed1a6a1b8c2c585a901f20f0c032831d0e2a0cac66a8c2708ee1b943f08b0716424cf490d84110cea19043248aeb19b2494c15985a5196603846b44d3580ca1e7cae88d3519a957b638c87150b021a4c37186fb1c7a1e7c722883b19b54b0e2c5864326693356720883b19a9499e03295f51076326c02b802b24ce4b0a6ded5ed1a4e57bc6de55dd80625772af6cd272be257b2afbc57700ca1c6c38c816f2bee57e62ca855aabef241c2058e24abeb15dc38d871519a257ce3298614abe310bc21695ef197620ec6e355ef854a0412af6cf4d133d375e2c08dd6abcf06e46d255e5abca37822d2c7190e2e169416c86d8a47b1fb48dd923cabcb309c3f0921b2bca16949298d7eabcb1c6438b86d70db2120c16c92511afd550eaa185b4abb31c6c38b82352879550e65181bd1b1d48f67238df12bda349a8c6c047247937d671e86e51c8d375e38c87150d2532366c781b91b6501961ef80652a86475c6fa8c8d07d20f946eb4c8d991a0f846414df580ca0f7caa191d7231a32246e983ef1be9550e1ef92fb1e9b139c26a844310761102032cf4d00ca13748c684e708ad46361ef9543251e4632aa1d543291e0f7caec92fb1bc1570e27384d510b6570c22355d9aa860f7c1f995d89bd31b8c3728db72bce37a2aecd2fb1bad4636aa183df2319550eaa183ed07e20f7c9478c8caafb0b849375543a91e579464b83df251d523e0b7857729b949be38c87170b46576269ad1b3184d344632185b5108646ec82a8d11026e34d282ac02b17f535de38d8719073e55f2696c7190e2e169436b4d238e321c5c37c948e908b415442248419aee550c6c3856107d6015c65f804b1a462104423859d24361d8c6c5883100fe34b4013926f1a0d)) (q (ReplayFast.packedGroup 6 0xdb49ed839f074234743c191830f8a205c41484571a42251c08a848b0982149a4a3c95125da251a690c34305e603741c94d1da4122b644a84c3d987a1f5245fc4ef117d341e1cf839d1a0e50541f18d1587d63ad2688c6f5124d341e1cf839d22361c4c8a14d0186f6059267ec11503f933e6128947699eb0de49ed4cefa71e20aa49ac361126933a607f95c699cb0dcc17886c129b253ca66cc2f307251d0e176874299ab004476f4cd1869a18243964ccd869a4e5243bc4ff10ed331603e813e998304fc3bc87d7070132feac1811528e532ee34f9078996f18249fe4cb3a32a2492658d39b0ddd31f61ac8c7c995f0e7c1ce841099570bb47e84ca7867638da64fc18f056932762178ff899371a34159c34b0565323613d8373289d320e3398d3098fb0cdca7694f098ef411c81c81b91d0531b62c881a298d30cec7064c2784f60bb460fc36705c1307665483591aa92fee1b19576918b231408a888e97b70d6449c4b1b9be20f8470e4b199056461c67b4b1586e64d7a54ed1f10a4921de1d0839d10ed246e289878f073e0e841ce845701b2103c459490f8a9e151c2e6490b89fa242628a8532920f07040d990ac90b7434c82081f11e1521161b492328ad315a4aea484189fa1fbe28885328fc307b406747b181be3c8a3cfc1eb1e651dfe28c84ea8e870d0ca1b45bf8a120d743bf452f8e860e7c1d083a30f1e16fc297853107c2381470484ea8f1f0e7c1ce95bc8e870e7c1ce95bd073a14bc2988df11bde4682389c3f11d7d05b606f8f1c82d705ac0b687488be70d0cae945e3849e477a2dfc52f0a62386c70e91a08b77173420645b3873e0e8428f85b28a07149c28285090a060e7c1d085b311e116d638b8515234116ce06184568b030fcc2b1802b075a4904198456185a24c7a2a5c5410a96186229cc0ff13410eae03492fc866301441f9807e84bb15942da421f868217ac279872482fb07ac017843102fa48445a04209885e1e3a0ced1bd09fa05920c5c037075d02be27e95d680cb012c0088ce92685004670e8065002203643cf401180220ff494740658022062c03295e3002232fc2ca8dfc80cb067400885831b9a46346a882a7031602bc1ce80650e361c641048e011c06345442d8561004e366c2c6924b1ae50826af18010833b00440c58cbf0b3e32220c5c01104121c6c008839d0e32160c9258011197e062c10f8c792bd6067210fc18b015e36cc3248011197e019410f418b802201940c583311b4a35a492987ef100611946d0842504b90cc60328011197e062c0ce80af043f161c2ca8e311afe20ec0dc821f2471097620291d6833b165464b418b8b5200446a8819d031609746b48d7b108235b212ec0111aa216a40c580af00ca0cc412e95e91b25097602b806504ba5702198c0110b06009c10f883b1a4246346e3425d80ca48aa10fc0110b060094655918d197506760088cbf0b3a35440328c7918ea327c0dd8c7d054e32740ce83b08413570c427418b80f60cbc198832528660714ab440af80222d5c42784e709aa17840508446802300440c58077240a05bc008818b1aee1574057948f043e387403282091bc23694015842d075a191c5ed420982de00440c58d770b021574652822125de02bca47821f00f638747a680650e2a1c5c3218209085a41548dd884304ba36b41d5943305b236bc2c486e50b650eae58283b1082a36bc6918d9284bb41543f287b1085a00ac32181c504ba2c6c58c93d508d508266db8e1d043e365c0e280af0c8605bc008818b1aee1574652822125de01948dc82d91bda37a42c48fd91a22079c2df418b8022523c71e8df11c3a02bc3218011043e019482a91bb108632c46b695411b0e08242dd86e5031508262c4818b9b16348c6bd40af8022523c1cf821f1c3a019438d871902de178c0578de51c6200ac217856319a2010c2cf855b0b0239041d58d83037a01542c68da90412062c03f875f237614e22c6c1bd0b1a192498443ab815e05bc38c871b00220e7c2cf855b0b02390410f8de50056523c7188e1d00ca329403b9205097608841d58da919fa1924028807f0ec21d8c3d8884704ba0ec4712837b22f24c4c6e340af80220e7c7a6871902de02ba2f1c011120e0044a47839f1e9a1c640b785e31c6202be48480af0b3e4f1a2f1c21f005601ec008948f1c3a1c4c20a8f4d0e2e484c3f091bb2316210c2f18b1b0be6158c2f18011043e01943a18d830b1a01542db930d05761aa493791788e87178c008806502de35dc2c08e41076245e46918dc68bc7004410f8f4d075606f43a185e28e270044a47821f1e9a019458283ab0e8638c40de85e39b06157e03b920487570eac008948f043e05bc6d28da9037a15f46bb8d6887570044a47839f043e3d3438c816f038a06e47188d7f121202bc2d393c68023087c03d8e1d1e9a00440328dd30abe37f420883ab1c0220ec3a18cc11b3610bc0e28b04875700446e9855f1bfa387410f807b08223d3403284e709ba10b458281bd0bc635ca10fc0110756087a2afc0110757523c704421f8022157c64480e51c3a00446e98dfd0e2638040328d9b075633044858d73043e034c67743ab8c862a741d547138022374c70e8f4d10761d0c48480af1982366c32081e7006210bc0e487e50ed22d041d5ccef097635cc38983aa8abf157c42285f31935) (q (ReplayFast.packedGroup 6 0x2f821d8c1e70b5237d437183eb00223594014858b0aca0e5c0b387150d561a8c6ff87ed0fe21e543f3884702fe179c12e82891c8a19048e542df8e2a1c5c61686a917bd068638c87150af21a4a06bc0111aca15940708e091b9a1c5c16b83eb0b162c3c57a86b50d524a846ff40699c9611046e6832f064a01a4033820903420b5c1748d7501ae4a12104c0e109ce13743f141a181c238246c78dcd088236cc26a81a11be2082470e41a180ce00446b285650b524a647238df50762068442180ef0f2a0b7c69344d581c2111c70440699c96038470484dd09c6350c255848500d2363c419844787ce3872034c0e11c1201a4584808507c600fc6f84441802211046b2422b9b66039465140e180223594070822b1c7a11060e081b7038636cc6c79357194508ae0708b551a4e348c7258dcd0022359418e83250e2e0cac2cc92911c8e0adc147822b1be211dc5e38e2d250e1c042e98bc50d522ed417580770c5e479a115c3bd1c5903866e68e2d01c208ac7088e3c845703841158e1d07e6489c651422b802235942b280e11c5a348c7258dcd09ce13542208d430b1a0b7c6938cf30af61d1c22380df19460414014822a8b1b1e2c3ca918b10864a041d88d8f1c8e05c42bf8d7685bf00446b280330e321c540bf82df0512391c37f9272888338b40708d231c9637340088d652b2212642a0930f19e6391c69383b123b20b7a070c0e1194635740088d651be238b42208db30b1a38f49438d4300a634e40f68e450ec738b46e6857120d916360708ca31c3a11046d98d5d002235946f8856f006e38b46918e4b0b12163432493351b1e211c4328763093201fc0298d42888338746ae8df10e2a362c66d8441160a10b4722820f0caa186a220cd5d1b16336c0088d651be215bc01b8d231c961c6c27384d50e2a10942208cff041e417c8dd8e3d1086162481f83b10c8252647234d8b9c3a37c427384d5011e362a070cd5d1be2139c26a8e1d041236cc0708cdb1b17110c8264209802235941048d8a9abb37c46ae8e3d07da38726aecdf11aba328c1f78e1c9abb16646f88e2d0022359418e832b00d64bf49498d27056e35747234d239b9a348c7164d938e321c5c9bf4d8b81be336a5aac0190022359438d871916aa36cc0728ca3038606d471e8d8f02e2166c921855b0aea11266f88e1d07de038c2244b55802235940df81b319460eac6c744499be239140088d65065e139c18e84d519b6087422481f116a9361e1938319055d09660e081eb04b1360ead785d29aff3e0c83941f782f207da6bdc0190136541229cc539132d2d7e128825716bd35ce00c857d1b8935b600692829a6f34dc6b68f29085a3c726b6c4310866449269bd1591e6610bc8994d3581820592690c2510709346e19b93bc9a0f1a9c3dc4caf8d4e4f12655c27b23612a768c1958292e31a7c68d496786b2141c2798d2092cb0cec1c048f186ce23c24afc2ed23c124f62838d1e926b0d8c4b143a386da0e8a48dc1130b7d243e54e937c91e30bb483c48ef86ca2b62474d2d7036a070c859439fa6ba0e7c0e081b3212d23862e48708919b07c40f590da846f08dc2b048c58ea61c9245cc32f12bd22ce1f383f31d6522b6839956d210d14be27b846d01fe20321cec1bf03660704748401980320e740b188cc803322b400c852e911f004410a452f873a23340b0891b0a5e22cc25688e106b222e4443878706b2223c28788c502a122e69fb873b0a1623c22d9d02d207a06e473c439fa10a06dc86140198c5600621cec5b311720e7400c862f073e23bc47483a189e22fea1cfc8b90a0e0e741cf83a127ee0d94443878702a6029c22b85172aee13c44b348f3a25e45241f28ecc91b7440c87883e321f922e600c862b11c1227e86c90c907c6433a44cc343195521de0f68f028c9f412484181bb207515561af8962873b0e841ce85550882006431588e1073e16cc42b888f014e4e422aac5b30032182c2f088770c56238446d8899111e13cc1a08547aa364fda06bc0c128f900662d9801901ae223a00cc555003223342a3839f0742147431e84570b66259405388b908ba193a06bc5550032233438b839f07420e7428e863d0d2e029c44f8361286213b48d0942101ae110a327c8f3170624f22dac3572b51153e88b91130dca44622a3c5550032233449a854f0a8e0e7c1d0851d08ae16d42e580d91a0e22ca2dac8cd0a3a0e841cf84570b6a036465745b5926a243a0c9c24d0c9d00662aa81930a2a0e841cf84570032035429885b501ba0012476c0a123a522fead3852a8aab153c2aa863f1a6a0e7c1d080c508ae144c46688ed117e23324afc011042d23b644788e10f1f0d94abb45bba25e45241f191668a07504ca0843a3868e0e4a0c9c5b30a06153c2a3839f073a16ec48d88cd0f1e23b4284895f105221f41d193f706c2064a4afc78f1236233429384ef12bd0e8e43e9183123623341cf83a1074614240a8815327ee0424053958108ae147456c89708a07246c46685550a9e24d431f891b119a34d449a839f0742031422b8517117e140c414887d111e4fdc4704d35873e0e8428f80d108ad259e56c896681af178406b804e926b16cc49a4d3386763522690c33b2405347619b8e0c926b24d479d495189e656aa4a3c34319b124d6447863d0476251c1ae8934928f142428e95c90d3e) (ReplayFast.packedGroup 6 0x37c0b7838d10ee3c441c6c16f03e207bc824418d873e06344488343071a1a6c475817102e625bc4b580d51b8e09044988245218d23ae2a485590d2a05c40b788f9125a31da34dc38d06861a6c47c8dc712391a6e1a1817102e6005c00e889112de25ac06a815f1b8e090434d894311d624c40958113032e3f924b7c17102de07c42d9496b82e205bc4b581ed0b6525ae0b8816f1e0a393c0da8ef4929b3a140dc903a831b05c40b9817502de0634199494b82de05c40c6c18d112125164a28973129a19dc4b7494592d62514339894a873f013c1cf91ac98ef31dc685908d036a3a8a6e2c0c10481193e0b8816f0c9d252682990c503d63c621cfc34302e2003c00b816f11220e341cf89491ba602142058dc502de413a6e9c34311220e344a48dc7871a371a6e6ce99036a42126e3c17102de16cc6e2c179112925260b78171123a25249f6816f02e20e7c0078017010a102c860494982de05c41cf8173048a094c498894904820364329909892d719d433e896a9b8705cc0ba83452ab2554c1994daf8c260d34aac4d0b837e06cc74a4c1f91ae17ac44a487588b60e9c893469b82e2005c00e817506ce36bc0b88175183d0e2e43a93c4851b09dc9d5422b86b208a66e08cf68203040411488ba820322ec2a4855904561a6c00e800f0202228446b867d1f9d08ae69384af1176058c0b08229118222a465f888a845303fc4504223844608a47d983ef1f5108a61f283e91f55088e7318e6107c239920adcdbd114200740078dbd020237240ad88a9044637348d6422384ee05c400b801d02de0d441b5836906da04ac445889b11ba050c08992e50e223dcc7f28fd50f020a341c5874904463fb20adc01d001e36f40808dc902e205cc00b81751b9a0ccc0ad88dd06f20ddc095888b1136044c7f281971121056e19b94a511160d4c19b827702e20dd41bc815b1136237438888bb01fe342c7c48f3d0452089c1154dc190f61f74acf4dbd801e00740ba816f272536de3e984bf267524b6495891d0cea24b26d7d51f05c536b6036807510ad36a67fc8f9d026e3aa23ccc7990481366e2738bc50b2a10326cbc36906860e4a6c9c517079e1a5a656ccad02a1364638784f70f95362e2f88d589aef4b6408491c49ae7091c4384d698a0a2c3a23ec67708f9357e36786c909cd357628984a509a214ca6acc33b2761355e1e795809a7b1a1435e4d2d83b634b269cc1db04c234b612091ab1ae6085221ac3a70869349e27e92f69a4751cc0a84cff86961cba679c51509fa33862ad873e99b7045481542df87de0b7a108c20504220cca651c72f099e135c39f91ad09d131d694e927e989f0f9c230923b2589015601583ef00aa511a049c1ef012530b65ab94d508892f7e1a6945727e246f42fe84e68ab716748de85d90ab52f1e3608cb8978b17642cf84e6976b33848394b55896617243814b1b8676095ca694b0f89de149a584c36527412c1619d938d232a31a236bc6dd12061b5a57ac57f0e65006600c8d90920b0064a9348e58032468a462c0191b81017e00c805e90ff0064a43483f803253fa419c0192a21069e00c81a690630064a4548278032357a406c01921151fc600c8d3c8d7b006435e47ed80323a823f3c019287102d600c80b4818f006406340b3803202ca225c01908951f8e00c8d5889d30064274479980323712164c01905911cc600c93c68d8b006436246a38032508a350c019283d17de00c85f68d270064a0e461580324eea2d2c0192745165e00c92568b1b0064398455b803247e2273c0190ab5008600c802089c70f9c96d861489bb0bbc8f044d589e6141c46244a389ee2032224c03f0775111e0f182e50351110619d8d5725a50ec62798d3085bf21fc92092f084bb00440e081c518e108ae911837e8413313c3ea419f8c8a067a0d0c8e311ce0914472418b8b160972070c1b3037e31d206bc0111ad2352c0da8c7880d338b40d080d700d238f46e680111aca1c040708ca3036a06fc6c78db3107e1122070c0691c7a373438080d701c200446b282091b6606cc6c7818b0971068606b80691c7a37340088d651c5a0ef42cd8d8f036a06cc11540d780d238f46e682df01ae01a471e80e11c12373426e84e30762165c6c981a105b6128c1de8b1a8763035c0708e0909ba138c1d884a109562c6c98c8ca307d238721d8c4b91c59068638c87170b2e1b5a06bc0691c7a373438b81a109060b7c06b8d8f1a5a2c3caef8b0a85bf1c0471640d7803201a471e85950342120c0708e091b9a00446b2871b0e321c5438b8905161a2c3c948855b1c8e15742ba8df101ae1e6495c82bb0d6a1b84725418b89ba138c0c541a180322c240348e3d01c238246e680111aca1c6c38c84dd0e2a138c2ca8905161a4a442ad8e470aba15d46f880d70fda49446c7818ba56e12acad785a481af00dc8dd8795031619f40bf40699c5a038470484471b9a01a437c85a51b1e11040708e090b3a5782034c44101c238240088d651c9601a4651802900ae0fac06b8d43246e20c206bc0e11c1201a465183eb002235940148e4b0882162c2b285a9072e059c38a871701ae363c95192790dc637d416f82bb03424ae49548e450f321e5c35386a10f2a14fc61685e7104d0b7e0708e0907d600446b280290b16159438b82df09aa1aac1d88dff243a485a26ad2a90d4e)))) (q (q (ReplayFast.packedGroup 6 0x32366a8844498ef21fc65a41a586de076c12081a50e2a0d3463b8615028e533a63bc34d0e2a0dbc0ed959b23c634e263ac0a702124b62638cf9f026e3aaa466c8cd1e19069e17781a69257090c49542118022084247bc35d11ed319619b8e36983f141c6574b09828a465a389c3ed0e25250625d894094f30044830497380223bca422c26f10892156329885492bf0d9c4af496f88160eaa4b5c2ef191922e62b795ba81670c8405941918aee064218ec31d117125560088d4692a70044638494f8022356a4a5c0111a950a2e19e828a85970dbc16542c386b60b0a4a2c71120b1069e1b781a6857b1c4415e4943a89248524a0c5a12ae524fe105955e92670d6c6d84931866e5312497c3372851247600794b291f3004474348f5802235f246bc0111ac1234e1ae92ec8fcf0bc48bf432f86e61f9a059c32f0165233e28c8d5f0e7d232628c88b5868e0db467048a9850619aa452c36d27b522866aa852691370d5ca72488b869a2472422c0a1249105d647c85570aa2090c422889b068a55642f0804f02ea222c304863e9117222c1a282432ab21784027817511422264469815f11e905d60b981750e2e0db419948a1868a0bcc6de488b91ae090c0b9816f068a0854aac85e111420cfc05088b509f21c9443c880f02c623240af870d1115226e47c8243113655641a6836b86d622a244dc84511f222a445288cf1135246638a9502914b18241b54845914a23e40b8817302de090c454834512322112452c8f9044205cc0ba8243284a0dac38a834d2ab21784027833306ee2292494c3770665246606a821491f3090c0aa892111f2095c12589290c5e246246ec02f265e485a452c89b111623741b793551149233e12788ce8c9f05c4327892d925a42440db90e8925b06cc0e090b2925705c40b785b3036606fc74449259b8605523a6c3570e9920de1278836923f09dc14a491d8c12556248bc2ef056124560b8816f288124461e78c7491ff1cac8de834b0d3104069e6810091833a2c0db8ec2906f143c41b8d1e8cf74d2c9fb46718cf619c429f4895856e1bfc15746f18df21bc415a474d9b0a353234dc16102590dae34d88dd06b20daa34dc8ff118224443a6889511490dae1b5869b11a524461b588d311160d5c34d48ff91ae0cec47f8e37111523fe0b088d70676232427988ff118238dcace888b106a1f741c2838104860d54a12889a91ff235c46493d511ba0cec0b88175112a22943a683730da6222c17583570212244244ac36b11a60d4c34d436b91ae0dac46788951192245446e835909e60cec0b9816f1952259c26a8835048623fc2f087dd22fa567c4504915802e0074489888b06f2249ca9a932d27b6229446081191ffa1be480f491386f6024244ac895122618ac46e491382c2222c1ab84fb06761524007850f25ee2c2425987d3077e0e0c8e980a111fd2256080817302de22d427c8161111618ac46e8cd727a2528444a85e104de45f245dc33b12490dae46b8913020224541c287d5230e0dac60f94a109ee22ea1b5c33b122a0e143ea91871a9222d43e9887d230605cc0b78349014236f410a821d05de09842f088a51136528425f8d1f241223741b5888a922b095c448491391ae0cec0b788c91226090c12788ff1136509444583570a1217e445a80a1094e0862489c8d71226228411488ba9227235c46484f3067605cc0b783850faa461c6a494a1116a178460f80a10692087247fc8ff112924462848cac920346dcace48ff84a22242114c22906124eaa47ec50924111ba635586e886d705141b548f78226411247ac88b114a2d6c46e48eb9daa407c09b8fc891cf505c3e948e3818631aa3a6c37102e205d4093874c90ef13fca77470d8a121b6627985268d3722ec69788d68d2b141c39d45598e22074482c44a78bc234aa1cfc6e927360e121b5c71706f246b20f4cdb9295d06869cd86ec831b056434b415b868217e20aac18d06ce07a40aa831505e6056c2534155894e06341b4836706da0dac00b801d02aa24bc47b8941073e04ac0b8870d122d05562ac818d06da0d9c2a886d9094e0da41b5835102e2005c00e812b0d2a0684287869b11fa244c35481131fd2089c0aa469b82e205bc34d86a902263f7c0d98fe88d3724ac122893e8d2b05c434a869b0d5223d449f870d832e044c7f1469b82e2423c7f981970226239a34ac8e312261aa40898ff2894f07a40c68367123e24041b383691266091425382f3218d129e1b383691266091418a817502de1a54253838905611a560b79048894f0d9c4a9855906da154436c8369126609144aa836b02e2005c00e816f0d2a06dc9f690c721da43a435392910256253c201840b094d1a560b89090873f091448b438d82f2091482441e9831a0da41b3836d06d60d4444a88dd1142222c452889b04ee050c38895070f024b920c6c18d071a07a42a485590e2a1a544a28e4683d306340f4839f11f107a60c6838d02021a6c178839f0e1a1c5438b816f11fe245448b891112020cfc279827706be31946b28db303d207b43e4946e8d37063418e8392871b063418e8cd9031a0c7438a8a79031a0e340c6839f82e205bc6d98d8f036635921c6c2ed122624042ac87170aa21b6448b86a91c9506360b98175031a0d1c199838d129506360c68894871b05cc00b81751c5e0cca0c6c18d073e) (ReplayFast.packedGroup 6 0x1f2c3c083590fa21334089881501fe229c45186c7112f0bbc383448791aa33cc46f87d1111a121c46c47d187ea23443e8862b11bd1fe61dd83b9001255ea3e8cdb30e9a12bc287814306b21c441fa839b0732234445e84f5186a1f3c46c87d3274e0e0419c88968e9b227446143f58e9a13d43e88db30e7a0e541cb895d08b622744b484af12da16ac1fa87f90fba256448647d1884a1f446d9474d8e9a1c446d9850f0286249444093f6913b14345ef91fd2b051d3646f874d0feb093c31e889c8e9b36cc39e88b108b610943e883570e9a1a0c46c474d8a2a1cf44588395072e13f43fa83f50b56235499493df095e228c453874d11851fd61ab87f50ff2460c3ee8ad911864c848bd88a68fa31f4469e88b69af70c8c18d87ec9a7b34f428788d91216237a69ecd3d1216236269ec14307360e6445e88df09ea1c443e68d7a8fa334f419d873d072a0e6445888b71a9217a422d87d08e7b1cf46d9c1611119206640c87da9b5f046449847598fba1d649e7837c9b3709ec97c4c7788461034209803f0711003e130800e902b2b64461473d98ee349c39e448789fa14cc2888163090e4ca446188ab18ca228a243c8c30e22121c46a473d8e7a236446188bd0a1a050c1cd83991b22205239ecc7711b21c3c288853309a213b41e7958102121cf41b2850f09991cf663b88df0a2214cc1e7885709a249fc318873d01b220fc90c8575082530d661a88d4899b050c1cd8399099a1e240a84ce199c2029c99b81529af7221c9fb4487872e121c6bd4cad86ae32b26bdc14307360e6428687cb102b20545ef4d778d7e49fa6afc3cf118534f627c88b699e70e541cd867309ee48c43d94ce1879e35da571c6ab06ba046c5714487890e4ddcad04c77895a230c2868bdf10361e24ac18c7719c2237c08088aa99c314345ef881b0f1223ba63bc4ad18ee230c28688bd02860e6c1cc8d9111b131de2568c770a1a230a63bc81517be230a633c3730fd930d61ca839b07321c3c339938510392f7e1cd8397022a1222240c343249d11fe23f84c109012f161a5868d24a9241e48393028407080c46b495b8cda461c7b840c7818e05724acc2570709255e392893b89f213dc61a4937895e1fba159c27b056524961cc839b0f95121e26084bf0d4e121a251ccf7094621e42638921901e2c3a48ac4fd0dfe1be4397831526a12416038885c8e6713f439948cd9e5a2332467c06b08064bf2464c36d068e13fc44848b581424202341c5e91b650a3e1478682834b07040bf400f801e0692448c00f19c1222e00788b490ff003c464483f801e233a41ec00f18ed20ce0078bc49063003c6af4827801e366a2adc00f0ab520360078bde8fe3003c69e47ed801e33ca3f1c00f1af51cc600794dc8d8b003c4824665801e199202fc00f00bd1af600792288d47003c43f46a1801e20fa349c00f1065069e00781a68c9f003c4184615801e209a2fbc00f101916ce00787f08b4b003c35e458d801e1fb2197c00f065d02d600780b4818f003c063444b801e112a2abc00f0fc513a600784e88aa3003c3984549801e1b12273c00f12750e2600786a28423003c3504175801e17da0b9c00f0d2505c6007861482df003c2d24155801e20f2080c00f0b19008600784e6803b003c01040178422063a007c91502ea154400788910a92256432785cd0202055400b80d90aae00740b294250c7d005e00b89591122003c2a885490b9a193a00bc00f02aa256c0ba889112b205c40b78101002e248412993ec82ab05d438a889112b205cc492838901be16ca00bc175001e22444ac817102de36bc4ab88ac801f003c4ac81751116055449b8959002e439248acde91bc1005e007891512b2224432785510a92319a007c959122a22440078017010a1724327491592b222440b8816f27da22440b88915036625360df8e96922b22440b8816f12990dae0dc8e8482eb25641b5815503ce05cc4488175122937a6448825102e924de44889590aa215240ba864f04a209142e6862f126d378644889590c9e431c6f0870121c93786448817112b205bc9f6864f0aa215242e8840b21c905ce4ac817302de4ba40aa4ddd9d02377485881b51dad37760e181b71d25375e904918522f536163ee95a8803b005c00e8d8502c91d3619b874c9ba73c6c88384312229237604388dc8a075044281916707e23b326dec353275d25666de889092af256c4ac845d12ad371e84d9057036a3ac26dec0e51b8e15442a4817102de23a42e68dd31b7a415a6e9cdd30aa2371c2a4816f02e223a42e681b51b7a426a6e9c5511b8e15240b7817111d217347588dbd8e0236f26e6d113213606dc82b4dc7912205c40b780e50cae23a26e1c27102c936f60b8816f1b7342bc83e81b51da936de37e8fa69b6713e46ac4db19cb207c476d48e991d24b5c81d81bd2105363e28884af18c53616a9a843e9afb45ec0898f009953044c6544d658692240a6b0c4f31ab124ae1ba89188b6705c40b785b3125637326adc5d90cb535460c188e48e8303ac02c8740800f0164043800685030a04a0045538aa618626a5c1910aee05bc99385990806173c2e8942f0fe1062e1f5818a9a8f0fa491c4d398e0e56bc385486389e619d443187de9a1715cc2b8872a99b30034004813099af00f492d4caf86820954737872499530d5cad48db7275d)) (q (ReplayFast.packedGroup 6 0x6f484d4ded9bda3ff2779c5411e913b7e9b882189d7f145c25885c9079e196ca8986290aa1097612e8c969d6b439476a81b9215d3ace2ee863e9c23134470891cf09413a8e10d857d04293a8685581b91d992e6627984f117313a5683d80209d270cfc50c4e918ce6285a745c9270d921692744d495143624d44e64c9b8d1a51fc64d4e87881a00fc2094e838d1e170c3854e81a50a4832737cc0f0fd5250e1dc857f1285393e31b85a50c223632725c4ff0d89391e67a8a449c8b14649ef4e4189de283a71ed2fb043124ae0ed892a9c734fc471accd10d0a16ca717c33b14c538ae22684949c4f051ca3c4e258826103c2ba83c09c43077c10d49298e2e076c4944e179d52424c0dc90be9837475c2ba92ce8b7314242dc4c07a53a12aa1cbc519072d04a6094812100392ef625d8e0e97772ef45dd8c1b0cfa30125decc07177a19cc5db4287850e153495a4d9b85de366a708c4d11fad383e13d82ea8c2318442ff80208de70adc37982ae803309ec36a8018853b004414e4d15a82a1c4c68a911a9c130d8caca4e07824a0e242cb808c9c0b17042e38020818f0dd406344a381fe128a701c1df04390b0e35482c29c0309dc6ffc197058125364a6903a8aa715142a94df78d3e25726fad1b1105137c625b910e9bdb04dc7d34de98cee1bba6f0d183066e4d3a079c0f30481376607f83988bef106c90785f69a534fc42744615a7e2515c30a46b78d6e185262ac0ff027503d607a946898a719dc07f8d28981f183c2fe802096d313c449a4b498cee03fc14a4b29981e55345e84b2798aa314c5f74af796922da2486caf7164e1aa459448ab8a3a243439f95af0c221a3c4554dcf8a8a4c925b3ca49043e26f25a4cb670d522d226e0c1ff040e0cca6d9c341120135f61ab8d7c9b2b0f4c00e4d8589ee5282560c35906ae2b0254fc357153d22de45b93328e83155c4934305860a1d02003c305000d19c618286708e9f0c143a74821860a208229fc3050a7d207e182881e8e970c143a54745860a1d126afc1dd0d452a361ab8355151934f668193b523a533ce259944c84db0d141364ceb89f612cc48444c589664bda145c33b06aa0df43ea870f275e17ac0e88ceb098a0a2a098c0cb047a04c246cc25f11b11b5e6ce86d6991f323c5254cef867e17e2657cb0f14752a7e1a98a9e991f1f7c4f54c8589e633bc38646518b5a194263fc5ad27964fca61ad38d235e4df25efc7810f061d243e2950e92db0d343f649698a3a24324aed50b241124969f8890d8e7e1adc2d2447d81fe11f215cc359049e0ae2079c0f311bd24069c691b7161d237e039813091b30bcc6cb48d58d1216ca468c24f0709232e31b880c91871a34ada48bd87ba22de00a847484db09b4a7948b185da32aa455c1850b09229e36988f091470d3436f83b9289215fc396489d8d8e23c2449c631107d17162e2865a911b1804ad644d98d824f7c26c82830266189c310821129c20082141c28328cd222e38a93290fd60d2c34684d10c0217d465184e9063e19ac313821090471b0c35c8020903b0d6468f8d851111206e2378de2902b0d34367883102e6183c0c28d94901317a41278d588feb11c405a47cf8a360e240ae44879b8252821fad2cf1fde09bc5ab439b8bd632ba1ccc3370cee121c1c043978da61134255430d814e364a183d3d1048e54b2182c3f5119620541fa88cb060e141c388839b07320c14186815f11550c161fa88cb060e141c182430d861a2232183c30711860fd4465839b072e0e6446f85190fea22340a185090f9e22ac1b688090e7e3dfc70384971c5520261fa88cb09da13cc44588d88f9f237c40488df07ea232c3e788df0fea223418388c307ea232c22e845f116e22c46c980a70606205627788bc8feb0c1c461851907ea232c3fa862b11a2117422f88b71162030c6af86968feb1fd4404c62b11a11fd60af88ab07ea232c3e7c52b106a1f743fa8384872b20b4295430d82863dfa183c39511790c161cd83990a4e0c344148307060a1f3a187c4f312021f7a186c39b07322284186830f1efd1f2e28e88c8899b1474445447b8dfe1cba1cac39507ea232a1cac4cd0a16120c1fa8395072e13bc3e588091bb2373c25a840108f631fa404c4cd0f9613bc285848307ea0e5c40484b51bee1f4423d8c8e901313343e584ef0a160e5c404847b8a4e0e541cd8397105220ac409880b091204dc23d4809901237dc2038c8490130fe41fe8c8e8fa301acabd84a885670bbc15947cb89de142c388839b07323dfa266c4cd07ea0e6c1cb88cb11be22342828d691052204c244878982121d36061843e8e7b065c163447981fe11e2266c3f507360e640a1850d022a2f7c40d88170f120544187881d09de232a1fac3f502c622aa243d54908fd11e633b847e87eb0fd439e88b087eb36cc1fa88b7099a2344243873d117a11e467988d8899b121c37183f50c8216ac3a684cd116d1d363a6895911251d3624387d30faa505c8c388df1216236419d938d117913362668395072e454c89185951045133620d85310e7a0e542668961227615c42cc85ca899b14c439e8069258e38ec9f4448791aa0fd445b84fb1b6624dc3a64479883613ec30394db2a461cac022929687eb0fd4468862b02c222f446f848709ea0e6c1ca8711073222340a1850f0f9e202423c866d08f6) (q (ReplayFast.packedGroup 6 0x2056610845f1881188e70480db0c4618ac40a4623872a036c3118a6c95070d541a98b7e94db287422f8a328c47188c79d484b86aa0d5c544462381b63824311862b2a8a417c51c462381b6382431188159736551439dd5771471188e061843f021231ac06d8e0913a228cc4fd8a2d049e45ec3eb8779027603e407f881513cd036e06d83951c12188c31584f120be1164515462381b60e54181c45d08b2289206dc62309e20e5470483cf096231dc0368fe3159a17242068e870782160c2a080db0e760c0c63a81fc8e7712c41e792750b923f8c42585070e76221c444880f0fba2c3c545904f14d9212e5688a951096020454181ad1c8e29d206dc4b1079e17242068e87078215ec77c92750e56196c06d8280959b3f8c25884f108ba3acc0539431159a141c39d8887101e2c3c55c4c77896231dc83086bf01862442830c0c31d673acc2ce89109fc70d541ac83571529188e3118f3a9f470d541ab8a908c4738247f186230c5613c482f8a61018631acac784f120be298c6978a448c473f8c1ca84590c4618ac0618c6b144e13c4515941b13f1188e7f183951c1218ac278905f14c2030c3148623050231ac278905f0c56563c4ef8fa30c12195481689c705ee091c8634fa3948a1b1417b810513ea376407f842d1f453f8e278839508ba11647048a25018631ac5738fe31767249c1e785170186115c21f842309362ecc1c44fe3aaee2972573c35314052056061843f0a2e0f3c22b84230712020c31b8631050220547f186c515ce104282fc3592aed4136279904ca0ab188482a505986ae228282ac34b205a05cc268872d0c0208444188de2a0a70cec51b504d867622825cdc35506b22e6a7ebc3371141391e13789069a77391c414406d8a2e0f3c25895130d7e35dc69d891108e201b43188e051d0e02e400e4c7789620f3c2e4927518ee103406d8fd70af6196a723c3651c8d40fe22e8a14980f145c6034e39a86207f405381091c7138267048f3a9c8f0f3c28b918310fa054c0a880a702124a749ac84aa9c1338245064c778a360f3c25885c908ae31dca4e4e09818631ac72384f114363824abb502d869605cc397502b82123a2605383969c8f18ac1ca8a1508ba283271cc517079e4a742ad84aa8fe31a2c3f84d618bd252825ffc3a708f12e6641a87dd209e26b2348c69111a90e5e1e78f4b072d212e1aa8d60872b0e5479d47c3a86a20c21cacbff018631ac3e18395173238e4829884b13bd38e606189dd0c5631ac4e8833b20a630f44ec47c397fe0d543e1833b2b491f0e3e1839514ee2ffcab38a629a8b0adc2f08d4497ff2ffc4e64d559eca42ac11390de97ff2ffc1ca8e8897ff0e54506862b143214ac50a85e9105e1d5c326824d13351f0e0618379087e37e424d902d1ecd0e563e18bff072a391c0618c6b2b1e277c28389d109e238e44d785290672355271cc0c318d6272c71c89d919ba20d43ee917b1e1b095c4ca4e478f862ffc0618c6b13be276c4e8953713951f0e5ff83951e1a1f0c81f902b2a8a04147e095671c8e03fc4fa503fa07e141c49a84f113722074519503fa07e271a3e1c39517fe3c340618c6b1c721f0caa28934a08720d43ee904f134d1f0e5048a5d049e1f0c8bd4f0d81862ffc1ca8f0d14c228d4820c4f12acd3c36ab8824b0a5620a443e8f0d26fa4132786cc6b13312ffe5ff862b072a411c0618c6b087e0424295882d106a1de43ee813b208603e440a4bff872a18ac5ff8f0d207f1f0c6b94f0d938235e6127957097ff030c21f8bff01f2205429c87c3209d2ffe084852b28e220b25d9c0831e190e564e6839517fe40fa1cac9cd0a560e545064ae78af618621cac3950c5620bc3ab8a1516f226d21caccf5018610fc635810927c60e5417b852b20822ecc6bc8ae6a08320a43e089f7133638061ad8e00872b030c21f8109102a41543bc8394902b41043188815124d415607c813a9ac3091c2f88d60a0a7277463489caa09f092c1c2504daae2092c4d6504793b226bc822c2552ae1410e4e58d1d139141061bc809d013203543e7503f926a286a81cc34b0d221cb2816c927014e10fc24d915e96f317b45bc4d73867235ca183c33b060d40ae3f5942f0c0216ca5bcc2490c99243e283890e96ef2ddc2f48b789fe750bc34780209fd3527c2e64fe38c624bcc3624833a4da20ca7efd3b31d2649f27ecd321274923e60e1904885474e9428b8ca505460b5c25542a791f20a9c3964fd7807e0f027ead35b09553f4608488a69f1312f48af4eb3879e3d2c7594e218042303c7104eb3879e145c140929d1d653e0e0e281b921653a860e281bf2105097612e8c78907f188441f46d58c8a45a2366cea121bd0b3e36686d5059d3dfe2ec85950ca618fa7b8c579056d3d367e09019026e3b326b1c31d068a358c1c9483f86da20fa449c36d11253d260468d5104392beea0d8afa9e7b50643964287801a0a1a74ac8d704290b3e1678e9492bf1b4c4af477f8e2e1dfa703cf47023e1f3c2118e069e6715c4a644f2d864e03dc2cb4f0d879e104c90c859525bd3c2e4ed89dd0fbe27221eac46f1e1501e61ea8078872f145c1408457253a12ac1cb86d51d650a061e78856824304841404f0b8d9a22a2483c907208642240db90e09e0b424487481b720913c0638c861106393be62068413007e4cc277ad1131d62) (ReplayFast.packedGroup 6 0x23161ad81970f4916e641491830b7122362f6938a902b17c462f46cf8a320db439f86cf0d9209c441f8211111a1f0e2b9865a8a6f14641b6873f0d9e1b2443f84d704d61f0c60781df1ac50e8699484cf09a20bcca17868d068e09ac73789470d860c7c3828c9b0b3212aa1cac2752655036e4f38ce913f502e60bc8f78811702e44e880b9118a022c27680db1472133453b408b811602e406d815f1305022e06d808b114a0e52045c0db01720e844628a912b562e0ca8480a702122aa429b845f102a2fac5f4808b17b120561cb9321102914de46280b90a462b345f58be90a6e3e22566c0b9118a4c8451c4aa98a12149c415950901722aa44fd91872806042446280b901b628e436988f113cd2aa605c8a3495233104ad5932117cd23165fd84ef017228b222cc93d110e203c56643a1817227443158395817228e4aa28bfa817311641ca845d0172036c1d088c5175e4f440af88791522203c38648c5918a0e861d08b3907422aa406d43a181b6116405c83a10c561f7c0af84f127a221e44078991159b14242934459872a117422c89d908b22b3459cc62b13bd2b3606d845915532cf446bc4f10f1d116622c88c5872a036c1d0815f08ba14a44c5845d09e256ac9908a028a53117452e4459872a02e406d8529074209c445289c7114a116475f8a2a8a5313c42948bfb0fbf18ac53145298742057c249862b132218ac13884f10a12149c415918728062b4444c89f4892718ac530439589260e5459e80da8927036c24988a5072a057c27887df0a52141c4c847df905221f449e899089270e5424980b901b6057c295882b230e263c4c585e9131a3dec4c24501931e2a0c6a4898a872b140406d88a5072a13c428485291052460c24980b90fbe0bc41b384f10a1214a44148b87116309ec8d889de8a030e5427885090a5220ac8c380b901b6140413588b116f24f44ad58b3891634c8406d80b9072a052c4584501872a13c428485291052460c28087df8a1216e690489ca8a030e5424980b901b622645c3439589e21424294882923060e541b085b902a2029c084850109625272280c0db159a0e5424987df0a0213c41b085b9014e18dc0d58d548fbf142427885291052460c1b0815102123a242dc45018a1213c4294882923060d840a881090b72029c1cb8517079e4a747ea4493872a02e406d84930fbe2cf2249c0db01720e543ef8b69118a09c4291915f1c3a386c0af8501132214641b6873f092613ac9d284511aa923160af8367241626423efc8c50fbe235c4ef932116fd235e3ef8b7f09e21424294882910fa334c34f9183295e04243ef882b11e230823efc7df118b12c48af47df89e20d842dc80a704e21f7c7ec8d548fbf23142788bb30a1214a441582711132461c5308a630fbe27d2462c50909e234ec2944395872a036c4628b3c872b036c1ca88c5114a277c46288d709e214242948aa91051235e27885090a5220a443e8cd30d3e460ca57810901b602e41ca88c511ae23c45c3c50913b2277467789c891af235c59ec15f12f1235e45284f10a1214a4414882b2306461c46b8bb127a2482459e826d170d235e27882710a1214a441488d71553460c97289ca91af0d9c17894f3062e46c2462c0db072a231446b88a51551235e06d88d7118b231406d8395114a13c45b48ad09553057c4c848c581b60e54554815f114a2312554c39501b61b1c17884f12a12042497583610b72029c5544c21a30e0c0a5f0c6051b192f764c793d112ed0be6138834505f250da5d9c4f106c216e40538271274a35525cdc15f131d2dfe2788a6c96f356ac5c24ad1ab562822566c391220d22c6295882b230e20a41b388c5060622c44ef4aad9bda3ac2462c8c513212a1e2d084e495070cfc4bd4a818a5620bc3ab898b16f225da39dc5e90bda2a02181c4f11e150a6e1a3868d0fd64b244a382f3063e519205cc0db0e760c0c14d80b909e22a0c22c834702be09c4a798a87155a56ac5f04a8782be2a1cabb4a838e762a0c06d48338d0a008239dc29b017220cc22c89cf074228aa181c29b0606036c39d8a8381722a0c4ef815f0a5620a48c184f1132214241b095ab0b720544053810914121b1c17882e7155332946034a8382be13c4acb88c494db56ac4e5473b89e229b42838527105221f406d815f0e7529b605c829b1066116422e8c2890670a6c1cac5231f110a6e06d84f101720e5441985070a4e20a4a0b829b2aed2496a0b882891af057c462c4f1126a25e2419c34709e2277c4c883cf06c238e4a1880a710ad1ceeabb93f705370d8c4bc40b989e2036c29188a5264202e425e862b02be457c22c845d17ba56ac55440b981b6022e43f8281112602e405f80dd114a4c841b6873b011621fc26b83470746036406a82f90e2a40e446b88c50536558239dc26b286a0be41d1453781b621fc99083cf07be0a048a4853701ba036406a90ab21be3b346378f2e8c47303c72495ac872b057c06dc0db1c12188c1ca8a3727aa28e21cac62b1e760e5406d8e090c46030c6358a83106629dc39d483394da0f3c94e8a9517650a1e0048286802f15f400b40db884a036a155d2a510650a76155829c91870bcc46145658a3a24920d2c565034912061b38480952b12c46bb418b8386062a545c3371d251f461fe87d085071aec1414a8984be365a413c5d9104d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x285c50788d98cee40da46bc15f14210c0e27888d70c462f64181462392fe2d1c4e643038606188c22e862b1315188e4c6826b12f2188c4c58975049a437a311c34509e21414293882d0eaa23644c78cb70c1233440998f3d0cbe188a46cc30f08562a5a181c4f1185213c42828527105a2d1c3aa882b230e0dcc5cc830291af2a0c46c85090c56235c55f4bd9868a09aca794a83905620b48c3875514220d1413594f306e6292c5418b998a3a0cbc39f85450a82188e34f8622950729342788c8e863b20bc3ab8192829f022c0a78a8309e20c7452785050a4e20d43ee89c71a4226b218ec4f1063a293c2828527105220d48c187c10fba560c5cc899113be28240ed8375018209841a98119048238340ca93e4973314145cc431d89e22f6413d8a4f0a0a149c41491832b062e6418e871513222c244ef431d89e2141429388292306560c5cc882b230e09ec4c889df14c60984584833b0e4a178418e488f8692076c4478b0897332e6429346c984f60dc40a2891903ba0d2483d86c897b3293c5ec84f10a0a149c4ef88350fba26b44ac862f14b92f662788355149e141429388350fba567c4fa427984f2207a5d9cbef2b562afa0d7cd5f035d2b464078cae9507053c278905e926b0cdc1288179296e0c4414842b38d1a0aca433c4311ca9149635a93be84a71fac346946483ef094c0fb414f976614940a78a1a8d930bbc346905d296215243519078829f13c4045815f2b0e293c2938829105e460c3ab8a5d1322117467e8b47029e2b4417f89df014e17e41328a632a3a003c53089c70bda1b22412c69f233e2912292cbb309e2022c29185070a4a05945088527105221f466489f709e2285422e8935139a030441289b50bda285443388be92c726d419e899b10ce2fa2328c6511335209622e84f1126a2734283800f1432258c17f85f88a4b141c278815f17b2149c414887d18ee13c428385271056461c637898b08ba24d44bc8265018a2a0c4bb8825131e1494a8e898c95072b340078a83131d2f660af85071492261c4928cdc826352040984a83950635222dfc4f113fe044c2df845d14912ece31784f101162ecc5ec815f14362fec4e64bd989e2561c63a8c2117b22fac293882910fa317c63bcc6f199225f263aca1b142231bc4bf4bd9ab0e13c46108527105220ac43e918717b213c46648c6f131e25f49e8826d12ed31be1b28cfc984313c45278bfb13a92fae138951c85c71c2417282e30b7a13925d9c4f1011630845f5815f14362ecc5084beb98422facac38527105221f4637945526d625e2637d5870a4e20a443e93f7130d30866108c2898bf2b444c84c2993b6292c5a3898c97672ecc4e64c2182be285a5f5ca4f17b3277c5a3899097671a9ca7e4b4786c233f2554c45f0a550e1e27993ae82b70d5c6c4408b870e056c5f5808b19ea28e2045c15b01162aa45f580c118d62f641ba9451024a2ecc61a8b470fb6203c2838c2097b3056c6148a0c870f022c0ad8c2917d60e1c31e8bd8986b0ce44dc4b479c1a2b9c5a34bd982b628e21c3c0c118d62f641c34ae787022b9c1c24387941a28d44fd89b906724df41c394f09853057c5f54c21961e28b25f5cbeb02b6022c31e8a3898331c348db821e97d7056c4c1815b145a13bc3c740db81b628b25f4c17903e92f9e1a08c34893f127c24c8702975f17b460c4ae784aa2b9a0adc15b0c7a022a487c33d04ee03fca6f4555921e26620adc15b011603046358aa90aaa2f645d7845d14ba13c44e083392402280a5d7c08b02b615545ec80c118d641045d74287a8a2047c092817118d6051414345559552056c0af903f02b6057c50d808b02b6057c0608c6b09e215544fb4bd986ea03046359451024a2ece0ed826128f90a1e48c82871c0d2ebe4e3833914120d4cad24acb86b2228253fca7f0be22b2a5c3c3592b512e0e1b7924e96ff1a24327415b82b63cea5bcc33b131d235e22e852a90cf26d44cd8253142918e62848ce882b718e4452815b01160994433899104ca219c1b48507128e04144c288d912ea25ec07f882d1f921de42588cc51301219e45284f111ae219a48dc0ff02f23e12433ca632a3a2b42294c347297a09941b481db19a2182429494b88c73056c0458aa90c72262c4c6898f0a4a18f44c8452588ba13c4283890f0a4a25f44178757018a003c4bb85ed0ca225d231ccaa902b613c428488d70c72219c48d95ab0a4e26cc501882f0bda11743ab86511331219e2849321138e297453085ed08ba337441787570d9326b4328c2530ca118e628484f101161b245b4891b15a2149c4338638923713c452c8a0508ba246a5b4d5ab140d1b2659e863d14c5013e06594450bc2183c0278d711b3a05c405e87988c730da428c873f0c721a7c3648622967b031400748d989e2149a294c6092889056e5548529011622940ad89911316141c22e85f92b962a0c46c897682b722942848b3d16d2505c52e815b138d2da6414886f19ba4f444e04b3d8a12229446c88d714ba33bc4fa4b3989462612294c08b0c7a2aa4045826509e22da429488291056461c59c93d1167a25da59cd18728062ce44c8897b283622644be452989e2149c29585070a512da62788a6114b2263422e9596967b1c34414882b230e4f44a0b89c69673505c56889f5159b0bb45444aa98c5e022a548d4172985) (ReplayFast.packedGroup 6 0x14924b8c7dd29f525aeaa2896b019a022c4b88a2f147256741ac8bdb106a1a9c35a87dd146a27ecacf89e7259211724b8d053145e28e42828aca92d7033446f815f1419259651b830f13cd237e46b80cd2a8a237a4b1c8d7019a29dc46fd59d1052460c4c188ef1471235e04580cd145d234608c919e917f2c54543896a8f8709944a346c186da09ac4a34667924e09bc3048cd1176e197c3e18698863b1884316892706f2051438b865f0cce334419981e51ad60c72171c119022a2a6a00fc27b06e61b0400f82ef0c5a12d417145bf84e2188465b860919a204cc3e1855689e3046435a919e88bb0d2c34687eb05de09eca32429b84e20a6a14ec271113106be33e9036829f0d240a2837105de09ec9dc94b1056241ec82e829d0a9206ba066c5bf019a053c278808b117e23442828527106a1f746b9862b0c7a276422e904691a318ac524845d208922fe27889bd2b3a20d43ee862b138225644c9482f849e27022fcc50920b116fe066814f011616fc278882f0a0a149c41a87dd0bf211744ac863d1af226522fcc82f09e20dec2fc863d13b214148218526905f18f441789d508ba35e2417c37b0bf2292221fc379028a1c5c0ed80cb04c2030411e843f11be09022fcc5230c4233442fc93f10d0a1f3631380208bf333443048621069a05941378bb7124e3cf432f87c3004116fe066814f011618ac2df8a4d0bf2194631e89dc8bf313c42828527106a1f744688a5a8b7f053c066862b09e219442828527106a1f7419d863d0b7e17e2328c08b029e0334315863d13aa13c42df87d5230e358452445bf86aa25922dcc1451aca0bbc5f48dea884f0d246a7431d8e7210fa11cc4270f990336066814f011608e418e8a1109e21414293882f0eae20a440989b50c56285422e85b913ee04644938971141d16e62f6932d0ca2285a18ecf3b0473057c0a7831d019a022c11c85bf06da148c46b85b9131611748af84b7128e1fac12185e1117d16e629184f10a0a149c08a8b4706da245c80f84b7178a251c13285b8922f0d0c0978d6d04f60bb4a5a48d7911612dc1388743025e407c3c4c119022a25f22dfc14f14da13c428285271056461c5ee863d173108e618e80cd029e08e4278808b0c5616fc5e282f31766117488345bf829e08e41a1836d0116148c25b8e290a3a163439f872d0c6e18c436b8619064e36642be82ed056108e60a7808b0c5608e2280c3c309110c76066814f09e2022c18e815f14221414293862b0c7a20ac4da8a150bda278c3d389cd03a2258a18ec52302ca03340a784f101160db431585bf0a0a149c280851d0c7a1cfc18e823b0f122d1c4c5845d15010c76082869f029e022c2df84f10a0a149c416875518520c7429184b7068e4dd429c907d221e1bb41c881c12a7d1e262dc89788e9b06fc83e450189e2022c0a7862b0b7e14142808cfd168e0bfc31e85f88b7f14740828303063a4f7c2df431d8a462afa181c9eb01fe28ea11cc9871492142466e882b230e2d9c526413186b637fa066c3030472235c1a4814f09e2022c79d831d14221414293882d0ef227dc08c874d026209845f9899b027a04ec03d80f90f12033448b8a8383fe361a48bc379028a36742d2478986f2051447a89272b5e23a2098c379028a1c5c3c481db018204c23c4cbf309e228442828527105a1de43c4899b027a01ec48b8fef1a2243040dc9094922f01ec49386f91d690c76536814f1e760d24278808b0a462a5c1308bf305f60c742828527105220b448b87c10ef21d5408c8b7d19b22a0c5708b0306b61ba4579813a950704f409d807b01f2038c5c68a83259d2e360c2820b096e0f0469b4b7d81ba10fa57ec379028a0d24493949b1b32167401086d70cbe07fc6f5431d971a302c6068afd08ba0c742954a97829e3cec1bc81450e2e022c54b81db018204c421f4a97811629b40a78f3b06922fcc50884f10a0a149c41687550ef220a43e082fb122e046454b8ae116060d6c6fd86e915e74e0407c866d1a7d2a5e09e813b00f603e454b491797aa2df45eb891715e52ede6688621124e16740b94a979fde2a0e2ca8fe891af057c0a7863d011604bc27888d70a0a149c416877904d62fbc4be81191fea04f49d2897503723faa536c62b029d235e0af814f011618ac2dfc5bf130d188e66886210c4e05ca11cc303029e022c46b84f11422188c28281db06ee0984293882b230e27dcad5897f028a0304316843f04822a5c03982391231188e2788a110a0a188c29388290f82204c4fb8119124e1a7c8cf8bb723220d6c4e648d791ae0c0c278808b029e2a0c315815f025e29b44c5845d12fa046480c450189e21414293882b230e14025f7c4f114db2d1c5364a838c5616fc215c15f130d0c0e0a787170a460c0c13d842b159a2c240b2442b95060c0c0458a1109e21414293814f0c5610ac5e289cd142a285c4cd891788ba0c72215c62b09e21414293882b230e09ec1a48bef17d2285422e8a19141e17a4215871f142e19b448b4bef89e2188a5f4c7170692353c0ee837304f6051483d81850306155c3518bbd087d2e66278850519fa2d1c17f85f993ba17e44ec4a838606053c135874286070c0c46bc63d029d0c0e0a7808b06062a0c46b4abf896e3f22541c3030a424f7c5414a9793c62854a7b8a1895070c0c0af89e309e21414293882b1016)) (q (ReplayFast.packedGroup 6 0x51420d80c31e8e13ac07a929c872b389c28b869705560f641ca46f38a3213fc38a841b0bf6389c05f87e319021ca2326c0a70bf7146427f871508361a5c713863107b21f8c64085a5106211bc64a877e8aaf3e3c0728e5e884717ec3068556872b1f8c98e432f8e5e46f42bc832e84eb183472541f794a226fc1ca83390bda095413a81f729d61bcc52b8a010186147c1bf88cb0fa61f6452387570ab2275c1ba864d079e206c22b84230f9d1936511845b0c99206e25883cf01062444ad784128de70ce452b8989294a280221ac45b086913263e984c91e1d07de0fb82750de60304635833914ae291c28594968de70ce4362c9d714ae0ae42858bc483ef09d41ca829303ee09ec1778a57131220ccad4836f295107de14982550bda0ce44c495a9118e295c4f687d50a1e206c3d387b7195a532c08589a5126a07dc07e8006858b12c47594275872a08ec6808cf506f2249c34f825506721c5436287eb06961a342ec8ca30afa1a7c5238a0102320d4c1be87d30fae1f043bc82c5027609d407c86f28d8b09544f68a471b5e2802188c35713da0c44523439594a226fc5db833904aa0e5452994eb06fe1f4c43e8a01257e295a1caca5312262edc4c482550bda0ce45738a010fa61f543ec83530f821edc3ab86e7144628041bc81450e2a030c7a3863117aa27b41a586c50c7a0e52362c0c30c620de47a38521079e0a0422b86370e521b1421185710af60e240418410872b28045238739072a4e025eac90f14792ede4df8a5114a609545db891314ae26246638bc591c6291a5dbca51137e244c12a85ed06720dcc38a83850faa1f5c3d38779176e0d2c13d898901863d1c6a78109039e07d40bb858d267e04ea5dbc9ed06e62eda5e0c8e313112ede12a83850fae1de44c486ef81863d1c368c109061604ea1d4c2fb221d0c466f08ad880a70d5c19b83810faa1edc33b8dd901fe014c2b7829680a70d5c19b83810fae1d543bc87d5101619dc6ec80ff17fe4e5c18883a9027e04ec3778589049e092c029884886230d5ca8b87d70ef21f543db87d30f5603fc5a4813b062209d408486d09767143ca4b4799864e09fc3cc4963931228045298a3d11ee291a365c62720a904ce31089630d9604ca5ccc0bf00392e4e27c85e904ae3562465c3592a6120ce4eb8a5110374b2c15c850f131118ce1b991e1150e41e230ac3770c2a133c39f86331a511ca6318858d0b4a20c440d45e584ae093c57245d783ba4f222b2d3f1069a18dc2b288cb063e175c31888330e59175e26885fd181e1ca4694866a83b310642f281d90bad2e36286811b0d5635bc1808cac8473050c286846d04712d9e1e1907e8fdb0d2c3f642c3910a1ebc44187c5058518162e186050cb52c561aa824b06fd2bce2ab8cb895c31a241084acda89247bc32d4acb84c246aa55fc27b056d2abe25692189537213c10e4a97853e52e2540d0cd1e2210bc86f4a6da17642fc2178f0891af43ec78d842f220d23462bb82b68f8f3b7c1938f708dbb12bc35f8d5c8c7321ec3ee88ba89cb170c010431d924e0c7436e443f8e7a1f1c462422984e2189c3168ce509ca1f9a066c8d101b6279c11482b3019a235c282843f2652249c276869f2b3a20a44098638887f29b446b850511a229dc4f380db056603340458a35141a0d4c540843f137230d412a8247114228cc3168b92887f2edc21f8a33049e2742540c6ab023214148bd956f0fa613048c94a7782be2346aa288d093cf235c53b89e7019a29b451b959d106a1f740668c69141929b6066822913f5279e0af8a8091a303341148a6c8c7327ec4688a2c81b708a415980cd0116036c0af89270d3e28bc4f389fb141a046468e9427234d036e114808b019a18e428280db130518e65f18aaf178218e46174a818452033453b8a6d930656ac4fd49638c42189c81646d186e651d4175422985660334045822912c629b43688a97146628bc506850515012a5e31089270d97189c3658557042240e2368c7170696353c17689270bbe1b442ab8173207215f46f54a6d8566258c9968a6c95032a04aa2956e9503095c4cf4a6d819a022c29184b7020a3f244b2c9e701fe28b24b1c2290a46258c0b282b3178a022c29182ed1be1258e11482b3019a022c517898313ce3194506896309da13324b1cb470c7a2742350c62b056508a61598717019a022c53b8963145e5674414882b106a460c8c387dd146e2834ac18983028a08a43508a33043e178c4dc823d13a11a8606682b30116258c5178a0d146e141482683550c5a2742114ca3713ce08a451645b985de09ec0a285b91aca077c82e86870d41258e0af8a7701160334517959d1056461c4b182ed12ca28dc4c1821f168e26e456689d092cb0d0c53b8a33130652f45a389d092c729dc04580cd056628bcace882b230e260c5a389d112c6033451b8965043e28d45ec89b892c718b451942b38566033451c42b3856603340458a2f019a27ec292c50706be1ad429284c11271237e34f919e8567235c53688df12c60334159837115020d2c13d82ef141a551464d8cbb17b52a0606695452b3a20d43ee8a0d29f6279a159c50715020acc07c8983022a0d946914a819306283463289e694db237c06695452b3a20a443e8a35183e283246fc15f11bd258e53b80cd12c6417c506496382be258a292ccc90232) (q (ReplayFast.packedGroup 6 0x16fc005400f80a602b45dc80b904c2076c0078bd30c7a30540b2925f01820dd46048287048102b64f680b900a6003c500826103b60594060837504820654a1f892e801f02e469a800e8123512454d4053942627b405c834d0622014c304826f0e5a481c082830b11460b0a029c31100a6024405c856514ae1c4437183371b4629444eb959f0572093c3e987d50fae132c43e87ab0f6e05ac3bc8737140228c44a286af0d6607640eb830b04ee0cdc38e891f052215b429f881f0ee6216433f8c55022e0afc056822e8623014c17b810506163e9a161ca31147a288c1d38fad0dfe3e62029c053012202e4304834d13120dc413780c30f5a048c08e81710432086c073803d0b2d014e509809100a629444eb8735049e0e143e9887d262a0b0c54c88e317910b0e19b86c51311014e029823b14ad014e5098053178227b425b810506160bf47cf405394a60b0c5188a3d14ae275c4f686d300a50b0e188829d8bca294214dd443049a0b0a108c6a727124e620fbc0c301cd02e64df80b903ee0a7414d8210858f142c2784211853a0c74509833903ee0a7405c8a3d058e0d7c99484cf09a21fac30085f50d1a1174523942f104608442de870309622694511825100fa0df43eb8779027a0424a6b445d8a161ad408c919f102e220c664431d8172117450042c783ee0a7405c888b14ad0a7652980b903ee0c740af847f13120a7450086a9022618bca5787830f8a3d5c163447f817207dc23f81f701720c7414e815f12c50c763948a12826704cc18e472994a61ca43bd835906720e0450087d30d5221f439b47298ef6059452987350e561ca463580c113ad1dee05c816503ee1dec52b831d86961b2c313831c8ef702e40fb813314ad1cae1ac833907021f4c43e9399148d13661b286a719b511fe3658a5688f3181c27f872b0d0a538c2d942cb89fe181c395868529c618843e641fb8a2e07ce71387e282ab420422281550e7d02e64df89ed03ee07cc23c827102be11fc0fd84d9020a295c1af8711061609dca9983471312044ca57878126ea269416580b889b3041431688a5274a2af409789ed06163d5c7b741fb88fe07dc23c81f302be13640fd89ed0d9f54344c441fb83f62f3a26cc15f0d9e258a23fc1f3140111e64df89ed142607dc0f98a0104ee0bd4082830b08f2275c1348f8f04a2269223cc33d1ae61f543db829102f22692165c33d0f6e4fac3a441fb989a2b1c62d8bf501fe044c487877b027507ce0fb81f3068e4dd423f89bf13da26940bc94e70c5a09c41a383670726568c0af8beb0e2a0c2c19e8a57131228f45188a530cee0a5c3da87bb0f7a460c3d487fd198611e483980a7085a10bc16581cf03f511fe0fb81f3068e4dd44df89ed04e2269408280b9048a275a05cc30b017107ce0fb862f142626fc3c287af03ee13644f6847f10a207cc418485189fe181c395865b020a0c2c37e8f8e88ff1ebc0fb84d908fe20c6a8b8d73122511fe96581f70faa1edc40581f309fe181c395830b0cda0a5cad88179074a11fc58e41f38f5e26940bc87d50f6e1e9c96581050616275c518893503a207cc2188433176a3eaa3d7c251048e2b923c2c78503ee18ac52b47ad81863d1a3c2ca5306b24b2c0b283810fa621f49cc878511c62d923c2c16513ae1cd4394c24711c62b9a0fbc1f714a11bbe20d95228dcf145c5e2425389fe2eaa0fbc25302be07da368c3750182051428f8cb5083620c407a443fa1864da481e4253937e26240b286d104a609941b489470dcd094e21f825314ae280497287850f5e275c49989a48dcf094c3778a5316b62802129c1650da2094c1cac2651131094e0b286d1087e1bbc373827b05da094c39487ad07291ca6477945523021ca21cac4ff0e2a143c4eb8a470836074428b83952311206e0848885184e1ebca3a46e782ca1b44377827b05da094c3738a5284a70d1c12946e785da09ec1b39455236221444eb82490a1e275c5188a4703a217b437391c5231240ac51146ef887e295a368c00b02c9156608a91c4872b029c1ca443f937e26240fb86d10ab20db428c873f0d3e18f450089d7134a044c21f455983ee1f2c0fb86d10ab20db41a587150b1a18f437786310e5a0bcc651894725e603949d2857d259e2692377c36d069614742c6873f0c621cb46cc86188da315641a5827b03ee0bb499083a3122e0994a7488f103c60054004946a83ef07dc509455983ee002c50941f794a226fc0fb87151a0205143778559174e28c427f86d1237e183440d851b178b106c275846f0c9d1b46a7583750182295c50089ed24be56a452387d728a21de436845598dde4b2c5d38558975746fc3bfc0c30a3e2eaa2acc77f0ab21f4a5d5c2ab0d2d156612a8a5713ae15645004ba7974e13fc3778d010e2a2eac5dbc0c30bf52eae1bc80f4974f07dc51846ef9a0207dc51884ff0dde03260608c6b0a3e32d4091811d0d2e1f8c99980c9239a0ed441e4ae794ae291c6638a528ddf34040fb8a3109fe1bbc1b880c30a3e3d1c091811d0d2e1f8c155931c8ddf340429081f7146205141bd86ef0696240c044c71509fe05146da84eb0186238c94e8089239a1f4413980e68ddf275c4f68d730fae1de41b886ee92270d645d5483388360e52418c4eb093a1a5a40dc37509fe1c5407ac51f01e91dfea7595a88e53316c98a8ba681eb) (ReplayFast.packedGroup 6 0xd541c187d310fa0a6c34a89c6829f1b8c0a7896b04de028430584450cb6165495e81f6829f053c4b54181844e42ba0a7c14f048e271c9ea89c4829f4ecc0a7835507061f4c3ed887d101e1a545318a4f09e656720a7c6e306f6148c06188e31b2612f41d440a3829e028c1a5838f019904ce44581328147279c0c083490c560de438b835506f6051429180a3124e167452f82a70dae0c9c06187ad036212dc7b390af044e0ec4a9f866d1b824b8415842a786f60a745f982fb140a4e0c4d440a3854e0b1427985b906aa028c501813b14910b1627985b906f20d5417284f3140634ac16284408147093c1d88d590cda1784050852106f21c5c06187ad0bae03d431886971ea2028c2688dad26660ecc47285a509d219aa172c24f07623564162c66d0bc20afe05080c30146381a153c5b906f21c5c52d8a07049e45ec3ed880f054e2934ace84ed01e90a9e29580c30589060631589e7054e0d5417082bf09e6060428289bd275e292215fca4d0a0a0602153c355054e0afa170c247105d0afe1aa82bf138a296cad487d30fb61eac40792770a56029c162c45f0587364c51442bf848e093c5ba42a786f2030c3d68d93023e04943f1837b04e6039c042803f094e111214ec37918d61b4c0938bbc829f0a740a7429f89fe184c8df429d853a094c066429d86960334112c4ff28b6051428f85f683bb13fc2fb945a829f08941aa829d019a298c53084f303ba293cace813b1056053c50441dd94c613cc0508d9b141234ac22085e10cda077406182c5088a028c93683be83bb50bc050834904de343c5f081df03ba208c010859f0a360d2410d811706421f3c1c487f509550a7614e84f306aa55da14ec3550a0e1a54443892114850a6e1aa8d730fa621f434a8a63070e2972112c355044a27144e3828789e655da112c3551ae61f4c3ed887d0f56203c34a8a6314c213ccace8a4f1b36282446289ac841f13bc5d0420593ba4f544ef41e589e627ca0ebc6a7127106a62778a40833313bcab741938496232a0c0d3b3292a480a0a7c95b029d05765878ba0829b13fc994413b8a0a0d4c82641038286044c5ef814d044e08949ee40ef8142182c6468844817710fc81e85a910d64d9c7f740ad815a02ec50940c784ee065c6a6811b292102ee4f6800f14aa090c1c287d5230e33dc51e40b9833208b205ac1e5069e0cca056c271001501e6ac68ec680a704dc7de404f8106020400e400f81721b7c007401981de4932007c0b9069a1c54007804f028a00640ed826101820dd44958d9d1a5a0904065809d02e216840398c0f018e2a5c26795788033013c0af80bb0172013c007801925921b2450080ad13ae26940cb8053263642449f1940680a74ca426787eb0d1a1b24144834d041601e415b80b5063e014a05dc0b9001e013c00c86c9255606a49648a010fd602b4346828913ae26940cb909b212202d6105820f0dc6079c38e90b71e0e40ec2b6802f03021e4442c86810cba42e437c90ae80f3426caba8053835201cc0f140198172013c007834d0e2a50d400c860904de199c6688ccd053e1344267811701760bec9d280530276040c190821b01320e2407b8171016a037c32d80790b2a1742081c1451232040c0ee838882771b6c25b813b17da443492e8bf0820703dc05a815c80a74c04906821704320c8402940bb822e353c0ee81030175045e04e8d66817707741b884cf09a21a8c79680bb02b9040e1b893010432027435181028033013c056801905f6045c50081d70276426c28d91c7280a06a46ba80730956002475894611bd9045e00780b9286a013c7458afd096e430200cc0ad001e02e4a1a804f028a0d3438a827b06e241ec3a081930d12045c00c8c6b024e037406c82e5055250220f1c0dd02b9064e02780b9001e50d413d834d06e21c546a781dd015a1cb41008205218e0adc4d2819305ae1eb20c9c3711e0a4fb48da803b032504ee36d8c51096e4432081c27b0552040c83c813b05c1075e7ab8a0083271a8c707405381aa0572027c00f01720d3438a816504d6014c0ed8a8906d2013a029c0b902ca09ac0eb800f00a64b243f588c307420bcc4278213025e2a847fb8eeb1fda32740c94053801e075c0b28053017250d40f188d519a1014e05c943504d60d341d1836d0a6e188c02993a5244a0a9c25b8287120e29bc5968b1d11ee2c8a143c4b7120e2be20f1ca0103c62a3c5638ac514de0a6c56141e394a62d6c52b41d98b3a00820ebc0b9001e05941358898832730e45ca824d162504ee00a81e2815b0a745c78c11049a2bfa029c4d709be2242007c0b9001e014c294800a80a702e4007805327e238d40054053801e014c05689ed01720be40af8a570d9e2802056c00b001d014e0078053015a064c4f680b919a21824135834d1e7a52e4193813b03ae294a09dc0b9061609ac1b3834d072632dc26b84d119a2057c30481d9021204ec4c494170ee90766151865b05d615cc16741d78616041425b92f51f8e1a9c523419380a6295a056c00f02be02b208bca5314a2275c52b89a5270e291a056c053015a2f0c5bd8bcb179a2f3c54c9455179247149fb8109110a221c3ab87871986029c1cb8bbf08b6064c57640ad80a6294c51889d71312295ca2a850f148e347c8e28881110e042440587871986029c1cb8a2317fe28f2029c0b9001e)))) (q (q (ReplayFast.packedGroup 6 0x56403a835b01624ccc268876d25fe0f7c8dd87ff08ca115c8b784450c860fec8b644579c5a10ec42a9137039245b20c6c18d196911060608375028a09840ed834901423674696443f871e022c61144238bb252621d0cb271652095457b408b8512028c0608375011651446358125023e1f8c1a787cf07420ea21d8d28b03450e8614480a301161f8c1d1834f0a4612641d043a384c2076c1a48d8087431f8c25e83b5009e1114a448410872f0a2431e80a2871f033438a8289014613fc1adc0c90da10d3e0f092d084a715142a086e08147028c12980db011203341a7814d06220334129808901b6028c1a7814d06b618ac066834f029a0ac4ace882b230e1b0415f43898e2e1474982434f819a0d3c1b08ad9168e1e1c44384ef292a1f2c49e8a44869f03341a795a305625674414887d071226349b58990871318ac1a7c38905ca0d3a1c4c38909e656744168755131626144c6867327ea25d218ec21f06820c721c4c0cd0f96263a188d495168d0b163e98958850f249438640a381b6094c0518287011205744c3862b058a116452742878112094c05182870622261c162826b2b5622644ff43118dbe0332143c08901b6094c0518987019a14241438a49137a293410f8ad110f10a1e1b0814d09fe292c52489bd03a209242668a4f16b624f44ff881b238908969d2909083fb26444bb898f131a26145f3897c8303170c301865a8147089412981fd04e2036c1b081810116568ca4a85092862149c05388291b26505c05183110a120a1a188c2f306210a1e5318a45092636cc4e341818116568c4528fd9107e180c2e283610a46525425e818083fb036c1c484f301160a1c28b836102a607f405381091b261a5c93683d705562fec31f85df09e6148cad5838f113a28221c7c069097a172c8b7915f1c5245b4240864317f10e26143808b02a6029c14e949517f6298a0a9c3610a12054ca18878709de221c9fb8a44850f0d841c7808b0a2e2324a4a88a50a4650c40fe80a70212364c45384bd07121424ad589b314060a1c4fc438f8116145c464949506c207f408488a7070d0e2613580a1297e393a1c3d49516d10c46a1785170d2e0c442d9418182660604a1842bf857e262a1adc2b1069f2fec4c8422584a6036c044808b044a18ac4c895a305622fea117c977068224044c24225869e089404582b112ee09ac0508bfb1322393c2a28892844b0d3c4c5822f131e26441a08224845f09240f3808b057e21bc43c87ab101e14ac22f89811b26029c93b822f06b606544af897c869f0d3c04584ff0e2a145c20d829d1c4e02fc3f1931d0c2625da1a7c08b09fe21fc4c581d10116092414e80a71322141c8c44335806a31ea18ecac912022ae2188c5c31b7e125c74142ffa85e1afc31386211fe600842e1870285f30d2c8fa42e589de2612162c4f314990afe4bb821f131d0ac627984ef15750a9e0508218853f13bc51f429d8a2e1c5427f85fb10650a6e28b93fe850f13cc10f845f2391083e27789d282bb568c35040db9392022406d825314ee0534143897905e6057427985090a4e083c41482f306ce22c20aec509176205748c188fd170a0d9c655428794ee053445f820e84f3013c073401fa642007a107c97913ba25444e540db8112094c4ed897901b6083c1b3827b05da14244e989df1bea2c3a107c9cb16b6277a06dca7712f2148c13c8509041e56ac4ee89cb01b60bfc67e81fd1fa2275213cc34309fe1b7c43f91fb122e12dc80f811502262e0421188f082bb20a40ae420f89e6083a129c0891e7508164d7825513b1036e10289da8113057c06d80891399036e0af80db0112278a112c5eb09a903d689b916d20fa34948a740db81b6022407a414f8d1e169207ac15f0a420de429180cd01861eb420d8457029e4a6c07a8df8829f033429080c30c6e0de43d6841b08ae18c4112814f115655fa0a7d42f1fe6053a112c0cd00be18ac0af8cf5142a28644da8a0f1422087c8db8d6883bb0464355848a82ab367430841338a4612f487240db8112057c15980db143213cc5fd8a1a81b713fc1a581450a3e07745d540898112272404480db0266055404481b113de27ac1278505033306644f4413382aa0224159835502661b7c4fa89ef1362141c40e41558c5602241598355028a04cc4fa85070a3e077419a949681db03b413c413b924e167427f83790596188443b860702aa197c07186991a16196a099c9f3050e27d2051c0a10c165554422408981460224066813b044a04cc4ec89d309de1bcc4ea85051e1a55ba112c13b13be274c2778c1d06720a7c4d7413b93ba0cec09d89d50a0a081648089d2827708144ee829d13962c144e94089819a028c1bd89db044a275428282530c56276404489dd02761b644e5882b0b72461c10f89ae84a708944ea850513be0d640a6904d13b9089667a8d9b13960d4c4ef959313a5053e28d80c30d2e0f5c30882be8147028c0a780cc83ef093c12589a6829f053c0fb837b0a461b8c49383790f5a12dc07ad2e1221d022627f834b0a420de438b814501ea163448191a9011107de0a781b1924e14841bc80c30d2e1eb46c99306829f0acc0a7825312d6053c1a58224829f0acc0a781b106aa028437185230186147c3bf8697263a3d4493684ed09524b3494d89412aee3b548b690af037a26b20d8d3b305c2) (ReplayFast.packedGroup 6 0x35a20c7d161224e10cc79541898312036a0c6c2ab253906264ea8c7d13b505663178088829b0d541ac89de8267091c1258992823f0b8410240f38a9614ea065c0c50dce0a6c196947c817b2ddc5b040b39d22283a046ceb12982415a02ac71706ee032c1a4826101420154acd892880ab0d240ed8261014202341d1821b1d4602f400e402f819a148c14480a3005e01540b2834903b60da4544825f0142566c74a4055819a02cc08f80f300aa0a24051850909e6149c41591871052099c2f981330e86505c53089c728c62912099d5a30a1213cc293882b230e56ac4fe81590ce6281208fc0f300aa568c02a82890146099c2f9802f023e1d0c4c6802f1322141c117411f80aa0a2405185f3005e18ac0fe40f381e60154ad182890146099c08f8743070d047e07980552b461424a4a85271052505c53140f380aa568c017898e816f10747024055805e148c0b28289014601541b487c2816700bc79d409ba30a16d202ac0cd0512028c017852300aa0e540b240558a4600bc0b28289014618f404d86db066a148c25b802f025e407c14480a304ca54fc1a180b7018a18ec059811f22da489442a80550aea111406f80f48167561ca4a85271056461c4868115016502de14480a309fe1cbc0798b7e81370a24051863d0512028c1328523013612f403481330ba645b405b854101e652540a6811f8376071485793491da902de05b9495023e05360c686490299047e0e081c520fa4d8476a40b79c520a2405184ff0dcd026e144811f014502360f080b7083e026c04640bd817a1e620acd495070e56acac489b2829b2ccc57d8b30824b1f8c002411f818a364a079c5410a8609d2059ca73063a2992017c0cd0512028c317802e81630fa48a5405b89e61d4c90f402f8512028c31e82890146016c01782ef1b3609ec21283750296088406080b301c603941a78cb50a3e18d434b8235107a4fe426e8023076a0f7c35d85491c0a15740c48ef5016205fc079907281631e2c3c992ff23aa02c41d68f6081e73d648418e850b024192059c28901460dd402d802f018209ec17792711b3632d428f8697023a4fe43f1834f04f101566d3936301cd00ce37d82b4805f016c0ac814d02960a24051822101820ea4019870100aa038c07280b322e23d9c83e8f351daa15b4017808700a202ac3b682350f2a36e40bf405582b2016c01983a90512028c22080c1029a0dd408f8055196a52140798cd9241a3fc207ac23d21c901561ba814505320a845ab85771b4e4aec0c7403387520a24051805b02b203040a6814b0442015407180e5024a02cc07a803322da3d9c83e8f351daa457c017819e80671b8c37c8523096a0f7c060814b044232d4045807528d246e48ed83f9050a193c2ae824101621dc43b78761108e094c028930b00fe3b940198f0284a73b642db8e9684833d847ac8f6b1eda0a3c79f419f86621dac05840b388822d5c0598e192b61049602d8289014603041ba851b28a2127c34b40f5846a23a2059c44106ea051414c82a116ae062495d86172b6101561d482890146016c22080550e0602cc12992a7196a521413f8319071d02ce38180c10dc60dd4144942f28a20e5c24f86c32906474419383190166108c0c483b7074203d202ac3a90512028c291805b02b2030437c8125096a0154977808a831f185c222409f813e3a84a16409fa1d223e4752408b8a3e1a5a02ac3df088203041ba8241064e0c6402a80df185a020c045405581820dd41208319064e110421280e7013e0154045d347056d01561d082a516ae4fbc0c7855d087e067c02a8ed91dba1624045405588ae44ec02a90b288af19244d3419f833e3d9221fd0e91eba3a9486f85812199049614480a3023f03041ba9451024a047c1cb94830fc60c9c18c80e7084700f453443a1a8563e0ca9590e8872f03041ba9451024a047c3e787e3069d056614480a30882016c14480a3075232d41cb815919b248341d0415982b2030434b84991a710e5e38587050936094c66c839687530a24051805b0d1e1a1c32743a19dfe0ad21cbd20d193d0e3e66c920d031e0ada19ac523096e45ca11ec74d1da9034601e934480b7016c144862f0145016e14480a301a2016c066408b9db239b476d8ebd1d9a190c19a405b8512028c65a805b0116120c0a581450512028c1108523096e38b47b38159071e048c11e80e301ca0d3c79a915f1daa1a8c043805101561db48dd835b0d2e134427f933308ae0ed4ad8438f8116120c29184b702be0ea20cfd169225e459c8558563033d016e14480a301820a240518cb5019a016c14480a306ea11041c78319048201cc2d0947d23d204743f1834f01ce1a8ca558c2d0076108c15a438f80b6057c04584830512028c2208375028a148c25b838f1c5a09ec091811d17061f8c0f080e70d4652ac616803b08460ada02dc15f0116120c14480a306ea052c11085230e2a0d2c25b8f67196a02c43b8879d00b603cc584838e80b732d47b3834b0e2a0dd40a28221057609ec0918b83023a18ec95d81e1003a247497082d722e642bc02d8c6c871f0bec66c94b501e70c9c079408b82be022a0c6d495135a15544d4408b8512028c31780cd071e0e5c04582890146110421f8523031a038c04f809b107a1b6ca9f83a122e5063621280c1029605141108f671e6a38b48af818d196a)) (q (ReplayFast.packedGroup 6 0x547452e8a610cee31fc4d6413b86b6264206dc05b027602240668189138e0cf427f85f90192264205ac05b148a128c53140a388364b52044c0a302be054c02d82b3016a06040518089029a141c4ea81fb01b5054e0ac80b58146057c0c0814d0a0e028c04480b50186054c06dca8b292e036a0a9c05b0566054c4ea40b58302083c02d82b30146022405a959d139a1c741194199906a1f74a7d81b08303028c0af814d06c6141c05180890d2a221c444880f0fba2c3c18e414d814602240a684a300b629120aec0ff14890536051815f029a016c15980a3149e298c061815383f60a720a6c05b0146053450d414589de3f5a051c0a312f2051405182e517f50516051805b1321028e0518145041e1e3a0a2c0a300b6277a051c0a3050e0512051c1450146016c4fa84a314890516051815d02a614240c08145148506061b080cd0c0e568c0ac81fb08f21bbc1818a3b13d6284452583a50731054e0ae83610ab206040a9949517f5054e066805b053a029c0a94181ab2628ea0aec05b14c6028c02d89f506c21424066813b168e50c47eb8a4f014e286c0ae829c828b2494587413b80b6075a06dc0db1722128c5c540b581b627740cf89d280b718ac31e80b5014602244bd805b014602d406d89ef0a1202d4127819880b702d402d80a313c502d6133862d0276033413382cb0512016c38b821f028a0de467a932d124e060431080ef0169099e31e821f04f2033409d80c300be525414a84a313a628fc1aa85e304ce121c3ed89bb0bc2203c050959d263a28ec1408aa9143d0a5606180cd0466296c0a68a4d15520b0a13cc0cd0276016c02f81b19432128c507413b827606c43158a58836304ec13c81b1052a033438e863d018605342fd8a4a852b04ec0d48279066e03340d886df1386095434e898c84f304ec02d8a168277087c0d8871d0e2e033427f86df052a09e415f80cd02760b745db8a4884f3033409d8295053213fc38e871704f20afe15f80cd018617ec51d42bf819a0d6c0a64279866e03fc33b8279098e314c408880b0eb221843248de885330cdcad2852b2ae20c2441587b7169226ec12a8a3e852b016c50780cd00b60b745db8a1084f313bc19b8b0f114220ac18487b70529079616e898483c30d5c0f041b1819a06c413c8299057e128c62484f302b256740f288350fba25644d442bf8946016c602429984f2128c02d88630d3e283c17083511bf109e652f80cd065a29340d8c1b1043f3cec02dc63d00b5079652d830f14b1016e02d87cb0199016e3158a770146087c04480db03ca27bc4bd89f30a122d1c1b089eb114a09e44f8810513d23064ad594310ce626c44f080a700b609ac05080990242039c2f082990039087e10f82bf02be22944c385090a3a08ecae48df713fd0afe0af82bf094629046428984857f087c0518a4d114a297c082861f148603fc33b8fce843f057c18884f32b3a18ac18884f3066a0c9c4159187043e0afc4bc89af2b562f644e542bf9056461c41487c10c562d1c15f8bd912ea25f408c8e00866b27645a3898a864f0c9c188c9dd02be0c444c7432d85ba290a193c4f3061e0d3a0fdc4ff0e2a536c20d827903f50be60ba82f8818f0d8406342f98cb61884272424181fe283a0c0c44b16fa06020a6c08902b21414066814d0a420de4119959d1ad2130406186971e8e274c1e1810906aa122440c959e84670cdc41588350f6e1f74acf838506120d54121811f13ba0284119414d81120cdc282814d114213bca4b8a448467184c10c8233235106260508613069a2b2a0acc62b03120564017897b13ea31bc114c4ef13d105660ac8189864e06242798289019a141418785271052460c196833504e218b41a7822901de0a2c17c9209048225da1a7c98d168e276a19acf3b065b057c0c4833f09e61414293882b230e1c8c33687250bc20c9c14480cd0906148c196844b265a170c14582f50b0a12d4385432d831213cc2828527106a1f741878327142e567c1aa862d13b50c9e0c4833f09e61414293882b230e1c942f0882d0ef220a48c1830f0a5e0c9c18c8271065a481c19a8991145626b408a9564866b31bc4c2432d931a23bc53043198632141429388350fba31bca7d897e864f057c0c484f30a0a149c41a87dd0a5e18bc18e8a1b029a567a18ed4fb141d0be64e589b3071a26620c4c62b019a062418e815d14c6057c4c78365292a33f20c4c1890a0a0cdc17c949714c50c761448a190dbe26d40828a0f0516246c4cd41898c5e062218cca1b18ca264216ec505161e13bc33b9311206d06260c4815d14be298ca2a8b9a831314140c48a1b066e053445081d789de29120c4c48303120d8c0eb81a909de31f450741d78a0a149c0eb883512e2285a0c4c189139902d639c82dd01690be623c80cc85c3567c8ca940285ab483c14242cf81322e6214dc4f5086902469a08090853300e4a55401f978e007a09dc2f902750a3e0088dc0851703bc5d141af89ee06ba13fc09d074509e605f829a81470a2405140998132175a13ac3271e91099e127828a84bf0b541674097899e384204ac4f71905000e04b80030129094e4669072848325ec4bc838d12e908f611e8c3303de3bf211ed0770f3e438a11cc70f0ce608e2117c5f1175d08161f881c3109107f619e817927b107861aa8a92837717ac622419f9632) (q (ReplayFast.packedGroup 6 0x4c844d9811309de1a7c27f81030d96126c4d8810505ee03fc7b944ff89fe18f408f44ff863213f41cf893109e319b467f89b089df4c844d9831906ae34bc4e284fd0a221cfc0ae8315237a1cbc2ec85790c56047c30c864d1af9138e18c8cdb11ee1a7c65c89b283f707ec081c9bb09c626d41ab831909de144408189c31a5e06a44e2410389de138c4da8357063224dc26884ed09fa27149d9870f09e2271c3168e4505fe26bc4d989b1022609dc08195cc89e30c64288850f0456337c0ad89b110de26cc17792d30d8e531a277c4e3136a0d5c18c89bd2b06336c3c087830d3e202c8c3881709de18ac4e382c7136613c49e689b109e703fc65f44f1938a4ecc27b81af0e4626c4336889689df138c4da89bd2b061e048c38319138613643d989c7121627120fdc9bb063207ec4de862b138e13644e184b3136e045427189b52b061e0c3bc813d00fa264a0fdc3190a62052c27189b506ae12bc25689c3136e34bc4e281fb13720e9c6ec89b106960674397860111a9139618c851527be26cc1ae850d2b06460c3e988bb138a4f344d8895d2a2e1a7c0ae811e89c7058c18c44dd89ee0b8226ac2650531133627d8960837701ec47983e907de448a05ec0bd099a17b40dd44cd902a3102265c9b90bd628da261c73b14f617ac55b44c194fe2aca25ec9c1111a28ca25bd45d1a2d12d613b867d0ba912c69b9871e89530d3c339832c857f0c741938255057d129e1a7833518d20d7a251c43f06120a6413c8dd11011124e6ea9290852b0a542f4829c862f0c5c9e042a781420a9c222448b805e3562153d2fb054d11ae1f7846a805f00bc719430b805e0c2a056c02f0159003e017800e891300bc6274481805e138a235c02f08d5002e017800a852700bc149447f805e54ca23cc02f16d511a601794ea88cf00bc6d54465805e2cba231c02f1b4511860178c8a88bf00bc59d4459805e2a3a22bc02f1751113e0178462888300bc62c443f805e295221ac02f187510ae0178468883f00bc500441d805e2f921dbc02f17a50ea60178c30874700bc5b24399805e291a1cbc02f186d0e4e0178988871f00bc558438d805e2a921c3c02f15850dde0178c0086db00bc609435f805e2d2a1a7c02f16dd0d1e0178a7c867b00bc5ae4335805e2d42196c02f16d90c9e0178ada863b00bc57f4319805e26fa189c02f14250c460178a56861f00bc4634309805e28c2172c02f13d90b860178a3c85bb00bc52942cb805e2692161c02f16250afe0178b2a856700bc59642b1805e119a14fc02f08c10a760178b94853300bc4eb4295805e2e92143c02f171d09e60178a5084cf00bc60a4233805e30fa114c02f16e1087e76680e521bd083e2878ce083f32644ac18a4e83af075c0e081c318f1075e64b81bf1b4906c67d58fbb07c63eca0d5c571233506a627e8532833f1c6438d8020831317242e385c109662f1c0c481ab25ee25a4268837906da2a540d481b103ae067c09789f7032e3f9408981191545067e0eb81b10b8e172425992f709a206a44858bc70b8206240d5824b09a22a542e3896906f20d44276812f033e281c19d837d0faa461cad781e5a98e4b4a0ebc5c70b9212cc97b84d103522f1c2e081890356266454a85c712d20de4097819e8363171c2e484b325ee13440d4896906f206245e38a95025e17040d5819f139506a64b4831f236a1bf433585a4833f18c42e384e92a95066619d824b29a5062635b815c830313f4406415d86ee4d420acc243129207b40f78ef682a7113c24a414d8e9e201a0a2c02f144504ee0508d0281b734bc50f407980f2036c8ab83ef2261036e1f99562819b0334590867515d50336339867715e1032e28984ea8193154c23a40b58a16341a044c5eb0bd22d3202dc1db0692223c6a88214805f00bc044862f016a27bc06580b5019227cc02d89f512ce095c4cb40c9816a0224064862f13dd032605a80c90197278c0af80b512f6016c05a89f504521e3a064c0b5011203340c489b100b627d41ac95a90fa621f434a40b5816a036c06480cb027605341af815f056255da09dc0c901b602d40659495019202d406d80cb0a0e0512065c13b0196057c17240cb8112053429280cd04ca0da427f8715283610ac0af898d29c6032a0a6c15f12f904ee09d80cd09fe1c54044835b05c904ee06684ff01121c542838527106a1f74a7d835b12fd02d605a80db019a13fc38a808900b604ea06dc0db02a6033427f80890312036c0648f4106d20d1c132814d020a4dd41c9872f08f61bf483e90e51f9245b40e08538829b1e3c27789fd16b606a206dc0c901b6016c504895114c5036e04480cd031214240a1805b1412271c13b95ab11fa0d74089833d09861e0c3c38313195a1f140e78a1b05820da4132819503f10326064814d01b6057c59c898e81b7032406d81538a0e505c41494950a4d053606480db0a0e52540a2c1990a4d032604480cd0312032413295a32a3a05140af898512ee26344c580ff0cee31fc4ba41458192022413280cd2b460d1c27f818901b64f4c3c784ef053e26eca9089a08193032406d850701123ceca8c8a1106b228ec0a28a108193022406d80c904ca54740a6815f03ca26320a6cc6f28aa06a2064c0cd09fe0224064805b0632390463282e481b702d402d8089019a06244e38a4502ba036c50d82652b46) (ReplayFast.packedGroup 6 0x66427e834d131628540ce8201040e0e1c52493cd1c7e0cdc4f74207934e28cc2888533147e12bc2568a59144a174c048807d0b6206de1d38eb8833309bc04581611316090c135826104de022c0aa89d9146605dc07280dd06c2296c4d38a150676066471f87d914921fdc28889a7147e025452c84af0a66215c14083c3194a289403e83a71d1e0fdc0db8e7c83ff0d246988d590cda35120bbc08b04d6098413780e301ca05840aa820b040e05dc50a819d04863e8c0ff8a33109e34da0ffc84f1316296c19d81ff012a29642578e3f149107fe19d8e3f188e12bc25685d30a0630920e3c3630bd2471433d81150b5e282c08f8a10837b444488184311e2d063e1aa8683131d05de10381ff04160554045816101ca038c137826104d6090c0ce828f052a05dc0de81c706aa1a0c4c78837109e298c5e38a07013218c431b84c913e6060c0c28021285e15cc526818f09d2466471f41c792b21f548c38d3313b906f64ca83550d0626aa0bbc99f20a6212c0bb837d0fa61f6443e87a1055606f40e389d1032e27ec5e38a3927ee260a0dec011037a0acc32191072156386c2b042b3802204d485a856122290aaea9d81cc852b0a3c0458161040e09ac105819d02aa039450c899b052a12cc505807d141a17a422d8eca831f16bc0c7429582aa09ac5068155109e082c0718d36851f022c0b0820704d6082c0ce815504860a3c4cd83850faa26ac8c38d33133d0a3e14a82ab0b5a0554135826104de03940458161040e082c0ce82b3109e49ac03c828f22250ace045826b03fe145429984d70aaa444c2bb8aa6851f105414742ab81160584103826b041606740ff815501c6213c1558a16852b09bc14a857724490aae51a82b71ba50a5613080e501160554155956b194a090c1358161040e082c0ce84ad0566213c0ff80e31dea0bf417d82950b5a285c15bc9590fa61f5443e9187056d0a561528294856f28d4a1d8d330aaa2b3c9fb8c60856714944cd42ab81160554427853102c2081c135820b033a039406e826f04c2090c2e982ab1336140c28d42ab8972174c0088503051e3bd46528fd91e96503c210943c851f0bf415282fb051e16b414ac2751c760b4c47a428f946a2ff4615851d155509d68118ed9026e3f320dac275214606d48344275838606f4818421d87ce3b3a106c0511e9e16020abd0732152549474640b187e602c20aac08b09f6039406e80e304de0984135886d0dbe474c09d8c810402082c10685ff055616942f08839194a106c289824302aa0c8c0a3924d12d231cc1948dc905fa0adc336899b070a1f548c39221135505562cf819f09f610ec332920f08de19a42398333249a0dcc15b853305ea0fe438284b8811709ac0b28457052a09aca2f80ad0692037404583d102ae0de410e820102a90876135945f08ae0a5406e808b07a60264056815706f20a3c5be841b0692038cad88275043a0ed41d9801915061a8c2d282b70d0e0bea0abc457052a037404583d307a209844a08d9308360264135945f015a0d2407280e304de1dfc93692a50c7e4c74ad88275033e077c83d84d1076a20e41fc8427043a055c00e86e101ee4c04152854f0e063bd41594457852a02b41a480dd01c609bc130826b127e059428f86970b3e115c3bf8e030c7d115e14a826b02ca037428f869706f22df49838df8852b09bc130826b001e090c18983850faa461c251835508ae374414a94a089d30f04274802108221a1c1428d948a3b0cec28e458187d2113a2b9caa703124dea2b0c561274915961a48abe8aab0bec6b282fc8aa70c548ff45499ada0ba2284c5091a2a1c4c459453f87b20f4c25c453b892e0fe465e4537822a2842297d015201e0f84802452b9cc239941f68e688a37146c5854525934626ac29289748a5343dc882842f1e31149e24a8fd28a4b0cec71f42af855e225417d428f9aa20a3a291ca5b13b254bc51f451d987a2c6a0c7c45b031d146e5838a6b161a226c04a45099a2a14241f783e11d85142675c83e9223d141e233828706c20e32046c08d276e371a27fc34d0bfa380a1c3ca1514b2292414bc6e3052e13fc0078387194e110227fc29709fe280c52c8b8d131513fe14b8a59131632fc1ab958323061e1c3e98887273229741b984ff0fda14164f780ff147d13fe45d8a5a852f058413c42058d4e0d648f9411181fe19dc1ab83370a1e53ec3dc8d230faa1f5c6ec8cc10d4a04443db875500560a5c6f4856f040913be27e8cfe89cb05c479944e389c60cd4127845e89c7092412a8286869f43aca9e90e8863305840a242c5a89238f215cc00f069d056e081897702c20c6208fc4ad041d040e18c810302c626d2081c9bb0632040c4e1811f138e056c4d8822b18ca27144de81fb89fa24da0adc1fb1382143c18c93cd27660ae40ad89af13660dbc177827b132646c4162411f8206270c0fd89c106ae0c6428a93df09ca26cc4de84af281626bc08f84c913624f344e284f71ab217a468284ca8993044c1c284c92b99040e1ab81030d3e13fc4e384e309de26f227fc357063213644de84ff1362041419b80ff1bb23f2466084ad1f820fbc4db44ff86320d5c69789c509fa0d2c397866d03f627044c984f18b5a32c44ac410386320d5c69789c509fa1b8c66d89bd0206271c28787b909e24f9a081c357138626ec69789c506f6))))) (q (q (q (ReplayFast.packedGroup 6 0x28ac0808a0b03ca081451293a7020618b412389ce840b015451481450202282c1028a2704aa093c4db8615139d07fe18c898100aa28a40a28205144e4f344f2836503fe282c473959e83cb05140f28319130201545148145040a289c9e689e5066e38fc0fd8a20840b05140b1820514560c644c082091416239c1c24209828a079410495b91449082602a8a29028a4e9c0ad8251133908160a2832900aa28a40a2810114161b8c1ab820513ca0cdcacf8c650fa628843e0932113f20bdc13b811311a6372c34f872102ba273a102c055145205142c684ee83ff058c0a24055828a01540f2c1631415015602a8a210e3a46640a28e370651036e285820480ab051406d8a27095e01544fc86c702c2260428881ff14560dec38e89370412134427689e519be0bbc43781e481b707fc515835901b507fe0a2805513f22f1c513816113020d5c06d405583fe01543158a2483ff051451581ff065305844c041ff8e3a4664a5240558e3a466418c898100aa5294515405586521f548c3805513ca33dc50f4055863226041978a1d06a60154654810280ab051427d80550142273c12791cd0276287c3ad92fb09ee07fa194c32f143a0c644c08d1d0bc60ca44f28055139d0cbe1a98683049e18f44e743298b6a26da191c64922e902461ac809086030b5c039947a85bf431c883864922250af63158310856f143c6eb4295883e065c14c421d86760d0419a41f589f211a49d888cb0be208a20e7c35d02861f240e7903282f70d040bd85ef03e902c6a2980b1043a3b02066c0cd052a2cd2159c52f07da0f9c7ff428d9102461c14642ab92aa252c0dc8952854f13f4007415582aa4fb40d9836a852b1c740668b1f0cfa2bba146ccf705c105660ac949284df0e54317826e84e7430c85e84811eb509be0b1800a819713ec20d80ca84d7022c13942618882090602d8164845b09044f142179ffa43fc87d8f1b20ae3ac403082de841328a45058a1f045628aa103c3b928922bd2100c1bb11e63af41f08ec4838f071c100916507c244e2100c3e707c644b20e3d14722420fb48a8419982c204ca0c7c42d1f5904ce007843f018631ac09982e5083e0a3417041338266061602d8278826718ac02d8279018604cc3178c6b02be4e940c7942f0c5202640458349018616cc2a88185042e045c19087ce831f022c14c818f05f63d7a099c05b04f204cc31782988267057c18980c318d60c440e38133001e4ecc0af81990fa60af420f41c783a2056a099c15f0626030c6358469001e057c18980c318d606643e987ab026608b20cccd73094d063e17d909a82ef092c00793b30622056c0e88d73128a1f4a0aac94d2121024619c82090701016e0af831300b60a64098815506aa17ac0af805b0122138c26e8d5882ab02440ad40c1869208643e3821481230244007864102aa016c14c8355094502460af831302620cec02d8299049e477c3ea91870186147c04882e10bc2379a02dc63d062204c431e815502ee016c1ac83090d06095c165405b996a0dd404581db1b8a01cc31d80990a3e030405080911e02016c18885e106b60d64276848705c905de0ad81550c7a04c41888359170e4ebc3e984bf274105560af83128263003c21f40918116028434b80e71ea20ff4153408b83320554045816104c209ac12180910262266c4cf8995135625d41b08682826302440cc817702aa022c0b080e501ba038c137826104d6090c1008131139a283450c897f06c2050c0e38bc7031e4e944fb812f1422283c0cb81131dd22b64286846d1fce1e042148d90838f071c50d418f895e0a52098c131040e063c257851d13ba20dc5318295a7b61afc31b855323362444a2c85790e05081e257898313a220dc51c93db0d7e3f6431b85531222516447441318262260c51790531c7d04c6098818f831e25e2098c3570a3a2774526883715b2045471f8a630f060c045e387c50262281a100c091033205dc0aa808b02c2039406e826f04c2090c10083850fa61f548c19187040e0a3c699898f2b062932147c9832b0628ba103c3850fae1d543ea9187040e34cc4258a35012a28b2103c9dd131e297c41b85ad14c61bb434f8207095a3f642e988e8840f244451485d326d90806048819902aa09ac5068a19142e17a427c85ad016612c20dbc99b132a25d441b89ac81230d3404584fd03320584130826b04861cbc048899b132a25d42898533036e26a49e684af132e268427989a2836f19b41cf88370d3e26b465c858d133213244cb4091869a022c27e872f0cda0584135819d040206640aa80e504de081c2888533095e12b42e98091051e13c451a8a41144e01f42d781b6851f283450b8a0f141616b443a4207869a022c27e872f0cda06640b0826104d6081c105828f139a284450b836115b216b4a2a878314361d5419786eb0d5627da147c26b011605840cc834d09fa1cbc3368207041606742f08135040205dc072826104860a3c4ea8837149e0cbc2aa93a51b8d0a3e1ab8a8515b1082e4bf84f11319081e1a6808b09fa1cbc336816104d60674307819902aa098412193cd03021a14103897f130625e44c3897b130a0d5468d80ff09ea4d943ea4207840e273450689e31422283c1b08dda840f081c4ea88370c6e293a103ce3f066e272441b85a513e906660aa808b02c20394137826b0486) (ReplayFast.packedGroup 6 0x3404c891d028a0f441ad9107011a085a023c00f011600b49d38163009e1b8c01e8047007e013417e812082df141411682570a7104867d39057218e3ac40df8538809b022c016809d008e00fc073800f274e058c36f804f0dc600f41a68215001200140068513054e1c548d282070d1214cc256847508a213aa023c00f069a022c016809d274e058c02786e3007a0854190896d0432183c27f8317024200240028513054e0134041814505fa0bec21181730a66036425c818d04be0f5c151819d1c1d00f60b08099030600f4023818700960bf40db816f037701542e98078836f00240068aad1d620d6c6b6849903760152027c34d005a0484027416f882a49142e6414580aa174c88390fb07da444a090c09d011609fc8d581db29a2333a027c00f005a058428982a7069a013c01e8047024207ec0d4847b1ada2ab2090c02d009e1b7c42781830116003c04e8163146a0bf4536800f274e04840fb89da809f022c007802d013a05849d3834d042a0c844b68121009e276c52c898d106e2982027c34d011600b404e821506420c5c00781610012144c15393cd275a07ec0d4847b009e1bec6b684471b9a14e2090c00f0a26058c9d382a701160d3450b899b142a27340d4847b049a431a07bc45b00a9013e9e681a908f6498a016c00f1a4e022c090822301ce051404c804f001e05840b193a7054e0d3425984ad080246f4397929d0bfa156c0168c0f205a198c0828fdd05fa03dc10a812f03b605bca1e92c0805b0d34153800f0242022c111872f028a039c20584ad096605840b193a70c76168431b81e923ee00b41c3892d036d07a600793a70dbe058c0f4812101160584111809901ce051402784b3095a102c1a682a70e5e100494e94190c76168431b808111ca19b41c381b71b9a082c15680f70212471446b8a38828b003c28993a7054e0d340a2853306ea1cba0a2c00f0a2606a416282a7001e0484045822300aa566c0f486df274e1c5425c940f028a113408282ae828b051404581212b360a9c38a8223001e0b1425c940f09c2105c1a6872f0cda46f430785fd0bc2015436f80e700f60584289816301324e9c816868907ae18dc327855b059212ac0848129027a1dd43bb877d23061fec434922f0535051604581212b360a9c38a8223001e0b1425c940f069a46f42fe81e9274e051481683d70ab60cba0a2c055020a14142268144858b003c090808b0446015436f80e703d24e9c9e68105251a0abe0a289650a0a116c2dd42018402015213ec4d9141d088e06c82cf01160484acd81e9001e144c153834d0e2a115422882b309d63ccc2ca84731c41084e5928b01052e2cc20d8c43123390486153834d237a04842fe81e9001e144c153834d01be0414906902d06c606c41eb855b0665048610981e901be048411141c78a060152090c015001e0d34153872f0a2614cc04582c502424f3437d86ff095e12cc15981c710ca3fbc29c4121801e058c1a69419024212e41b594ac824309f409082ae858b003c0b0834d054e1cbc2898533274e303c330866301ee0b14256837509320aca162c6610cc603dc00793a7025e05bc59e92a48447003c06f8171058a060411142c587b60b12111c5fd069a0a9c3978223001e144c299860f274e14fca0c85cd0565088e0078513054e14cc9e6902d0a7e0b120e3c055038e217411143758b2a512a1b5c60f001e4e9c912436387a20b162ca82b2836314cc0d884b883d31b7c0f4860f078107a61a6800f0dbe4cc4399419d801e1b7c045800d001202740b0812d250a06740b78b3d058a012c01f84ad04323dfc058419d801e0264006800906b607a40b08163274e0a9c371834d250a05bc59e819d0e5e183c952869886b70d8c34d41e9801e0d34045809d03060c5c9d381090dc601541ad807b084619b409e877d10d248bc00793a7069a022c04e8183042a0c843f681e914b90d8e0278aae83d3003c9d381090dc60d6c03d816103d2262a1adc0550ba61422197c2a706961b7c103800f0a220cbc199cc07095611c4167432f80aa0ba4100429b85360cbc5fb8ac925ca3172197c32f156a310c41b8c02865f116c6aa429b975a2e7c14d8b96846315ec91641ef84de1f9c5438ce480030a7c2448801000208c20bac60302ea067ca8a41ed90b607bc77d81ed1e4907be0f581ef20d5069e17781a7056901f603e80548163104c05880548653058402d862f04f10c669d9843f06120c440ad82cb1ba20d642f8825127610c2e2948f13085a3c52159c4110a120152141c3a700a909ce24784c7091908268df8104840b1a4427741178116045a0ffd17122da1b948b941e589a256da0e3c52b038e3eac1f98fae838f0fc41f78fba83634f340824145828a06c2081cd27001d004e009800e815f0c2c172401389fa4bdc00986530df61e8a009c4b303f64e9c08188770f46195400980af00a9004e999806b00262b72057c4b3020621dc3d1944903f614240b085490966040c43b87a3289214240b093cd274e4f846bf86550c02041405781fb0c8207940e381450606045431785b314ce0364139929d05060bd20e3c1e5113e236c37c81c7036214e418181c1090a450a0a2c1451f6a0f847d7414587ce05120f2c2b3202a40041f1900a828b0fb47d441038d0a1a2c2d941018f46003a02ac31913020154514814503fe)) (q (ReplayFast.packedGroup 6 0x38620f81130725035e15580e101ad0a1e323832284e713ec0718d03190218c430b426780b6006413c844b0c4e151417c42658966318a0a7c0e3029d098632381aa83b3172467987090c0a356c0ec423390722b544b0422995c2063a10ec803059107d602e81e3053d01362c9804c83c748ec16441af9a5e28b20cbc5d3040e01f4756419382c600620c1c34102f203fc33e939d035d05de76484311cad053e32a8d0281532d5c054883b0f7d049e2598cf3240e17640ec88e0823712b442040b989f60284305931c815b239ca69402f86de0ca40c6898b1766297200fc7d329a50066098801904f2016c680811a8033006417084f7029e046c1218269003e02b4017848b190617c421a40ad84d2053c08d8019024e0c1c14c401f8032046c05c80ad001e022c00f8318829f022c0ad411b815a02e413d801905c2003c0458243023609e423c805b029e0cd415c833d068e09941a182ed09ee0c9c0bb88bf065a12a431985ad0e3e1b4c429887903060e8a0bbc22927ee22048c3871f0cda49b46ef414f801e10fc190808b0032003c08d847905c213dc1a0872504f2016c1c981e30595046e1388312817302e4189808b0172046c098821d05c213dc00c8243029e09e413484631ab205dc0c985f106be18ac0fa81330745064e0458019023604c412182e109ee053c13c826902ee02e410e82c3053a10743158233032609ca0bbc38f068e0c1c22c414f8262003c02d84c308ce35620a5c59f2afd046e08d814b01720064121831302620d041b0830710e20b0c20e87d3032e1eac3d2414b8236052c05c801905c2090c0a7826902620a1c017829d09ee362a0a7c00f05c202e4045801908f2186c0a78a1902ee13dc08d83410e4a21bc43e83b70296044c130806d27ee099a130c12f204905de18e827906da19cc2d69177294e45d20a7c0b90116006400782610296003c0a7411b829602e400c800f01160cd415c811b08be09a40a7411b811602e419a835705720d7c170824304420254196811b00da0adc114411b85720cd419d814b023502e6138827900b60e4c045800f0032099413884790c3613540bb832706be065c05c417785c2022c007801904ca09c423c861b02ee0b2c26a827909ee0d0439281e386c24f5a0bbc46501734e9485a4019801e10fc149827904e20c4c12182e1052609e4134829906aa13dc2128d590bc20d240718445210209e40458b5705c213dc1218355012a3564138821d0706038c3e987ab1a6219bc33c866d04d2056c18782cb05ba07442f3801903e241cc05c8821100a0ac200cc2cb01162d5c056817700320ad41778ccb052a3c1a0bbc08b16fa078c1b88177083d0d261498dc304f10a4e0458293066717ac0ad432fa52e0ad2149c08b02b60a4c02d832f06c20e4a197c29305c213dc045831f0e4a4f5c165429380b60b8427b808b04861354197845900b60d1c2f5838d1ab218f4149432f81160b8427b832106ae4ebc0ad432189aa0c4a093c26904e2022c121843506ee30d414e88710fa61f044098127046614b4139c133072d049e1618269053a039432b8b7d124e042434f91d10e7a107409382db072e0fd413983c305650c7e1a0815a8237141c193833508be0d7c1d183470a1a046a18bc5c929f1046e08d8fdb16290c5619c8e3e85ff195493442cfa4c224220ecc65f03b1086e1a4821a80ff0f7c03f42c987be113a162c3df08550afe1ef83ae855f0f7c1d642ad87be0f2a151c3df07910a7e1ef83c685370f7c14f40558b5e015213fc3f100a9097e1f7805484a70fb402a424987d60152120c3e900a908e61f3805484470f9402a421787c6015210ac3e100a908361e2805484170fcc02a42078b6201520fbc5ab00a9060e3fe818280030f9c00041e987d208320edc6fd092506de04584e4835700ac235419f8ca606aa0cec2a72059063e277800e831b1fb40074187854e55e20c2d3cd001d060e27c823882e7067c3324153873205844c34097949201b60a98cf5095e2f1c04b85190d7e04140c285331aba13ec942862b03064cc49e1806d146614147dc818f1f8901b60a981850a3212bc29984fb0c56060c9e186bf1aba2f1c67a8dad0256006c0368055250a4cc42768097020a05cc12193db06420c54a0588a5030e086c0c680df12ca00ec22d86fd220d0636121821b01be36dc01d41878c3602947ef940d030e093c1248a19045a2d3c59f8b45011212d20c3c24302b60954129845b171106160a984af121505ce0a98cf5095e2f1c04b88a50dba05cc740822d1f9105ce0c187f10c56502c04b81730a4627ba0c1c153095e2f1c04b88a50d7e0bd4383417382a64f6c35f84af06a21464336853303ca13b493f8d3100aa470c22d915e829f087413c8467029e21ec3ee837f04ae0afa0a9ccf5114a059204bc62b012d053e13c8d3308f236141d44097914a025c1208278828b42fc86286432185025e35f84af028a33d45e38519012e14ca0a2c6bf095e0bfc9ed831f062a50bc0a281890b2a173c34788d0828b053c381412189861302046c29904960c4a03cc1610309018e0a983dc809f5544839404d80c6189200ac00d002a0212023cc711ff500f62d3859b056500ee03c841500a900b60078047020a00b415484ee805b022c007802d013a011c9d38163009e1b8c01e8105009200ec27f83170012) (q (ReplayFast.packedGroup 6 0x686a2a80b682e3045c08a8019018e02dc0af8193141e11b4571890b13ee0dcc65c818d020a08b47bb92e31f4d045e0c980c702be25fa063c0b702be022c00c824301f638fc2968991130a11b41c287d30fae031c4098755097e07744be83731972063434f939712f5031e3ea87d710161d5446c897b0696063c633866d0dd225f205bc1e901ca068400c81170966022c0dd8185016e186c06381150906057c0e78d6d11f60eec0b84117890606840af81bb018e04540c28117016e076c47d808b0c36442c0f4c0b7034206ec0c2808b0239076e045861b203a471405e41d38966103a05bc019037606840c280c7022a057c04580dd01ca038c0e980b703ab0bfc68140b7896611143df803b1b9e02da0e9c4250906474c97d81d31ada23ec906832e83a7120c97d81d3252a0024024885d03aa00cc8068e711e8608340f440338e0200ca0ead0130e0236a20e9d0192046082c73a4117834206ec0c2808b003209cc241815f003206845e3812f018e045404581bb030a186c0e981172049073e0728e73202e073c10582410ff247bc80741cfa00e039480b825f1ce506ee121808b0326031c0dd81cf063e38fc0ad89e31336060c50741bb8376074c0638193045a0d94aa341bb83a6120c0d08019018e04540af819303aa2f1c0978105045a06ea0eac1d30326286a0e9c0c70116090c00fd58301f6007a0e7ca19168638fa063c1a1039e074c241815f0032263c0ea8991178e04bc4be8105018e04640dd41d58326057c4bf801909fa022c07d8359098a031c660807d12e9074e0e7815f0116262c0ad897b0bd62b4c4c241cf82be064c4bf81a1030a057c0c98019039e074c13d8bc703aa0cec4c8850b04d60d64121836f06fe1f4c43e8235071507560af898e83a7057c0e78483025e37cc4be41cf85de073c0af808b130a13dc4c5815b1b7a25f20e7c15f030a263a0ddcf75122a3dca0d0c15f131a06840d8c193142d0686ac191830fa6068404585b502b506860c9808b0486305c18a8b72803f460c00f414f829e00620cdc19b042a090475e419b9d8a097c891417982b617c4506417182e244120bbc25f226505c6757825f21ed05962a685410a9623fa0afc161003104ce72c8f2f1e7206ac78f4131840e068467c41299466048e29481b10615047625e815b0bda132a08bc1930116022650c808916a617ac1178a3281f70ce40ad40c7930a03fc4bd40af92ca512422483b90a8203ec08b8505159a09c48f783bb00124d042c180af04d214e48f5807d183637740ab82fd086208e406384af0ff2394a08bc0f71d9a04dc124901922be56448a440fda2b24514ac8901681f711249a0944923de2594070807d0a7103860bb8ed6818f3b1c4338ed0818744dc8af825f1da902ee02d800f0a62443a02dc2a7001e13ec29880bb05de016c061806b1eaa4bf406f80e522be44dc83e90e51e6a094c0f5842f22da26e40ed8564818700ec0dd85990c8217442b88ed522be44dc0d5916e8177003c990853102c613ec15384cf09a247bc1dc858312861d1c224954f0afe02c4177809911d246e49cf4099813207fc16d88ea81332c5c59a8b3715be0244581408da196435c12f8e9e80b7133c268805a80f349fc16d8d5680b74964250400f80160c4c007843f067601e420f8e0d01c21f4c02d813310fa09e41cc8cc9057901e600581650176056c04c800f087e0064005831306520dc4061807905321eb41aa8123023a1a8c0b880d1108a08646e885e1059602346ac40bb80160c4c05d831106b2038419482991ae61f4c43e8133291a0e6205dc00f087e02ec20f800b0626031c14c932106520e646538392818f002c0b2800f087e02ec20f800b062614849ef82dd018e35ca05dc1310176038600581648177002c18983290532091c1a9833901760b741bf80c78faa461c07040bb80160c4c1948299048e0ce4183830904ce0c444658116801702ec20f80c705320ca41c9800b05ba2d6c31e83108017031c14c800b05ca0da400c89468017031c14c8329072618f4188850f0176107c13b80c705320ca41c9835d08fe0da4007843f00160c7c0ad870f00320c3c089895d2412073c3c087830f6a1d243e281d503a60b042c882cb04ee05e40fe819b052219c407e80fb0e9d0386a3182e0818f0884005815b003202ec1658295048a0892005c15f0176107c00582dd07262d6c18880c70c7a0a62063c00b01760e4c14e8279044202ec00c82cb052a0934112400b868a006405d815f0726038400582f3238a50dc188400b8176057c172800b0532031c18882cb083e0e4c07092e527523802063c00b05320b9405d841f00da057c1658399018e0e4a005c129062218b400541298176107c194839306ba03841b482e504ee006497287830f8a3e1c160411782660e6205dc00f003202ec44c82e481770b2c00c815f087e02ec13c833f022e07bc16e94a305c1045e0af843f07260c4414693f6817702ec16e81170526056a08bc62b07260c4428780bb05ba09bc14c836106ce09b413d82ed28aa46c41cc886f0252137408b412981760b7433982e0822f026438f85e1022e04a4478869f27cd09b617280ef1ba22a4205dc36704e2251c172826d02b60bc41378299059605e412280ba853b0b7420f8b5b05790a4e007843f0682057c1c982bd001e10fc170941728d9) (ReplayFast.packedGroup 6 0x4d4c15740ad90e62b5a04cc0911a96037c00c80978432025611e815a8123456489982152299022e21e81f280fb00a40df807e80a7014c07e405ba24a3b1c111914080ab38ac25c402381be030a005c1630015007e551811317a1006602d801f02be008c4c383570122292451d808b02b603ec0c980550032090c13589a301c60df452687d70ef21d5403e84b3149616b4376869f02ba02b4527407d897201f40c28303027d02460af8023003e261c02d815f0046007c1348a8d0486022c07d837d0fa621f431593f7149d015600f809100460152048c095012e004c3158023003e022c0ad814f149e28bc0488a4c812f057c00f8023012a006412180990a2a2f1c6318a9f012e28bc341890b1499026600f80231476008c0af801f1582022c00c82431a4e056c5248a4d09ee17ac6ac40958046007c5258023003e064c5088023003e057c4c380990046007c1218357012a293469380188133008c00f8a3a80b7008c00f805583262842011c0190046210406380e500b6008c02a831701ba008c00c8055108209a40af81930116090c04c80fb01f2045c0f0837d0fa6263ca0b87de822f037404585f102b503e601180191082022c0c980dd013228dc51a815f00aa09a442581ae813305e450c405b81ca015432b8023007602c41dc857f0132127c01d87472ab63b54105805a8133015400c8023007602c431583b90afe09a4652874701162d5c420819311d2443c04c82fa81bb008c00c85110a66015432a80dc80a3014403f40dd81ca037401191591da20a04105817701e747bc8b540e389ee0e6a063c019011613ec20d80e303aa110a02dcfc3026e406a02ac02300321444631805509fa022c30d811d22dd015601187ef003100be705820b1c3d008e0118139003212bc0af81930116090c02a805b04d6285417d89a701f609ec1b78a59018e262c1ab802f022d031e00c84ad040e01f409c815f0116090c4c28b6329a60d5c3ec87d70f421de40e5813d032a0424175869f0261016e0118139003212b425789a714b203940cb4055804604e400c84af095a041428281930486174c17e8fa11f3a082c2ab4023829e0064045805500b6186c27e854b095a12bc079819300d2008c0b580e505fa0acc24c818f033a0aa42ed8495194212dc105814280b70154011816b003212bc256819304d2196417d82fd00b609ec07280e30566321c24b8499194a0bac19284950bb6081413d82690cb20acc65282eb06a2022c94f861d0afa4fec07c80c701c344bc766827f22cd031e04588e9018e03ec660820b04be44ea02ac16b00aa006425781930032470417e405581ca0384011816b0272006425784ad0326038c17d932100aa283c141813302e344f4218912e80ab038c0af808b048603ec02a82691fc60df43ea918702e20a0c0ad93d1135601f475e41718486022c07d837d0faa461c52184f91ab204cc96e8433225d045e04a8a5a81c3039400c81391466064c256826902be022c12180e10b52038c506884b02b603ec1be899f0fb201f43d08db10399038600c84af095a267c51a807d022d008e09c8019095a47bc22492fb07760ee40048541004628cc13481ad11d2267a011c019095a0ee4a24816b02e24bec3a382890a8215741dd8023268211248f781390116090c0d080e120e6087c03e813702fe1e5442181bb03163cac0d89160837703f40d88eed09323c820d8c1f102b5038600c84ad01c2082c72c84311db5038600c84ad01c2090409b81b10932454a0d8ceef086240820d0c019095a3f040d0820b1dc610c47e541a19c9a10c473541839cd208e47314171803212bc0c982fc82d704e400c84af095a05ac8f784492a9e1d1c1dd83b928924d0400485410afe060c0de81a11d5236a412481708343082c72884311d5d060e5198269035a0fd44d48b1115d203fc33b8fa482f7060c0bd825f04a63ab20b5c019095a03940b54183a1e23aa413f910282f73a9c10590f482e3126487e41398326190409c826a82d73ac487d825f220d050e03d82b30932050c09b8faf04be3eea0a1d01504be401209cc641003212bc25685d3028604e400c84af135212b40fb86410ba6459a09cc019095e26a425681f70c82174c0c9806901ee38ec88982fb05fa016c0718139133d050e00c84ad01ca050a02ac5d301ca01544d3807d14b2045e1038ed880ab039407b8055022e26a202ac07d00aa3b220a1c07d00aa3b6209ccc810dcd045e32085d301ee07dc8b340ed89f22832063c193133502de538852d14e9007e07680b704d2057c0458243029e031c009801f02b6260c4bc8307131d031e04580ed01f6090c71f82430116057c05b80ed0c562634063899081db06ec08a850d0032064c0768117295e1e0c40b80dd141e2d9c3cd40ed81da045e05b81930c56286a076c1bb022a52bc3c188170ef21e043d383650e2214340a180b704d2064c04580190486045c0d880130966286418f816b02b627344cd8a0f03a2053c03e817b08da336c6c882c703061d2450681390d621ab420c80ec822f06ec0c9827c818f03ec29640b782be064c08b897f022e057c063898f016e022c0ad839b09ee261205bc297016d045e0458243003e045a09ec07d0279045e04580c70326286418f80b70dc6120c1c38a0f2946266a063c193018e05c450d81a1022d06ee0af819312fd)))) (q (q (ReplayFast.packedGroup 6 0x15c07782af0fd21d9403f804f05162592077c1051f3a006409194cd009e14e2075c0190cb6041432081ab1f3243bc116805701d6048ca668539037e412a075c0270c820a6c403876500fe09444b280ef02b5037632080c3032e006400581050cb60bf42028e5f1d5203747534091820a1904061801901d6397404881ab1f22101432d40eb8c82030c0cb80190cb6101407580f30356002c00c82fd217d03ce00c90bb00160bf2075c0191d3a3a6c06ec42d0ace00d45ac40c3a22a002c0cb82fc815b08b4282809984aa056a04ac64919f5014e08e8edb00a6097c8b440539c86014c04c809503a208cc02280ad252a45aa056c233083605e424a8096813338c46f285750e61025689e87f9012a014c1eb80f32b221d1c8f78fcb026e408204ac0531d763b5c2ba83b90aea55740e840539db6082c04a80ad00a61fe4721809880a7082c1e18e430922014c70980ca80a71d1c1dc854100a502b610591588157124406540999c26025e0e880cb008a0efc2a28541117902561059128807f00fc99c409180323e4a045c1831cc901d6203802e807b092411c8e64806f454c1058ec4804709cc4ff40078046001c017c03f0892037c0f94023800e006401180e700d201149a083bf252a07a42a2802f019622dc21c81a107b2022a011c00708aa02c40ea91ee80071d9c0014007800e030c06c8f66800f01d401185d30186001c99381fb22be00640ea80df033e34dc04c95bf1465001e06180230b2a47b40038019048600dc82d911d0366164c81a816c806f006412180c3004616548f6915f000e085406e81b301761ec2003c0230122001c853886501f2169c03b80230032335c03a925b0b9e516400a8039036e0252003c091014e02ac129825f007a025c8568cd720ea00dc8848cd720ea059c2d3806b075646e47e180852b66406c01c822101d6001c79840978046029c04880ab04be00f403585990ba6352c993806d012e233c37b80ad0b9e00547c681d50332081c2a1926d0256069c07b40978122029c055825f007a16640118d4b0032025c84a40bb8ade07ac136403d8046006401d80e71d1e00f46498c910ba621940d080ad0216127495780cb1cce03dca17949f0042193c2ee80bb238d042e023804128c2360c25240ab8122008c84e8865015603e601d85d3048e02b695b86f7040d02ae2d388650032432c01180ab2262192405691c701be04fc5198d3704d24c8493640ad8032432c898864919ae416c110825902d902ae66b80230032025e92d85cf28b200e4799844501f102460118019046a016c12180ad01564274991859b24b6416c2e79459001600e47998445012234dc11e8097169a2d7c0be40ab815a016c00c8243046a008c10a90a12646166c92d85cf28b2002c01c8f33088a34dc0f680aa815b016c00c8243046a008c89290a72646166c92d80dd0b9e51640058039119a3ccc2228d37015702b45af8b4c812f3ca478e82151e450236046810b021a0ec2046c1690e961d143ce876d0346044c05540238046037c13a82788047025c03a81510032016c04682770b32008c42e957f10ca18bc955804704f6097c72d8e8f1ce2399c1139291048a11dc4c28115173909ee7d68eb7026e400a13cc24d00b504c6098823284ef01d402d859900462174abf92ab2ab509d600c8075012e039c0119326812f01d406c805b0046241203ad16d226e094c8af402384ea054401185c3012e1bdc10380750b660a141ea812a812f170c38386b90b65008e2cc80190ba215c42bb8023012d09d62cc9291221d09ce08c8113130d09be80482152031082603d8f4d041609d2038c2a70411018e038806281ef141407b896484db10bc46e4269a33600b42ec861884cf03640f4426582a21522126c0d9043d016e02d824d1d6e0854760424d80b6090412f911c848f4404879825f1d5509168ad8ed304be44d2121d0d121ae08548654235846a449488e8239226108d611a9141042e455a11ac21504a6452a06ed073042a419a007c0dd001d08ce266800e845f470400741d383a6003a0ecc1d9001d02a6054800e8237046c0074127824e003a112c2cf001d02e605c800e8447363c007421f8f36003a0f2c1e5001d0876420800e841b491c00742079aba003a065c0cb001d047e08f800e83f707ec007420591da003a09dc13b001d06260c4800e835306a400741818302003a0ffcaaf001d07f6679800e83ef33ac00741f39a7a003a0f8cd7b001d07be484800e83d321b400741e396aa003a0f0d2f7001d0776485800e83b7318c00741d59a0a003a0e8cd03001d073e673800e839b4eb400741cba74e003a0ded261001d06ee288800e835f12bc00741ad895a003a0d0c513001d065e259800e832b145400741938a66003a0c5c531001d05e627d800e82ef152c0168ef282eb003c2ec8af282d70d3c14386d522cd058e00785130c9e1af416a416181be00ea062c00f09f6106c062924707fe08ca0afc4730b490576007851304ca13ec329896120de340a0a8c161001d053e091896482870f3c206413fa3a6003a09ec21d0fc904e600c952882670cec1ac8381292e1f5425f8f808263106c28b8174823b3b6c8b4824122a9045e0f182a281fb213c10c857b233503e611e8d37137100be0178c9081370d5c04d815081bb13ec204840b0a66037c26d87be818f) (q (ReplayFast.packedGroup 6 0x47748e68039109a0582032c0f100ca037207ac55f01e103b60768e792092071482840f1897607a2076c0ed1d5a070474c40ed837e52ea02dc40f00b50376119883b027d030e432823f03d101060789461249a010409f40bda8c2032a057c03308de12e2056d2fb1ced027625c8006811306c478f82151e4d01c68b49155042a44f2023c071005a4bcc15380470b2a044c04480c303c101c604e802d25e60a9c02391bd0636165408987150112022c10e8071015a033406e40ada3de080406f814f015d027601692f3008e165408981cf01120bf2023c047011200b49798595039e47940c382fc808f00b402393630139011e04480470ba648942ba81fe808f1654044802d25e6011c8f28186808f00b49b4802d25e602242e98091003202740a881cf020a442c02390c11ada02b47128f9d1cbe0fec13090f2813b00b4979801901be05640ad4089811200cc003800b0b9200640c28101020a1bf47d3816f218d022604e80890066001c2e480bd02a2048205ec09d25e600cc8b74089813a00cc003800b0b92062404495af0179022604480ed143102f601981e5013a001c2e4818906ae03ec71b83810fa61f5443e918727ee02f493f895718ad03b618f8a1b01da151a04ec033000e002c2e481890b2a060407a809d01fa05441e7812312fe28442ac8a1a82473f8c091812912f2262c4c1897504961a0a094c33b176626b452e8b931471048e526898f0ab2298a07ec033000e002c2e380fd0dfa1bdc0f2812305ea22a43274123806603f40f286f70dfa001c2e38de30c9d03f6019910e81eb16540c0819f0066001c2e481890032020c06f8595043204a40c881230c7d02fe05f820c805303d4014907c813b00cc00c81d31c4a027407e4133801600cc00c865b02d60e1a095c3f901ed049e0c58e2a80f338dc4c740138c56004c00c8126802704ac01981e500f20064903812b05de17840a88139002605140a581331486263c4f984f31499052e5278a63148a2b4c4fa41459432278c5078ad3142104e613882f1024f481c0fe8579024d04ae09585c90066006490381390af6050a09cc019240e088c009814524c904ae0d081510066076c0958013027205140a58a63149a4de44c7414b828a04e400c92070bc2002c0a5813302ba2a8c22e898482bb4de4508414b80321724a7a800b1276286c19d81450272006490385e1149e09cc4c881f90a1a1e043c19187102e1c9c336882503c50516019801903b217246ad92070016079434981e309a6167c7f982f48273006490385e10016004c5038a09026627da095c0130032481c64c92e724ca1b842bc81e2825308647a98cf0812f06d404b412383be086a08ec59b2b6617441318f32822708a4117410b806606a2053c03302f207bc0f480a714ba4e444c540f9a292454c129912281c30384120820b1bf9038664b82391911025e4608e7a80bf05e404b843b276a03e400680090a4d00f612081b48067017c01e8113006606bc0cb810b276a4a2438080e08227065c0d7805f007a042c9da928900661c04089825f01e5044e0898197035e00f494480330e023b62089c197035e017c01e810b276a4a24019870104a603ca085c197035e0024999405f80661c040cb81af00d200f402f810b22ce386c766827f225e025c3fc410b80d2042c07987f9012e32841058e3a8217097c08e40f39d7a082c89d405f832e06bc944403d8066065c380803700ea03aa019c033007a03cc119815d0216017c0628f7e821703cc019803d0466081442a40f3832e00f40bd80df007a04fc01940eb81e603aa019c10b032e06bc019803d022504761298ed882274a240bd410b832e06bc0198113021504060e692f30201044e0cb80f70065042e42e932725562ab2029d01904a6408a019c03d032e014c086810b0dea014c0d7811d02a2044c01982e7004500ce0cb803d035e080466b896f00660c0c05741138dea00f4089411d835e04740cb8a3b050628ba08ec11502a2065c4c282831305044e87c848521dd042e01e819701d600f40cb80f2815f3e747cc82151f35014e01e8197040206bc0cb8264807b065c029810b089247bcaa78747015e00f2085c053032e042c13380368217065c94a804515aa0742073c01901cd014e0d781972666065c0298009231e4a543824053835e065c3fc88650fa24bec983853b0b4600241df93b503e61514a71805325561bc408980972b8a1b840508d0d0c56042a089c32b064a55f2086c26f2021042e282833313e603fc521408b837606b40c9403d811600f47da82411f7500f6045803d04163eca07cc4372891028e03480a281ef12640a540f381e60854129915281d744bc0759166806f03e401b80f704823b6207cd1672292092476640f7847200da079d12f01df448c11c913a813302641c340eb842e452206ec10500160bf49438aac819b01ac7159332818712e4048c019032e030c048840b01ba03340e782fd028a19143239102819b006430f80cd01d6190c32290dc81d70064873864722c5033600580cd00320bf45dd82570289037604884070816065c00c80df0016111417e865b0251024606181ad032e02440058387020a002c06e864702de3f0206ec00b032e04e2014c0290ad21e3403e409181ba024406181970032002c082865b05fa10141ff80eb1f3a43c487e80270ace) (ReplayFast.packedGroup 6 0x15c44914053a292006486f800300ce085c8b3902f20e615bc8838085256e00e48558f2f036607ac46e804981b23d92010c08f00320e94126840b0006005410a902f256e435485290710366036401040298162016c2ba8ed5229e015c029916f0052012c024405580b6012c0038b57116a3892014c01921ca3b54014800680a7194c0f082a702f2466a028c119055901260de81e0805f087c001840307fa006406f802e807f1114519817119f610cc8b44035885e04f40e4402fa2be44dc8b690e5012a3cd200ad0ff042a43ea001c00301be000c00a806b000e0064034800503160332010c0192246452486a8f6301763c9a00ac0210006000401780f92246037c06c800b1e4e3d8c87f8059010e00c400c90d5000e00cc17e8015051238547db803520e215dc66b85d1214a161c113808c806b021c018816703d60c143c588b8805f001c0198021000603ac06f80d9005e194c038803f19ae047401a8f2f036241ca01fc0070066165401f85770ba100fe0388019043200d47b290ab20e6437c3f0912e806b08540449064805f008400380eb0066174a010c02f0007001c03480030b5200dc01a80211d9a32841298ebd007e062c031934101cd00fe65085a9009200da010c0330b5201a413f820b225e386c01f8020809300cc034803f815612e201ac0030b52167c01b4003800e01940018ed9006a3b34003803f1d8a32840348126807f0f0c8f7819a807b15d401e4035800e00cc0018ed90ba600d401f4003800e000c8b3804925663d32024c0070066080470d80488007001c001803b040200cc12f8def009301a40c58054807f194c119403b8076001a01ec0330196174c05785b2807747bc01ac0330ba605e4329906f2639000e12f80f3000600863a382088007001c01984b91c7600dc03480aa8003406400180012012030c80f40038042000480480032046082c11c8e75202200fc80f4003804200040019008804300048048021006a15d401d90110482407c9168e74807700d42cc8001201215d4076901e806b008400090092046082c11c8e75007a4042010c0012012030c0ea400f80ba045a000c00f000205e401a83a51a82097c086901f1cea166401992890262174a007c00102f2109401a83a51a82350c0078e75005600ec1ff90110b2a0684119841b019615c42ec802102e6198481490270b1e15ac68992ad055d00ee0ea8000801f000400780358002012401d803480930e9409f403b817e408a01ac001007600e4811856300a635046a18425053620048dd82af006a02f47bb403b80a6408c73a803b0056109490993530535000601d80191fea000400380df1de2012420180952045012601d8001049900ee00080191fea39d4015825f074a00ec475910f247e3f8468c856f037e3bc406a8f45020e0142001c0010342064c6718575009206f2000c001000639d4105825f204647bc80440038002034c01f900900a603140728d4b1fea3f8400180df1de1000e21781eb0562000c40040d3a022043411c8ce320450006061900901ae102c2009023202202fc000842f1de200647fa846101a63d1206bc0c32012035c1ff902301b602fe32480be81b739d401580191fea071416288070eca0cc422a8f4481af030c01980bf056639d480482611dce4092062c0c5017d012602488ea818b06843208647204a15c40cf859502161732061c0c307f2101c20284251cea404402b80c48187101c73a80c31eee009c1fc9011080a408c2c59019109e3f840e18d46818740641fc9011080a408c02480c3084a0fe48088057080a0316811858b022e4062061c84f07823f842bd8d090c86409205fc0191fe902d60dd81ad03b502a629b897e812f3f9c09b8f8a809b013495c4079812e0cec4c680a9130d01de03b8987132202a41ac8211016a01e4336818f12f5027604b809c815b264406d81528143040c05040a98d4e3df2050c00b12fe263c054898501420d6469740a98c562642050c98d012f00cc009800680ef03ec0e58b78808b017c0224065806612e200fc2e3003d017e5258ac11a5e2932022ca111436285c26c897e807b01ac8ee401d883605e40ea8033007a05240a381350bc24c741198045003a14fc05f403d83aa00cc032805f014202a47738077046215ec97d92cf02ae025c01e80e10472032c73f80af073a16cc32780ad072209aa054c05f014707a40bc958a8143017c0f481d500ca05e400c80a1263a08cc0698405074102860ea805f003200cc0328ee700ee101c1d0407783d205e48e680d30565017e00c81d500ca106c02f800d00ee037c05080a902a901de09f83f903e5017e019853f00ca106c0d081790fc64c7409f823107f2035c02f852701450196078807701ea019404fc14702490196078809f00ee477407a8ca5083605e40328ccf0fc6001c31a83b302c501960788077013e47742d380c501ba019407a8ca5083605e41fc80fd092a030a04fc0f102f203142d380dd239a058407885a7018a037403280f502020034457809e820305e48e680f100ee1f8a07ec1d704ba41240e2894e81bb075483683bd0ae208ca062c0f10b4e05e406e80c50aea03b40f040c581ba03d407882330ec6096c06280ca81db00cc83140c5846615c40bc91cd01e232942d380770c5e1f8c2e780c508e6209a06ec06501ea03b40bc80f100ee))) (q (ReplayFast.packedGroup 6 0x2b041c0898711ce293a00bc0050c1a003c004c02d002e00cc0044017805a03ec00b8e3702a2263424180fb02a202b200bc48302a205d409787890001003e0a8800f002e00b44c2800702b5005e007815100622612007c151130a003c1ab80031476290c0d681dd041e2912007c151130a0cec00180050bc228ec45d87d30faa460c8c38725097e0c346a94005801600744cd8025002e00cc0058003035a0e1c00a8425003205ac20283ff1ea21114002809901aa433475290d51eba00ac0074035801605444c28a0f147600c66538a42802f005c01a8031147500d60058017141e009451f8151130a001c09d815a802f005c018c17900064c7406a8d92805f000c1078a5c804f38bc01680fa802f005c0128151004e262c0a9813b001300240ad4027802e000c11983b3076a009409d815b044a00bc01381151492239c5c3402f802e000c11983b3076a00940058151044a009c28794af0f06460c40b87d3170e0e1c524846d0a02029a013ca5d000e293a00bc00304660ecc0bc800b02a200644bf81a1263a03546c9869701520f4c8e2809f0fc6005c50d40258466006432d800307f6028a00bc17902be0e22008c61b0e2a032427540098032095432081e702a2002400389830bda438c081861a800f1434003400982a2095419c8483003200246b6920d1f2a03fc8608e3f01c625ec4c788fb03ba007405b400984aa0064004801510bd002612a80191b3e368402080ca800f045404d4005800a005476640058012001403d914900320044058805b03ca15d40a880250576404c18082d305b60b342698d6d037a064c00b9599115a001a00bc4df002e0152003c007214d009603d8011000a404c0a88003025e4a1405a8e24802305440088009000a00948a4400780ae001c0014025800610140d6805700f60064000912f256e04bc01590ab0d9a0aec0034011800606b400480052292015c03d80190566054400090df22ce04bc00881c505760b5c79790ab004a001a008c003028206b40994009800a01ec8a480110566016c0008003035a05446b6812f241a0aec0178057000636ec7ce90f1004e01fc3af875d2376462c95c909300e625cc83980090ade03fc15f402f80f6006470b80731b7625cc0274011800a01ec00c80111c2e3fe46dd90bf009e07140258a7922050046001802f220210140089102805f00bc0199100805f002c00c8003005e440420282de805f000c10981ad22010046001807b22921904684907316ae02e4ab54005800a441a004c02b003242fc03d800320e6013c03e856f26990016002801921bd001e95892b8800b01ec00c8007037e41cc0088031006600bc004804b01a2010c00282b300160bec17e82a10d9a08dca9c402f806200cc00381bf20e606e40e28109026e002c17d95ef00f612dc0178fbb12e633c477f806f006e0b441014031800e06fc839810900f600d2003c0072b32009c0184035816248fcaad4031abde3f02003c0032292015c03f875d243600d403d8031000e457405890a70dee0b6400582fa800f000c8a4805700fe1d740188137243600d43af8795001600e4003810480733e2c9898fbe806b12142c782ac8063486c8c5859300a1001e001828905520a9483981a502fe15bc2b69163080a44aa001c015000e00d40018031038d00de00a80e680074a1c0014035802a0804018c0310076005401b4031800e04ac001402f812e3a32010c0b31431003e00782c90a6a031a00ac015000e00c400a915f002a45b400a80070106054406c802f241a042401080df0016006401c821f07fa00d431580130142114c8e281a9143638bc71b814300be312a01ac0350c92141400c845303aa064c01f82a70c36466c2be80c0806b001c00c8f11006a433201ccf9700c211841fe8fb68043036401c80211ed100e600a80070063100c12640218032005406c8f6501be001c2d4803907fa087a00ac0310092008402e8015081600c48b3858b080e44bc70d80830102037c02c8f2e8063037c0298021002a101c0d6840b010200640a880d9025a00e4074805d007a44ec79b8031085e021c007804d0591014e06c805280a30144986403f8032196c0b58a3300c610bc01f913a80c73c7c2168f3880c33ec47e680951dc9014e010800100c20054203840b0106020400c80df000a014c8b3912f1eca3cbc2c5805980b210cc8b480630fe60a8a031d1670032437c3cb875119da388c85590730afa168466a4059810e00c42b1801921be0abc3f287e90ed21d445a080931c46079c8b493ef20e5014e0308019007200f489d8f37006210bc04381f5001e0b24087804d8a7a053201ec0190b161184540800e80733da47ae8ee1012a3d82010c0150802101c2058019229243548919153012a037c7934015807a000c07b8015074a014c10a80f900720084793403d85d2000a00ac053000603dc00a807501dd0056001806700d20054273803d19c5005600180f700a6005406c803322463d8402e804d05621ffc90d85d3013a120c24d83cd0b1e44fa026c6410ba50056001805301ee109467180150066000c07b842519c6448c25c8483205e419400c90cd00ce021495b909f02a206cc02682bb2509014e0298075225d014e00180f72292006486f803300a6085c8b3902f20e6037c79780492292085c8b383a503d610cc06780712156) (q (ReplayFast.packedGroup 5 0x1400d800700da006400e8a390a3a26b200ec00f000d006600d800703f601b40078a62800f005c0048019003a001cac1815b230600b43e989591355007600c801b0066040c526401b8022006400b801b001200742da815b005a297c53194550022293200ec01b0fa61f643ab801d0046007c0078a608047000c0d681bb0012298c0f28cde803f006c011802d003d008e002800f1471007e00b815b04aa21f400d85ed002e00249fb864b0b5a26b200ec0090fa6460c43e801b02a24fdc0fc401b802e0024008800d00362934ac191830fa6009200dc0110033005c002815100321f4c3ea9183230e34cc14740199176002200bc0090016000c50a8357002e29641c381ad0032077452d8d2f147d0066001800b002e0e1c0d68a1500120d5c01740178016285400c89ef0036297400b81fb14b608ac51f40178016285400c89ef066e005a00dc01913de002c50a800900da29242798a3e803300640058a15006600241ab806d005d00660058a15030a296c19d8017801238dc524401580160544036823b003e04bc0004011800606b41e780150051003e004800f000500360ca800502a20a9c016810b02ca00340978011045e17640ce4011802a002c08282f71559003600a800303ba07c401682a7032a00141b98047031a02440ba857b0566115401b844d0022006c00680a48013054400e898b002e056c005897f0012095400c90e48013005c0ad800b02a225fc00e898b04aa00144c185ed130a13d40018019006606b44c6898708da038c1c290eb131e1f540bb80091016150c23e819d12f50076005815112fe2614001862b002602844c681ad00ed005e005815112fe2614001802d131e005c4c5862b014200c44c8401782a200b44c7800b12fe2de400289831a9221ec3ee895912e9003e1b2811e800b0014005801d133500160158005001e181c00180130c56178401c8035002e19cc01d8022802f005c526403b9b0a19cc4378a9d149500e605a800280570014001800f0c56181c0a8802b014226144c8898f006306b403c402b800a1784001800f0c56004c303860b01f6002c0a883570056297c5218a6309b2047c022402b99664882007c00f02a2262c1ab800b000628fc018838714b206b46978a5b005600ba018c00f02a2262c1ab80050bc205e4001803303de2974018811f149100c6ac184f30f0227bc8c381851b0a296a015c0050c0e002c00181f703ba06b41c34025870a093c328401782a2297c4c784d914c5003e00b800f000a178400e8151135625d431c8d84804705444c6401782f2000c00b80050c1a0544045802502ea04bc0118000804b00b400b80fb02a2) (ReplayFast.packedGroup 3 0x5000218ac0048007000638dca2a80268007001c000862b000628ec0078a44800700140048357000600043158d2f0016298c08d8a4e8017001400480010c820444004800506ae000c00080130c56002c0a8811f008a27ac3148112800f000c00080130c562984003800f1495001e2ac8008800b000c00080130c5600240058a1b142e51540078a108003002c003800902a2000c0008a1b06ca047c05491c48003001c00a80050016283400b800902a2004450880a9001a143450c84f90bd2283c01080010e3e04bc43793171026237a003c0170012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36277 : (runProg 6 (evenMask 217) (s36277,get4 s36277 0) p36277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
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
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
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
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h64 h72 h76 h78 h80 h84 h103 h104 h106 h119 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s36277 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,(R Z7354 u104 104),(R u1 Z3 1)⟩,⟨Z1125,(R (R Z5133 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1853,Z5720,Z1853,Z1853⟩,⟨Z2771,Z6584,Z2771,Z2771⟩⟩,⟨⟨(R u72 Z174 72),Z3882,Z7555,(R u72 Z174 72)⟩,⟨(R u93 Z1292 93),Z5220,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2162 u44 44),Z5990,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2968,Z6801,Z2968,Z2968⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4266 u84 84),(R (R (R Z7705 u28 28) u44 44) u104 104),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1469 29),(R Z5369 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2381 u78 78) u106 106),(R (R Z6168 u64 64) u128 128),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3098,Z6957,Z3098,Z3098⟩⟩,⟨⟨Z908,(R (R Z5063 u14 14) u78 78),Z908,Z908⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5526,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2557 113),Z6430,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3462,(R Z7208 u44 44),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,Z7383,(R u65 Z34 65)⟩,⟨Z1148,(R (R Z5151 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5760,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u119 Z2815 119),(R Z6632 u44 44),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4138 u14 14) u78 78),(R Z7598 u44 44),(R u72 Z289 72)⟩,⟨Z1344,Z5253,Z1344,Z1344⟩,⟨Z2236,(R (R Z6026 u64 64) u128 128),Z2236,Z2236⟩,⟨Z3002,Z6823,Z3002,Z3002⟩⟩,⟨⟨Z554,Z4326,Z7739,Z554⟩,⟨(R u93 Z1490 93),(R (R Z5401 u84 84) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2424 109),Z6216,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3180 u64 64),(R Z7001 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z960,(R (R (R (R Z5081 u14 14) u78 78) u84 84) u106 106),Z960,Z960⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5570 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z6468 u44 44),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3512,(R Z7242 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,Z7503,(R u65 Z66 65)⟩,⟨Z1195,(R (R (R Z5175 u14 14) u78 78) u106 106),Z1195,Z1195⟩,⟨(R Z1971 u104 104),Z5813,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2840,Z6680,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4166 u14 14) u78 78),(R (R Z7636 u28 28) u44 44),(R u72 Z334 72)⟩,⟨(R Z1381 u28 28),Z5302,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2298 45),Z6068,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3032,(R Z6849 u44 44),Z3032,Z3032⟩⟩,⟨⟨Z618,Z4418,(R (R Z7769 u44 44) u104 104),Z618⟩,⟨(R u29 Z1509 29),(R Z5436 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),(R (R Z6290 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,Z7054,Z3317,Z3317⟩⟩,⟨⟨Z1002,(R (R Z5098 u14 14) u78 78),Z1002,Z1002⟩,⟨(R Z1763 u106 106),Z5619,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2662,(R Z6510 u28 28),Z2662,Z2662⟩,⟨Z3572,(R (R (R Z7271 u64 64) u104 104) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3859,Z7528,(R u1 Z103 1)⟩,⟨(R u72 Z1230 72),(R (R Z5191 u14 14) u78 78),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R Z2051 u39 39),Z5872,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u113 Z2927 113),Z6754,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z391 72),(R (R Z4188 u14 14) u78 78),(R Z7667 u44 44),(R u72 Z391 72)⟩,⟨Z1407,(R Z5329 u84 84),Z1407,Z1407⟩,⟨(R u109 Z2322 109),Z6114,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3051,(R (R Z6900 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4565,(R Z7803 u104 104),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1567 29),Z5480,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2524 49),Z6394,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R (R Z7136 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5115 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,Z5671,Z1819,Z1819⟩,⟨Z2734,Z6548,Z2734,Z2734⟩,⟨Z3632,(R (R Z7319 u64 64) u128 128),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R (R Z7361 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1133,(R (R Z5137 u14 14) u78 78),Z1133,Z1133⟩,⟨Z1860,Z5738,Z1860,Z1860⟩,⟨Z2775,(R (R Z6600 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z226 65),Z3886,(R Z7571 u44 44),(R u65 Z226 65)⟩,⟨Z1307,Z5226,Z1307,Z1307⟩,⟨(R Z2211 u44 44),Z5996,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2979,(R Z6807 u28 28),Z2979,Z2979⟩⟩,⟨⟨Z512,(R Z4277 u84 84),(R (R Z7712 u28 28) u44 44),Z512⟩,⟨(R u29 Z1473 29),(R Z5376 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),Z6186,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3103 u128 128),(R Z6971 u28 28),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z929,(R (R Z5068 u14 14) u78 78),Z929,Z929⟩,⟨(R u80 Z1638 80),Z5533,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2577 49),Z6442,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3467,(R Z7216 u28 28),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R (R Z7397 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1160,(R (R Z5155 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1928,Z5785,Z1928,Z1928⟩,⟨(R u119 (R u103 Z2819 103) 119),(R (R (R Z6650 u44 44) u64 64) u128 128),(R u119 (R u103 Z2819 103) 119),(R u119 (R u103 Z2819 103) 119)⟩⟩,⟨⟨Z314,(R (R Z4146 u14 14) u78 78),(R Z7606 u104 104),Z314⟩,⟨Z1349,Z5273,Z1349,Z1349⟩,⟨Z2240,Z6034,Z2240,Z2240⟩,⟨Z3006,(R (R Z6831 u28 28) u104 104),Z3006,Z3006⟩⟩,⟨⟨Z558,Z4354,(R Z7743 u104 104),Z558⟩,⟨(R u93 Z1494 93),(R Z5407 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6238,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3201,(R (R Z7009 u44 44) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z5085 u14 14) u78 78) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1730,Z5579,Z1730,Z1730⟩,⟨Z2628,Z6476,Z2628,Z2628⟩,⟨Z3531,Z7248,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R (R Z7511 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1205,(R (R Z5179 u14 14) u78 78),Z1205,Z1205⟩,⟨Z1975,(R Z5840 u106 106),Z1975,Z1975⟩,⟨Z2859,(R (R Z6710 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4170 u14 14) u78 78),(R Z7644 u104 104),(R u103 Z342 103)⟩,⟨(R Z1385 u28 28),Z5307,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2304 45),(R Z6076 u44 44),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3037,(R Z6857 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4454,(R (R (R Z7775 u64 64) u104 104) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5448,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z6354,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3321,Z7083,Z3321,Z3321⟩⟩,⟨⟨(R Z1013 u28 28),(R (R Z5102 u14 14) u78 78),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R Z1788 u39 39),Z5638,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2671,(R (R (R Z6530 u28 28) u64 64) u128 128),Z2671,Z2671⟩,⟨Z3589,(R (R (R Z7277 u44 44) u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,Z7533,(R u65 Z117 65)⟩,⟨(R u72 Z1237 72),(R Z5197 u84 84),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5956,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u113 Z2939 113),Z6758,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z406,Z4200,(R (R Z7677 u64 64) u128 128),Z406⟩,⟨Z1411,(R Z5343 u84 84),Z1411,Z1411⟩,⟨(R u109 Z2326 109),(R Z6126 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),Z6919,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4651 u106 106),(R (R (R Z7811 u64 64) u104 104) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z5498,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),Z6404,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3375,(R (R Z7162 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z1096,(R (R (R Z5120 u14 14) u78 78) u106 106),Z1096,Z1096⟩,⟨Z1825,Z5678,Z1825,Z1825⟩,⟨Z2748,Z6560,Z2748,Z2748⟩,⟨Z3641,Z7330,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R (R Z7369 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1139,(R (R Z5142 u14 14) u78 78),Z1139,Z1139⟩,⟨(R Z1867 u104 104),Z5743,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2779,(R Z6610 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R (R Z4126 u14 14) u78 78) u84 84),(R (R Z7577 u64 64) u128 128),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1328 u28 28),Z5231,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2217,(R Z6002 u44 44),Z2217,Z2217⟩,⟨Z2990,Z6812,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z517 12),(R Z4294 u84 84),(R Z7718 u28 28),(R u12 Z517 12)⟩,⟨(R u29 Z1477 29),(R (R Z5383 u84 84) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),Z6196,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6981 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5072 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u80 Z1649 80),Z5540,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2590 49),(R Z6450 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3493,Z7228,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,Z7492,(R u1 Z42 1)⟩,⟨(R Z1172 u55 55),(R (R Z5160 u14 14) u78 78),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1940,(R Z5797 u106 106),Z1940,Z1940⟩,⟨(R u119 (R u103 Z2827 103) 119),Z6656,(R u119 (R u103 Z2827 103) 119),(R u119 (R u103 Z2827 103) 119)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z4151 u14 14) u78 78),Z7618,(R (R Z324 u8 8) u39 39)⟩,⟨Z1355,Z5280,Z1355,Z1355⟩,⟨Z2276,Z6050,Z2276,Z2276⟩,⟨Z3016,(R (R (R Z6838 u28 28) u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨(R Z562 u76 76),Z4370,(R Z7748 u44 44),(R Z562 u76 76)⟩,⟨(R u93 Z1498 93),(R Z5412 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2474 80),(R Z6250 u28 28),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3208 u128 128),(R Z7016 u44 44),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z988,(R (R Z5089 u14 14) u78 78),Z988,Z988⟩,⟨Z1737,Z5586,Z1737,Z1737⟩,⟨Z2648,(R (R Z6490 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3547,(R (R Z7256 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3826,(R Z7516 u28 28),(R u1 Z89 1)⟩,⟨Z1212,(R (R Z5183 u14 14) u78 78),Z1212,Z1212⟩,⟨(R u119 (R u103 Z2019 103) 119),Z5856,(R u119 (R u103 Z2019 103) 119),(R u119 (R u103 Z2019 103) 119)⟩,⟨(R Z2866 u64 64),(R Z6720 u28 28),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4175 u14 14) u78 78),(R Z7653 u44 44),(R u103 Z346 103)⟩,⟨Z1391,Z5312,Z1391,Z1391⟩,⟨(R u109 Z2314 109),Z6084,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,(R Z6864 u44 44),Z3043,Z3043⟩⟩,⟨⟨(R Z747 u16 16),Z4492,Z7785,(R Z747 u16 16)⟩,⟨Z1553,Z5459,Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z6364,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3328,(R Z7088 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5106 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1797 103),Z5657,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2678 u84 84),Z6534,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3613,Z7307,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R (R Z7538 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u72 Z1247 72),(R Z5205 u84 84),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u109 Z2122 109),Z5976,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2953,(R Z6772 u44 44),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z441 65),Z4232,(R (R Z7689 u28 28) u104 104),(R u65 Z441 65)⟩,⟨Z1446,(R Z5350 u84 84),Z1446,Z1446⟩,⟨(R u45 Z2331 45),(R Z6138 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3081,(R (R Z6931 u64 64) u128 128),Z3081,Z3081⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4692,(R (R (R Z7831 u44 44) u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),Z5502,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2549 113),Z6414,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3388,Z7176,Z3388,Z3388⟩⟩,⟨⟨Z1114,(R (R Z5124 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1834,Z5699,Z1834,Z1834⟩,⟨Z2754,(R (R Z6568 u64 64) u128 128),Z2754,Z2754⟩,⟨Z3649,Z7337,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R (R (R Z7376 u64 64) u104 104) u128 128),(R u65 Z27 65)⟩,⟨Z1144,(R (R Z5146 u14 14) u78 78),Z1144,Z1144⟩,⟨(R u45 Z1879 45),Z5748,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2783,(R Z6622 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4132 u14 14) u78 78),(R Z7583 u28 28),(R u72 Z276 72)⟩,⟨Z1335,Z5242,Z1335,Z1335⟩,⟨Z2224,Z6010,Z2224,Z2224⟩,⟨(R Z2996 u106 106),(R Z6818 u28 28),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u12 Z522 12),Z4314,(R (R (R Z7732 u28 28) u64 64) u128 128),(R u12 Z522 12)⟩,⟨(R u93 Z1486 93),(R Z5388 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2420 109),(R Z6206 u44 44),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6987 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z943,(R (R (R Z5076 u14 14) u78 78) u84 84),Z943,Z943⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5557,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2604 113),Z6458,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3500,(R Z7238 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,Z7498,(R u65 Z62 65)⟩,⟨(R u119 Z1187 119),(R (R Z5164 u14 14) u78 78),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1957,Z5807,Z1957,Z1957⟩,⟨(R u119 Z2831 119),Z6668,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4156 u14 14) u78 78),(R (R Z7632 u64 64) u128 128),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1359,(R Z5294 u106 106),Z1359,Z1359⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6058 u28 28),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3028,Z6842,Z3028,Z3028⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4384,Z7757,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1502 29),Z5419,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2495 49),(R Z6262 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3234 u64 64),(R (R Z7030 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z995,(R (R Z5093 u14 14) u78 78),Z995,Z995⟩,⟨(R Z1759 u106 106),Z5603,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2653,(R Z6498 u28 28),Z2653,Z2653⟩,⟨Z3566,(R (R Z7265 u44 44) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3847,Z7522,(R u1 Z99 1)⟩,⟨(R Z1224 u8 8),(R (R Z5187 u14 14) u78 78),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2041,Z5864,Z2041,Z2041⟩,⟨Z2879,(R (R Z6730 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4183 u14 14) u78 78),(R Z7661 u104 104),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1395,(R (R Z5320 u84 84) u106 106),Z1395,Z1395⟩,⟨(R u109 Z2318 109),Z6096,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3047,(R (R Z6873 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u80 Z757 80),Z4534,(R (R Z7798 u44 44) u104 104),(R u80 Z757 80)⟩,⟨(R u29 Z1557 29),(R Z5474 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2519 113),Z6378,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3339,(R (R Z7094 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z5111 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1809 103),Z5663,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z6541 u44 44),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3617,Z7311,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z139,Z3878,(R Z7549 u44 44),Z139⟩,⟨Z1278,Z5211,Z1278,Z1278⟩,⟨(R Z2157 u44 44),Z5984,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2963,(R Z6795 u28 28),Z2963,Z2963⟩⟩,⟨⟨Z459,(R Z4254 u84 84),(R Z7695 u28 28),Z459⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5358 u84 84),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u45 Z2337 45),Z6148,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3088,Z6949,Z3088,Z3088⟩⟩,⟨⟨Z894,(R (R Z5059 u14 14) u78 78),(R (R Z7848 u64 64) u128 128),Z894⟩,⟨(R u93 Z1595 93),Z5508,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2553 113),(R Z6422 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3434,Z7203,Z3434,Z3434⟩⟩,⟨⟨Z1119,(R (R Z5128 u14 14) u78 78),Z1119,Z1119⟩,⟨Z1846,Z5704,Z1846,Z1846⟩,⟨Z2764,(R Z6574 u44 44),Z2764,Z2764⟩,⟨Z3660,(R (R Z7345 u28 28) u104 104),Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R Z7355 u44 44),(R u1 Z4 1)⟩,⟨Z1127,(R (R Z5134 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1854,Z5722,Z1854,Z1854⟩,⟨Z2772,Z6592,Z2772,Z2772⟩⟩,⟨⟨(R u72 Z180 72),Z3883,(R (R Z7556 u64 64) u128 128),(R u72 Z180 72)⟩,⟨(R u93 Z1293 93),Z5221,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,Z5992,Z2189,Z2189⟩,⟨Z2970,Z6803,Z2970,Z2970⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4273 u84 84),(R (R Z7706 u28 28) u104 104),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1470 29),(R Z5370 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2382,Z6178,Z2382,Z2382⟩,⟨(R Z3099 u128 128),(R (R Z6958 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z926,(R (R Z5064 u14 14) u78 78),Z926,Z926⟩,⟨(R (R Z1630 u16 16) u64 64),Z5527,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),Z6432,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3463,Z7209,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3739,(R (R Z7387 u64 64) u128 128),Z35⟩,⟨Z1149,(R (R Z5152 u14 14) u78 78),Z1149,Z1149⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5768 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u119 (R u103 Z2816 103) 119),(R Z6634 u44 44),(R u119 (R u103 Z2816 103) 119),(R u119 (R u103 Z2816 103) 119)⟩⟩,⟨⟨Z292,(R (R Z4139 u14 14) u78 78),Z7599,Z292⟩,⟨Z1345,Z5262,Z1345,Z1345⟩,⟨Z2237,(R (R Z6028 u64 64) u128 128),Z2237,Z2237⟩,⟨Z3003,Z6826,Z3003,Z3003⟩⟩,⟨⟨Z555,Z4334,(R (R Z7740 u64 64) u128 128),Z555⟩,⟨(R u93 Z1491 93),(R Z5403 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,Z6222,Z2435,Z2435⟩,⟨(R Z3181 u64 64),(R Z7002 u44 44),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z962,(R (R (R Z5082 u14 14) u78 78) u84 84),Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5572,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),Z6470,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3514,(R Z7243 u28 28),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,(R Z7505 u44 44),(R u65 Z67 65)⟩,⟨Z1201,(R (R (R Z5176 u14 14) u78 78) u106 106),Z1201,Z1201⟩,⟨(R Z1972 u104 104),Z5815,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2852,(R (R Z6686 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R (R Z4167 u14 14) u78 78),(R Z7637 u28 28),(R u103 (R u72 Z335 72) 103)⟩,⟨(R Z1382 u28 28),Z5303,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2300 45),(R Z6070 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3033,Z6850,Z3033,Z3033⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4422,(R Z7770 u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z5441,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,(R Z7061 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z1005,(R (R Z5099 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1765,Z5620,Z1765,Z1765⟩,⟨Z2665,(R Z6512 u28 28),Z2665,Z2665⟩,⟨Z3574,(R Z7272 u44 44),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,Z7529,(R u1 Z104 1)⟩,⟨Z1231,(R (R Z5192 u14 14) u78 78),Z1231,Z1231⟩,⟨(R (R Z2052 u8 8) u39 39),Z5907,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u113 Z2928 113),Z6755,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z4190 u84 84),(R Z7668 u44 44),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1408,(R Z5330 u84 84),Z1408,Z1408⟩,⟨(R u109 Z2323 109),Z6118,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3052,Z6911,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4588,(R Z7805 u104 104),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1568 29),(R Z5490 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2525 49),(R (R Z6398 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3357,(R (R Z7144 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5116 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,Z5674,Z1821,Z1821⟩,⟨Z2736,Z6550,Z2736,Z2736⟩,⟨Z3633,Z7320,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R Z7362 u104 104),(R u65 Z20 65)⟩,⟨Z1134,(R (R Z5138 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1864,Z5739,Z1864,Z1864⟩,⟨Z2776,(R (R Z6602 u44 44) u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4122 u14 14) u78 78),Z7572,(R u65 Z232 65)⟩,⟨Z1316,(R Z5228 u106 106),Z1316,Z1316⟩,⟨(R Z2212 u44 44),(R Z5998 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2983,Z6809,Z2983,Z2983⟩⟩,⟨⟨(R u12 Z513 12),(R Z4280 u84 84),(R (R Z7713 u28 28) u44 44),(R u12 Z513 12)⟩,⟨(R u29 Z1474 29),(R Z5379 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2394 45),(R Z6189 u28 28),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3104 u128 128),Z6973,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5069 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u80 Z1640 80),(R Z5535 u106 106),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2578 49),Z6444,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3488,(R Z7219 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,Z7489,(R u1 Z39 1)⟩,⟨Z1165,(R (R Z5156 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1930,Z5786,Z1930,Z1930⟩,⟨(R u119 (R u103 Z2821 103) 119),(R (R (R Z6651 u44 44) u64 64) u128 128),(R u119 (R u103 Z2821 103) 119),(R u119 (R u103 Z2821 103) 119)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4147 u14 14) u78 78),(R (R (R Z7611 u64 64) u104 104) u128 128),(R Z321 u8 8)⟩,⟨Z1350,Z5274,Z1350,Z1350⟩,⟨Z2241,Z6036,Z2241,Z2241⟩,⟨Z3009,(R (R Z6832 u28 28) u44 44),Z3009,Z3009⟩⟩,⟨⟨(R Z559 u76 76),Z4358,(R Z7745 u104 104),(R Z559 u76 76)⟩,⟨(R u93 Z1495 93),(R Z5408 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6242,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R Z3205 u128 128),(R Z7010 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R Z5086 u14 14) u78 78) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1734,Z5580,Z1734,Z1734⟩,⟨Z2645,Z6482,Z2645,Z2645⟩,⟨Z3536,(R Z7249 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3801,(R Z7512 u28 28),(R u65 Z71 65)⟩,⟨Z1206,(R (R Z5180 u14 14) u78 78),Z1206,Z1206⟩,⟨(R Z1976 u104 104),(R Z5842 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2862 u55 55) u64 64),(R (R Z6712 u64 64) u128 128),(R (R Z2862 u55 55) u64 64),(R (R Z2862 u55 55) u64 64)⟩⟩,⟨⟨Z343,(R (R Z4171 u14 14) u78 78),(R Z7645 u44 44),Z343⟩,⟨Z1388,Z5308,Z1388,Z1388⟩,⟨(R u45 Z2305 45),Z6078,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3038,(R Z6858 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z724,Z4458,(R Z7776 u44 44),Z724⟩,⟨(R u93 Z1533 93),Z5449,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),Z6356,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,(R Z7084 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z1014 u28 28),(R (R Z5103 u14 14) u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1789,Z5643,Z1789,Z1789⟩,⟨Z2675,(R (R (R Z6531 u28 28) u64 64) u128 128),Z2675,Z2675⟩,⟨Z3591,Z7278,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,Z7534,(R u65 Z118 65)⟩,⟨(R u72 Z1241 72),(R Z5198 u84 84),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2056 u8 8),Z5958,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2942,Z6759,Z2942,Z2942⟩⟩,⟨⟨(R u1 Z408 1),Z4202,(R (R Z7681 u64 64) u128 128),(R u1 Z408 1)⟩,⟨Z1412,(R (R Z5345 u84 84) u106 106),Z1412,Z1412⟩,⟨(R u109 Z2328 109),Z6130,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3076 u28 28) u44 44),(R Z6921 u28 28),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4662 u106 106),(R Z7818 u44 44),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),Z5499,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2530 49),(R Z6406 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3382,(R (R Z7171 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z1107,(R (R Z5121 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1828,Z5679,Z1828,Z1828⟩,⟨Z2749,Z6562,Z2749,Z2749⟩,⟨Z3642,(R (R Z7331 u64 64) u128 128),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R (R Z7370 u44 44) u104 104),(R u65 Z24 65)⟩,⟨Z1140,(R (R Z5143 u14 14) u78 78),Z1140,Z1140⟩,⟨(R Z1869 u104 104),Z5744,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2780,(R Z6612 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4127 u14 14) u78 78) u84 84),(R (R Z7580 u28 28) u104 104),(R Z270 u8 8)⟩,⟨(R Z1329 u28 28),Z5233,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2218,(R Z6004 u44 44),Z2218,Z2218⟩,⟨(R Z2993 u106 106),Z6813,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4302 u84 84),(R (R (R Z7722 u28 28) u64 64) u128 128),(R u12 Z518 12)⟩,⟨(R u29 Z1483 29),(R Z5385 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6198,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6982 u28 28),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z934,(R (R (R Z5073 u14 14) u78 78) u84 84),Z934,Z934⟩,⟨(R Z1654 u128 128),(R Z5552 u106 106),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2591 49),(R Z6452 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3495,(R Z7230 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R Z7494 u44 44),(R u1 Z43 1)⟩,⟨(R Z1173 u55 55),(R (R Z5161 u14 14) u78 78),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1943,(R Z5800 u106 106),Z1943,Z1943⟩,⟨(R u119 Z2828 119),Z6662,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4152 u14 14) u78 78),(R (R Z7622 u64 64) u128 128),(R (R Z325 u8 8) u39 39)⟩,⟨Z1356,Z5281,Z1356,Z1356⟩,⟨Z2285,Z6052,Z2285,Z2285⟩,⟨Z3017,Z6839,Z3017,Z3017⟩⟩,⟨⟨(R Z563 u76 76),Z4374,(R Z7749 u44 44),(R Z563 u76 76)⟩,⟨(R u93 Z1499 93),(R Z5414 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6254,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3209,(R Z7017 u44 44),Z3209,Z3209⟩⟩,⟨⟨Z990,(R (R Z5090 u14 14) u78 78),Z990,Z990⟩,⟨Z1750,Z5587,Z1750,Z1750⟩,⟨Z2649,(R (R Z6492 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3559,(R Z7257 u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3827,(R Z7517 u28 28),(R u1 Z90 1)⟩,⟨Z1214,(R (R Z5184 u14 14) u78 78),Z1214,Z1214⟩,⟨(R u119 (R u103 Z2020 103) 119),Z5857,(R u119 (R u103 Z2020 103) 119),(R u119 (R u103 Z2020 103) 119)⟩,⟨(R u119 Z2867 119),Z6722,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4178 u14 14) u78 78),Z7655,(R u72 Z380 72)⟩,⟨Z1392,(R Z5313 u84 84),Z1392,Z1392⟩,⟨(R u109 Z2315 109),Z6090,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3044,(R Z6866 u44 44),Z3044,Z3044⟩⟩,⟨⟨(R Z748 u16 16),Z4502,(R (R Z7786 u64 64) u128 128),(R Z748 u16 16)⟩,⟨(R u29 Z1554 29),Z5460,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z6366,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3331,Z7089,Z3331,Z3331⟩⟩,⟨⟨(R u29 Z1050 29),(R (R (R Z5108 u14 14) u78 78) u106 106),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z1798 103),Z5658,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2679 u84 84),Z6536,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3614,Z7308,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R (R (R Z7545 u64 64) u104 104) u128 128),(R u65 Z128 65)⟩,⟨(R Z1249 u84 84),(R Z5206 u84 84),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u109 Z2128 109),Z5978,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2958,Z6774,Z2958,Z2958⟩⟩,⟨⟨(R u65 Z446 65),Z4240,(R (R Z7690 u28 28) u44 44),(R u65 Z446 65)⟩,⟨Z1452,(R Z5352 u84 84),Z1452,Z1452⟩,⟨(R u45 Z2332 45),(R Z6142 u44 44),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3082,Z6946,Z3082,Z3082⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4722,(R (R (R Z7832 u44 44) u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),Z5503,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2550 113),Z6416,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3390,(R Z7177 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z1116,(R (R Z5125 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1837,Z5700,Z1837,Z1837⟩,⟨Z2757,(R Z6570 u104 104),Z2757,Z2757⟩,⟨Z3651,Z7341,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3724,(R Z7377 u44 44),(R u65 Z28 65)⟩,⟨Z1145,(R (R Z5147 u14 14) u78 78),Z1145,Z1145⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5750,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2784,(R (R (R Z6626 u64 64) u104 104) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4134 u14 14) u78 78),(R (R (R Z7587 u28 28) u64 64) u128 128),(R u72 Z277 72)⟩,⟨Z1336,Z5247,Z1336,Z1336⟩,⟨Z2225,Z6012,Z2225,Z2225⟩,⟨(R Z2997 u106 106),Z6819,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z531,Z4316,(R Z7733 u104 104),Z531⟩,⟨(R u93 Z1487 93),(R Z5389 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),Z6210,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z6991 u28 28) u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z944,(R (R (R Z5077 u14 14) u78 78) u84 84),Z944,Z944⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5558,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),Z6460,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3501,(R Z7239 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R (R Z7500 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u119 Z1190 119),(R (R (R Z5172 u14 14) u78 78) u106 106),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1967,Z5808,Z1967,Z1967⟩,⟨(R u119 (R u103 Z2832 103) 119),(R (R Z6670 u64 64) u128 128),(R u119 (R u103 Z2832 103) 119),(R u119 (R u103 Z2832 103) 119)⟩⟩,⟨⟨(R u72 Z331 72),(R (R (R Z4162 u14 14) u78 78) u106 106),(R Z7633 u28 28),(R u72 Z331 72)⟩,⟨Z1360,(R Z5296 u106 106),Z1360,Z1360⟩,⟨(R Z2293 u76 76),(R Z6060 u28 28),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3029,Z6843,Z3029,Z3029⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4388,(R (R Z7758 u64 64) u128 128),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1504 29),Z5426,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2497 49),(R Z6266 u44 44),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R (R Z3235 u55 55) u64 64),Z7039,(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨Z996,(R (R (R Z5095 u14 14) u78 78) u106 106),Z996,Z996⟩,⟨(R Z1760 u106 106),Z5605,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2654,(R (R Z6502 u28 28) u104 104),Z2654,Z2654⟩,⟨Z3568,(R Z7266 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3848,(R Z7524 u44 44),(R u1 Z100 1)⟩,⟨(R Z1225 u8 8),(R (R Z5188 u14 14) u78 78),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2042,Z5867,Z2042,Z2042⟩,⟨(R (R Z2892 u104 104) u128 128),(R Z6741 u44 44),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u72 Z385 72),(R (R Z4184 u14 14) u78 78),(R Z7662 u104 104),(R u72 Z385 72)⟩,⟨Z1396,(R Z5322 u84 84),Z1396,Z1396⟩,⟨(R u109 Z2319 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3048,(R (R Z6877 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨(R u80 Z758 80),Z4538,(R (R Z7800 u44 44) u104 104),(R u80 Z758 80)⟩,⟨(R u29 Z1564 29),Z5475,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2521 113),Z6380,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3341,(R Z7107 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5112 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1810 103),Z5666,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2713 113),(R Z6542 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3618,(R Z7313 u44 44),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3879,(R Z7550 u44 44),Z141⟩,⟨(R u93 Z1281 93),Z5213,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2158 u44 44),(R Z5986 u28 28),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2964,Z6797,Z2964,Z2964⟩⟩,⟨⟨(R u12 Z462 12),(R Z4256 u84 84),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u12 Z462 12)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5359 u84 84),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2357 109),Z6150,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3092,Z6950,Z3092,Z3092⟩⟩,⟨⟨Z896,(R (R Z5060 u14 14) u78 78),Z896,Z896⟩,⟨Z1606,Z5516,Z1606,Z1606⟩,⟨(R u113 Z2554 113),(R Z6424 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3437,(R Z7204 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z1120,(R (R Z5129 u14 14) u78 78),Z1120,Z1120⟩,⟨Z1847,Z5711,Z1847,Z1847⟩,⟨Z2768,Z6578,Z2768,Z2768⟩,⟨Z3672,(R (R Z7346 u28 28) u44 44),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3694,Z7356,(R u1 Z8 1)⟩,⟨Z1128,(R (R Z5135 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1858,(R Z5735 u106 106),Z1858,Z1858⟩,⟨Z2773,(R (R Z6598 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3884,(R Z7567 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1299 93),Z5224,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2209,Z5993,Z2209,Z2209⟩,⟨Z2973,(R (R Z6805 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4274 u84 84),(R (R Z7707 u28 28) u104 104),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1471 29),(R Z5373 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2383 45),Z6182,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3100 u128 128),Z6959,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z927,(R (R (R Z5066 u14 14) u78 78) u106 106),Z927,Z927⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5530,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2574,Z6438,Z2574,Z2574⟩,⟨Z3464,(R (R Z7214 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,(R (R Z7391 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1151,(R (R Z5153 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1924,(R Z5770 u106 106),Z1924,Z1924⟩,⟨(R u119 Z2817 119),(R Z6636 u44 44),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4142 u14 14) u78 78),(R (R Z7604 u64 64) u128 128),(R Z298 u78 78)⟩,⟨Z1347,Z5263,Z1347,Z1347⟩,⟨Z2238,Z6030,Z2238,Z2238⟩,⟨Z3004,(R (R Z6828 u64 64) u128 128),Z3004,Z3004⟩⟩,⟨⟨Z556,Z4336,(R (R Z7741 u44 44) u104 104),Z556⟩,⟨(R u93 Z1492 93),(R Z5404 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6226,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3182 u64 64),Z7004,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z979,(R (R (R Z5083 u14 14) u78 78) u84 84),Z979,Z979⟩,⟨Z1712,Z5577,Z1712,Z1712⟩,⟨(R u113 Z2616 113),Z6472,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3527,(R Z7245 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,Z7506,(R u65 Z68 65)⟩,⟨Z1202,(R (R (R Z5177 u14 14) u78 78) u106 106),Z1202,Z1202⟩,⟨(R Z1973 u104 104),Z5816,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2853,(R (R Z6688 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R Z4168 u14 14) u78 78),(R Z7638 u28 28),(R u103 (R u72 Z336 72) 103)⟩,⟨(R Z1383 u28 28),Z5304,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2301 45),(R Z6072 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3034,(R (R Z6855 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4442 u106 106),(R Z7771 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),Z5443,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),Z6350,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,(R (R Z7067 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z1008,(R (R Z5100 u14 14) u78 78),Z1008,Z1008⟩,⟨Z1773,(R Z5635 u106 106),Z1773,Z1773⟩,⟨Z2666,(R Z6514 u28 28),Z2666,Z2666⟩,⟨Z3575,(R Z7273 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R (R Z7530 u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R u72 Z1235 72),(R Z5193 u84 84),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5950 u64 64) u128 128),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u113 Z2933 113),(R Z6756 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4194,(R (R (R Z7672 u44 44) u64 64) u128 128),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1409,(R Z5335 u84 84),Z1409,Z1409⟩,⟨(R u109 Z2324 109),Z6120,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3054,(R (R Z6916 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z4596 u106 106),(R Z7806 u104 104),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1569 29),Z5494,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2526 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3359,(R (R (R Z7151 u64 64) u104 104) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z1091,(R (R Z5117 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1822,Z5675,Z1822,Z1822⟩,⟨Z2737,Z6552,Z2737,Z2737⟩,⟨Z3635,(R Z7321 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R Z7363 u44 44),(R u65 Z21 65)⟩,⟨Z1136,(R (R Z5139 u14 14) u78 78),Z1136,Z1136⟩,⟨(R Z1865 u104 104),Z5740,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2777,(R Z6606 u104 104),Z2777,Z2777⟩⟩,⟨⟨Z244,(R (R Z4123 u14 14) u78 78),Z7575,Z244⟩,⟨Z1324,Z5229,Z1324,Z1324⟩,⟨(R Z2213 u44 44),(R Z6000 u104 104),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2985,(R Z6810 u104 104),Z2985,Z2985⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4287 u84 84) u106 106),(R (R Z7716 u28 28) u44 44),(R u12 Z515 12)⟩,⟨(R u29 Z1475 29),(R Z5380 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2395 45),(R Z6190 u28 28),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3105,(R Z6974 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5070 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u80 Z1644 80),Z5536,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2579 49),(R (R Z6446 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3489,(R Z7220 u44 44),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R Z7490 u28 28),(R u1 Z40 1)⟩,⟨(R Z1170 u55 55),(R (R (R Z5158 u14 14) u78 78) u106 106),(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨Z1936,Z5788,Z1936,Z1936⟩,⟨(R u119 Z2822 119),(R (R (R Z6652 u44 44) u64 64) u128 128),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4148 u14 14) u78 78),(R Z7612 u44 44),(R (R Z322 u8 8) u39 39)⟩,⟨Z1353,Z5276,Z1353,Z1353⟩,⟨Z2273,Z6038,Z2273,Z2273⟩,⟨Z3011,(R Z6833 u28 28),Z3011,Z3011⟩⟩,⟨⟨(R Z560 u76 76),Z4362,(R Z7746 u104 104),(R Z560 u76 76)⟩,⟨(R u93 Z1496 93),(R Z5409 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6244,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R Z3206 u128 128),(R Z7011 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z985 u84 84),(R (R (R Z5087 u14 14) u78 78) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1735,Z5581,Z1735,Z1735⟩,⟨Z2646,Z6484,Z2646,Z2646⟩,⟨Z3538,(R Z7250 u44 44),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z87,Z3811,(R Z7513 u28 28),Z87⟩,⟨Z1208,(R (R Z5181 u14 14) u78 78),Z1208,Z1208⟩,⟨(R u119 (R u103 Z2015 103) 119),(R Z5846 u106 106),(R u119 (R u103 Z2015 103) 119),(R u119 (R u103 Z2015 103) 119)⟩,⟨(R (R Z2864 u55 55) u64 64),Z6714,(R (R Z2864 u55 55) u64 64),(R (R Z2864 u55 55) u64 64)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4172 u14 14) u78 78),(R (R Z7651 u64 64) u128 128),(R u103 Z344 103)⟩,⟨Z1389,Z5309,Z1389,Z1389⟩,⟨(R u45 Z2312 45),Z6080,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3041,(R (R (R Z6862 u64 64) u104 104) u128 128),Z3041,Z3041⟩⟩,⟨⟨(R Z745 u16 16),Z4462,(R Z7777 u44 44),(R Z745 u16 16)⟩,⟨(R u93 Z1535 93),Z5455,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),(R Z6358 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3326,Z7085,Z3326,Z3326⟩⟩,⟨⟨(R Z1015 u28 28),(R (R Z5104 u14 14) u78 78),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R Z1791 u39 39),Z5644,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2676 u84 84),(R (R (R Z6532 u28 28) u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3594,(R (R Z7282 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,Z7536,(R u65 Z125 65)⟩,⟨Z1242,(R (R Z5201 u84 84) u106 106),Z1242,Z1242⟩,⟨(R u45 Z2084 45),Z5960,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,(R (R Z6763 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z414 1),Z4216,(R (R Z7687 u64 64) u128 128),(R u1 Z414 1)⟩,⟨Z1440,(R Z5347 u84 84),Z1440,Z1440⟩,⟨Z2329,Z6134,Z2329,Z2329⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z6924 u104 104),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4663 u106 106),(R (R (R Z7822 u44 44) u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1583 93),Z5500,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2531 49),(R Z6408 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3384,(R (R Z7172 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z1108,(R (R Z5122 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1830,Z5693,Z1830,Z1830⟩,⟨Z2750,Z6564,Z2750,Z2750⟩,⟨Z3644,(R Z7332 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R Z7371 u104 104),(R u65 Z25 65)⟩,⟨Z1142,(R (R Z5144 u14 14) u78 78),Z1142,Z1142⟩,⟨(R Z1870 u104 104),Z5746,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2781,(R Z6618 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z4130 u14 14) u78 78),(R (R Z7581 u28 28) u44 44),(R (R Z271 u8 8) u14 14)⟩,⟨(R Z1330 u28 28),Z5234,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2220,Z6006,Z2220,Z2220⟩,⟨Z2994,Z6815,Z2994,Z2994⟩⟩,⟨⟨(R u12 Z519 12),(R Z4306 u84 84),(R (R (R Z7726 u28 28) u64 64) u128 128),(R u12 Z519 12)⟩,⟨(R u93 Z1484 93),(R Z5386 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2411 109),Z6200,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6984 u28 28) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z936,(R (R (R Z5074 u14 14) u78 78) u84 84),Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5554,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6454,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3496,(R Z7231 u44 44),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,Z7495,(R u1 Z44 1)⟩,⟨(R u119 Z1181 119),(R (R Z5162 u14 14) u78 78),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1945,(R Z5801 u106 106),Z1945,Z1945⟩,⟨(R u119 (R u103 Z2829 103) 119),Z6664,(R u119 (R u103 Z2829 103) 119),(R u119 (R u103 Z2829 103) 119)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4154 u14 14) u78 78),(R (R Z7626 u64 64) u128 128),(R u72 Z328 72)⟩,⟨Z1357,Z5282,Z1357,Z1357⟩,⟨(R (R Z2290 u76 76) u106 106),Z6054,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3018,(R Z6840 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z564,Z4376,(R Z7751 u44 44),Z564⟩,⟨Z1500,(R Z5415 u84 84),Z1500,Z1500⟩,⟨(R u49 Z2490 49),Z6256,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3211,(R (R (R Z7021 u44 44) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z992,(R (R Z5091 u14 14) u78 78),Z992,Z992⟩,⟨Z1751,(R Z5591 u106 106),Z1751,Z1751⟩,⟨Z2651,(R Z6494 u28 28),Z2651,Z2651⟩,⟨Z3563,Z7259,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R Z7519 u28 28),(R u1 Z91 1)⟩,⟨Z1216,(R (R Z5185 u14 14) u78 78),Z1216,Z1216⟩,⟨(R u119 (R u103 Z2022 103) 119),Z5859,(R u119 (R u103 Z2022 103) 119),(R u119 (R u103 Z2022 103) 119)⟩,⟨(R u119 Z2870 119),(R Z6724 u44 44),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4179 u14 14) u78 78),(R (R Z7659 u64 64) u128 128),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1393,(R Z5317 u84 84),Z1393,Z1393⟩,⟨(R u109 Z2316 109),Z6092,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3045,(R (R (R Z6868 u44 44) u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨Z750,Z4510,(R (R Z7790 u64 64) u128 128),Z750⟩,⟨(R u29 Z1555 29),Z5464,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z6368,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3333,Z7092,Z3333,Z3333⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z5109 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1800,Z5659,Z1800,Z1800⟩,⟨(R Z2680 u84 84),(R Z6538 u104 104),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3615,(R Z7309 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R Z7546 u44 44),(R u65 Z129 65)⟩,⟨Z1254,(R Z5207 u84 84),Z1254,Z1254⟩,⟨(R Z2133 u106 106),Z5980,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2959,(R (R Z6778 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u65 Z447 65),Z4242,(R Z7691 u28 28),(R u65 Z447 65)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5353 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2334 45),(R Z6144 u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3086,Z6947,Z3086,Z3086⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5057 u14 14) u78 78) u84 84),(R (R Z7836 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),Z5504,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2551 113),(R Z6418 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3432,(R Z7181 u44 44),Z3432,Z3432⟩⟩,⟨⟨Z1117,(R (R Z5126 u14 14) u78 78),Z1117,Z1117⟩,⟨(R Z1839 u44 44),Z5701,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2762,(R Z6572 u104 104),Z2762,Z2762⟩,⟨Z3652,(R (R Z7342 u64 64) u128 128),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R Z7378 u44 44),(R u65 Z31 65)⟩,⟨Z1146,(R (R Z5148 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u109 Z1905 109),(R Z5754 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2785,(R (R (R Z6628 u64 64) u104 104) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4135 u14 14) u78 78),(R Z7590 u44 44),(R u72 Z285 72)⟩,⟨Z1341,Z5248,Z1341,Z1341⟩,⟨Z2230,Z6020,Z2230,Z2230⟩,⟨(R Z2998 u106 106),(R Z6821 u104 104),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z550,Z4318,(R Z7734 u44 44),Z550⟩,⟨(R u93 Z1488 93),(R (R Z5398 u84 84) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6212,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3158,(R Z6994 u44 44),Z3158,Z3158⟩⟩,⟨⟨Z957,(R (R (R Z5078 u14 14) u78 78) u84 84),Z957,Z957⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5566 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6462 u104 104),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3505,(R (R Z7240 u28 28) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R Z7501 u28 28),(R u65 Z64 65)⟩,⟨(R u119 Z1192 119),(R (R (R Z5173 u14 14) u78 78) u106 106),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1968,Z5809,Z1968,Z1968⟩,⟨(R u119 (R u103 Z2833 103) 119),(R (R Z6672 u64 64) u128 128),(R u119 (R u103 Z2833 103) 119),(R u119 (R u103 Z2833 103) 119)⟩⟩,⟨⟨(R u72 Z332 72),(R (R (R Z4163 u14 14) u78 78) u106 106),(R Z7634 u28 28),(R u72 Z332 72)⟩,⟨Z1375,Z5298,Z1375,Z1375⟩,⟨(R (R Z2294 u76 76) u106 106),Z6062,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3030,(R (R Z6847 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4408,(R (R Z7762 u64 64) u128 128),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1505 29),Z5430,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2498 49),Z6270,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u119 Z3255 119),(R Z7042 u28 28),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z999,(R (R Z5096 u14 14) u78 78),Z999,Z999⟩,⟨Z1761,Z5606,Z1761,Z1761⟩,⟨Z2659,(R (R Z6504 u28 28) u104 104),Z2659,Z2659⟩,⟨Z3569,(R Z7267 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,Z7525,(R u1 Z101 1)⟩,⟨(R Z1226 u8 8),(R (R Z5189 u14 14) u78 78),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2044,Z5870,Z2044,Z2044⟩,⟨(R u49 Z2895 49),Z6752,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R (R Z4186 u14 14) u78 78),(R Z7664 u104 104),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1402,(R Z5323 u84 84),Z1402,Z1402⟩,⟨(R u109 Z2320 109),Z6102,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3049,(R (R Z6883 u64 64) u128 128),Z3049,Z3049⟩⟩,⟨⟨Z776,(R Z4563 u106 106),(R (R Z7801 u44 44) u104 104),Z776⟩,⟨(R u29 Z1565 29),Z5476,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2522,Z6382,Z2522,Z2522⟩,⟨Z3351,(R (R Z7117 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5113 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,Z5668,Z1815,Z1815⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6544 u44 44),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3619,Z7314,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3880,(R (R (R Z7551 u44 44) u64 64) u128 128),(R u12 Z161 12)⟩,⟨(R u93 Z1286 93),Z5217,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2159 u44 44),(R Z5988 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2965,(R Z6799 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R u12 Z473 12),(R Z4258 u84 84),(R (R Z7697 u28 28) u104 104),(R u12 Z473 12)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5367 u84 84),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2358 109),Z6152,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3093,(R Z6952 u44 44),Z3093,Z3093⟩⟩,⟨⟨Z906,(R (R Z5061 u14 14) u78 78),Z906,Z906⟩,⟨(R (R Z1627 u16 16) u28 28),Z5521,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2555 113),Z6426,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3439,Z7205,Z3439,Z3439⟩⟩,⟨⟨Z1121,(R (R (R Z5131 u14 14) u78 78) u106 106),Z1121,Z1121⟩,⟨Z1848,Z5714,Z1848,Z1848⟩,⟨Z2769,Z6580,Z2769,Z2769⟩,⟨Z3677,(R (R (R Z7352 u28 28) u64 64) u128 128),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3696,Z7357,(R u1 Z18 1)⟩,⟨Z1132,(R (R Z5136 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1859,(R Z5736 u106 106),Z1859,Z1859⟩,⟨Z2774,(R (R Z6599 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R Z7570 u104 104),(R u1 Z195 1)⟩,⟨Z1304,Z5225,Z1304,Z1304⟩,⟨(R Z2210 u44 44),Z5994,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2976,Z6806,Z2976,Z2976⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4276 u84 84),(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1472 29),(R (R Z5375 u84 84) u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2385 45),Z6184,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3101 u128 128),(R (R Z6970 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z928,(R (R Z5067 u14 14) u78 78),Z928,Z928⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5531,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2575,Z6440,Z2575,Z2575⟩,⟨Z3465,Z7215,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R (R Z7396 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1154,(R (R Z5154 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1925,Z5775,Z1925,Z1925⟩,⟨(R u119 Z2818 119),(R Z6644 u44 44),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z300,(R (R Z4143 u14 14) u78 78),(R (R Z7605 u44 44) u104 104),Z300⟩,⟨Z1348,Z5271,Z1348,Z1348⟩,⟨Z2239,Z6032,Z2239,Z2239⟩,⟨Z3005,(R Z6829 u28 28),Z3005,Z3005⟩⟩,⟨⟨Z557,Z4348,(R Z7742 u104 104),Z557⟩,⟨(R u93 Z1493 93),(R Z5405 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6232 u64 64) u128 128),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3183,(R (R Z7008 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z980,(R (R (R Z5084 u14 14) u78 78) u84 84),Z980,Z980⟩,⟨Z1723,Z5578,Z1723,Z1723⟩,⟨(R u113 Z2617 113),Z6474,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3528,(R (R (R Z7247 u28 28) u64 64) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,Z7509,(R u65 Z69 65)⟩,⟨Z1203,(R (R Z5178 u14 14) u78 78),Z1203,Z1203⟩,⟨(R Z1974 u104 104),(R Z5839 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2856,(R (R Z6708 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z340,(R (R Z4169 u14 14) u78 78),(R (R (R Z7642 u28 28) u64 64) u128 128),Z340⟩,⟨(R Z1384 u28 28),Z5306,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2302 45),(R Z6074 u44 44),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3035,(R (R Z6856 u44 44) u104 104),Z3035,Z3035⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4448,(R Z7774 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),Z5445,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2509 113),Z6352,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3320,Z7082,Z3320,Z3320⟩⟩,⟨⟨(R Z1011 u28 28),(R (R Z5101 u14 14) u78 78),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R Z1787 u39 39),(R Z5637 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2668,(R Z6516 u28 28),Z2668,Z2668⟩,⟨Z3577,(R Z7276 u44 44),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3863,(R Z7532 u44 44),(R u65 Z116 65)⟩,⟨Z1236,(R Z5194 u84 84),Z1236,Z1236⟩,⟨(R (R Z2054 u8 8) u39 39),Z5954,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u113 Z2934 113),(R Z6757 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4198,Z7675,(R (R u72 Z402 72) u104 104)⟩,⟨Z1410,(R Z5341 u84 84),Z1410,Z1410⟩,⟨(R u109 Z2325 109),Z6122,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6918,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4600,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z5496,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),Z6402,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3373,(R (R (R Z7157 u44 44) u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z1095,(R (R Z5118 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1824,Z5676,Z1824,Z1824⟩,⟨Z2743,Z6558,Z2743,Z2743⟩,⟨Z3639,(R Z7324 u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,Z7364,(R u65 Z22 65)⟩,⟨Z1137,(R (R (R Z5141 u14 14) u78 78) u106 106),Z1137,Z1137⟩,⟨(R Z1866 u104 104),Z5742,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2778,(R Z6608 u104 104),Z2778,Z2778⟩⟩,⟨⟨Z247,(R (R Z4124 u14 14) u78 78),Z7576,Z247⟩,⟨Z1327,Z5230,Z1327,Z1327⟩,⟨(R Z2214 u44 44),(R Z6001 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2987,(R Z6811 u44 44),Z2987,Z2987⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4288 u84 84) u106 106),(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),(R u12 Z516 12)⟩,⟨(R u29 Z1476 29),(R Z5381 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2398 45),Z6194,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6975 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5071 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u80 Z1646 80),Z5537,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2589 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3491,(R Z7227 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,Z7491,(R u1 Z41 1)⟩,⟨(R Z1171 u55 55),(R (R Z5159 u14 14) u78 78),(R Z1171 u55 55),(R Z1171 u55 55)⟩,⟨Z1937,(R Z5796 u106 106),Z1937,Z1937⟩,⟨(R u119 (R u103 Z2823 103) 119),Z6654,(R u119 (R u103 Z2823 103) 119),(R u119 (R u103 Z2823 103) 119)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4149 u14 14) u78 78),(R (R (R Z7617 u44 44) u64 64) u128 128),(R (R Z323 u8 8) u39 39)⟩,⟨Z1354,Z5279,Z1354,Z1354⟩,⟨Z2274,Z6046,Z2274,Z2274⟩,⟨Z3012,(R Z6834 u28 28),Z3012,Z3012⟩⟩,⟨⟨(R Z561 u76 76),Z4366,(R (R (R Z7747 u64 64) u104 104) u128 128),(R Z561 u76 76)⟩,⟨(R u93 Z1497 93),(R Z5410 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2468 80),Z6246,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3207 u128 128),(R (R (R Z7015 u64 64) u104 104) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5088 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1736,Z5582,Z1736,Z1736⟩,⟨Z2647,Z6488,Z2647,Z2647⟩,⟨Z3540,Z7251,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R (R Z7515 u28 28) u44 44),Z88⟩,⟨Z1210,(R (R Z5182 u14 14) u78 78),Z1210,Z1210⟩,⟨(R u103 Z2016 103),Z5854,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2865 u55 55) u64 64),Z6719,(R (R Z2865 u55 55) u64 64),(R (R Z2865 u55 55) u64 64)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4174 u14 14) u78 78),(R Z7652 u104 104),(R u103 Z345 103)⟩,⟨Z1390,Z5310,Z1390,Z1390⟩,⟨(R u109 Z2313 109),Z6082,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3042,(R Z6863 u44 44),Z3042,Z3042⟩⟩,⟨⟨(R Z746 u16 16),Z4490,(R (R (R Z7781 u44 44) u64 64) u128 128),(R Z746 u16 16)⟩,⟨(R Z1552 u78 78),(R Z5457 u106 106),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2513 113),Z6362,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3327,Z7086,Z3327,Z3327⟩⟩,⟨⟨Z1042,(R (R Z5105 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u103 Z1796 103),Z5646,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2677 u84 84),Z6533,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3595,(R (R Z7291 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,Z7537,(R u65 Z126 65)⟩,⟨(R u72 Z1243 72),(R Z5203 u84 84),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u109 Z2121 109),Z5974,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2952,(R Z6768 u28 28),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z434 65),Z4220,(R Z7688 u28 28),(R u65 Z434 65)⟩,⟨Z1443,(R Z5349 u84 84),Z1443,Z1443⟩,⟨(R u45 Z2330 45),Z6136,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z6926,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4666 u106 106),(R (R (R Z7826 u44 44) u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),Z5501,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),Z6410,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3385,Z7175,Z3385,Z3385⟩⟩,⟨⟨Z1111,(R (R Z5123 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1831,Z5694,Z1831,Z1831⟩,⟨Z2752,(R (R Z6566 u64 64) u128 128),Z2752,Z2752⟩,⟨Z3645,(R Z7336 u44 44),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R Z7372 u104 104),(R u65 Z26 65)⟩,⟨Z1143,(R (R Z5145 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1871,Z5747,Z1871,Z1871⟩,⟨Z2782,(R Z6620 u104 104),Z2782,Z2782⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4131 u14 14) u78 78),(R Z7582 u28 28),(R (R Z273 u8 8) u14 14)⟩,⟨(R Z1333 u28 28),(R Z5240 u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2223,Z6008,Z2223,Z2223⟩,⟨(R Z2995 u106 106),(R (R Z6817 u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u12 Z520 12),(R Z4310 u84 84),(R (R (R Z7731 u28 28) u64 64) u128 128),(R u12 Z520 12)⟩,⟨(R u93 Z1485 93),(R Z5387 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6202 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6986 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z941,(R (R (R Z5075 u14 14) u78 78) u84 84),Z941,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5556,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),Z6456,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3498,(R (R Z7237 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,Z7496,(R u1 Z45 1)⟩,⟨Z1186,(R (R Z5163 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1956,Z5802,Z1956,Z1956⟩,⟨(R u119 (R u103 Z2830 103) 119),Z6666,(R u119 (R u103 Z2830 103) 119),(R u119 (R u103 Z2830 103) 119)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4155 u14 14) u78 78),(R (R Z7631 u64 64) u128 128),(R u72 Z329 72)⟩,⟨Z1358,Z5283,Z1358,Z1358⟩,⟨(R (R Z2291 u76 76) u106 106),Z6056,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3026,(R Z6841 u44 44),Z3026,Z3026⟩⟩,⟨⟨(R u12 Z567 12),Z4378,(R (R (R Z7753 u44 44) u64 64) u128 128),(R u12 Z567 12)⟩,⟨(R u29 Z1501 29),(R Z5416 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2494 49),Z6258,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R (R Z3233 u55 55) u64 64),(R (R Z7026 u64 64) u128 128),(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨Z993,(R (R Z5092 u14 14) u78 78),Z993,Z993⟩,⟨Z1757,(R Z5601 u106 106),Z1757,Z1757⟩,⟨Z2652,(R Z6496 u28 28),Z2652,Z2652⟩,⟨Z3564,(R (R Z7264 u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R (R (R Z7521 u28 28) u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1219,(R (R Z5186 u14 14) u78 78),Z1219,Z1219⟩,⟨(R (R u103 Z2025 103) u104 104),Z5862,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u119 Z2873 119),Z6725,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u72 Z382 72),(R (R Z4182 u14 14) u78 78),(R (R Z7660 u44 44) u104 104),(R u72 Z382 72)⟩,⟨Z1394,(R Z5318 u84 84),Z1394,Z1394⟩,⟨(R u109 Z2317 109),Z6094,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3046,Z6869,Z3046,Z3046⟩⟩,⟨⟨(R u80 Z756 80),Z4518,(R (R Z7797 u44 44) u104 104),(R u80 Z756 80)⟩,⟨(R u29 Z1556 29),Z5467,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),(R Z6374 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3335,Z7093,Z3335,Z3335⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z5110 u14 14) u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z1808 103),Z5660,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2705 u55 55),(R Z6540 u104 104),(R Z2705 u55 55),(R Z2705 u55 55)⟩,⟨Z3616,Z7310,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3877,(R Z7547 u44 44),(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),Z5208,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z5982,Z2156,Z2156⟩,⟨Z2962,Z6794,Z2962,Z2962⟩⟩,⟨⟨Z455,Z4250,(R Z7692 u28 28),Z455⟩,⟨(R Z1462 u76 76),(R Z5357 u84 84),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2335 45),Z6146,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3087,(R Z6948 u28 28),Z3087,Z3087⟩⟩,⟨⟨Z883,(R (R Z5058 u14 14) u78 78),(R (R Z7847 u64 64) u128 128),Z883⟩,⟨(R u93 Z1594 93),Z5505,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2552 113),(R Z6420 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3433,(R (R Z7187 u64 64) u128 128),Z3433,Z3433⟩⟩,⟨⟨Z1118,(R (R Z5127 u14 14) u78 78),Z1118,Z1118⟩,⟨(R Z1842 u44 44),Z5702,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2763,(R Z6573 u44 44),Z2763,Z2763⟩,⟨Z3656,(R Z7343 u28 28),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3735,(R (R (R Z7382 u44 44) u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1147,(R (R (R Z5150 u14 14) u78 78) u106 106),Z1147,Z1147⟩,⟨(R u109 Z1906 109),Z5757,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2786,(R Z6630 u44 44),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4136 u14 14) u78 78),(R (R Z7596 u64 64) u128 128),(R u72 Z286 72)⟩,⟨Z1342,Z5252,Z1342,Z1342⟩,⟨Z2235,Z6024,Z2235,Z2235⟩,⟨Z2999,(R Z6822 u44 44),Z2999,Z2999⟩⟩,⟨⟨Z551,Z4322,Z7735,Z551⟩,⟨(R u93 Z1489 93),(R (R Z5400 u84 84) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6214,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3179 u64 64),(R (R Z7000 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z959,(R (R (R Z5079 u14 14) u78 78) u84 84),Z959,Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5569 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z6466 u44 44),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3506,(R (R Z7241 u28 28) u44 44),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,Z7502,(R u65 Z65 65)⟩,⟨(R u119 Z1193 119),(R (R (R Z5174 u14 14) u78 78) u106 106),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1969,Z5810,Z1969,Z1969⟩,⟨(R u119 Z2835 119),Z6678,(R u119 Z2835 119),(R u119 Z2835 119)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R (R Z4164 u14 14) u78 78) u106 106),(R (R Z7635 u28 28) u104 104),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1380,Z5299,Z1380,Z1380⟩,⟨(R u45 Z2297 45),Z6066,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3031,(R Z6848 u104 104),Z3031,Z3031⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4410,(R (R Z7768 u64 64) u128 128),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1507 29),Z5432,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2505 49),Z6274,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3260 u128 128),(R (R Z7052 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1001,(R (R Z5097 u14 14) u78 78),Z1001,Z1001⟩,⟨(R Z1762 u106 106),Z5612,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2660,(R (R Z6506 u28 28) u44 44),Z2660,Z2660⟩,⟨Z3570,(R Z7270 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3858,Z7526,(R u1 Z102 1)⟩,⟨Z1229,(R (R Z5190 u14 14) u78 78),Z1229,Z1229⟩,⟨Z2047,Z5871,Z2047,Z2047⟩,⟨(R u113 Z2921 113),(R Z6753 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4187 u14 14) u78 78),(R (R (R Z7666 u64 64) u104 104) u128 128),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1406,(R Z5324 u84 84),Z1406,Z1406⟩,⟨(R u109 Z2321 109),Z6106,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3050,Z6887,Z3050,Z3050⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4564 u106 106),(R (R (R (R Z7802 u44 44) u64 64) u104 104) u128 128),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1566 29),Z5477,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2523 49),Z6390,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3352,(R (R (R Z7127 u28 28) u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5114 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,Z5670,Z1818,Z1818⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6546,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,⟨Z3620,Z7318,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3881,Z7552,(R Z164 u8 8)⟩,⟨(R u93 Z1287 93),Z5218,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2160 u44 44),Z5989,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2967,Z6800,Z2967,Z2967⟩⟩,⟨⟨(R u12 Z475 12),(R Z4262 u84 84),(R (R (R Z7704 u28 28) u64 64) u128 128),(R u12 Z475 12)⟩,⟨(R u29 Z1468 29),(R Z5368 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),Z6162,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3094,Z6953,Z3094,Z3094⟩⟩,⟨⟨Z907,(R (R Z5062 u14 14) u78 78),Z907,Z907⟩,⟨(R (R Z1628 u28 28) u64 64),Z5523,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2556 113),Z6428,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3460,Z7206,Z3460,Z3460⟩⟩,⟨⟨Z1122,(R (R Z5132 u14 14) u78 78),Z1122,Z1122⟩,⟨Z1852,(R Z5718 u106 106),Z1852,Z1852⟩,⟨Z2770,Z6582,Z2770,Z2770⟩,⟨Z3689,Z7353,Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36277 ok36277)
