import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s39236 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 9076861010750892507148) (lf 57349)) (node (lf 26941055082509) (lf 918841537910636588) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 9372080983420424912926) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925349) (lf 138001058529300) (lf 1925349) (lf 1925349))) (node (node (lf 24740957888523) (lf 3342661) (lf 9076734923155465437220) (lf 24740957888523)) (node (lf 106114751783085) (lf 139651063988302) (lf 106114751783085) (lf 106114751783085)) (node (lf 61028331806735) (lf 7822239236948668891180) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 138001058676774) (lf 16040943787) (lf 16040943787))) (node (node (lf 954862087049461892) (lf 3211639) (lf 936857579513495620) (lf 954862087049461892)) (node (lf 9076653869361651925158) (lf 105564793733166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103366625961301253300994070) (lf 9371909865326282195008) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913395) (lf 127553751547972) (lf 7986913395) (lf 7986913395))) (node (node (lf 123158188507292) (lf 15033172003) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228309023) (lf 6641539521041959993372) (lf 4228309023) (lf 4228309023)) (node (lf 2056395) (lf 1130484879725854732) (lf 2056395) (lf 2056395)) (node (lf 7986815065) (lf 828743704423596040) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 872488965) (lf 3473695) (lf 828753600833699860) (lf 872488965)) (node (lf 103915728511117) (lf 1144009973803499566) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874249) (lf 963865983540641832) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258181) (lf 1130537656821645332) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828892453707914) (lf 3162451) (lf 936839987327434790) (lf 918828892453707914)) (node (lf 64324987412517) (lf 112160655638556) (lf 64324987412517) (lf 64324987412517)) (node (lf 1513262256791060552) (lf 9298113870836938735660) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 15906676941) (lf 1130537658029604902) (lf 15906676941) (lf 15906676941))) (node (node (lf 100066162565266) (lf 3359103) (lf 8707836094666878156880) (lf 100066162565266)) (node (lf 516139) (lf 123157382692916) (lf 516139) (lf 516139)) (node (lf 8191327264458147414166) (lf 9371909871923351961676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566565) (lf 1062958374113345606) (lf 8389566565) (lf 8389566565))) (node (node (lf 99517413499013) (lf 864780749122306076) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702576) (lf 7822203199355556839452) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101304989) (lf 1130517865075179532) (lf 15101304989) (lf 15101304989)) (node (lf 14020088513050675347548) (lf 828759097586614280) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 738671712145571973) (lf 3359023) (lf 1044936278686892054) (lf 738671712145571973)) (node (lf 61026049777679) (lf 1144014371850010678) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443769480) (lf 1008916274136809512) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449944167) (lf 1062934734277804054) (lf 7449944167) (lf 7449944167))) (node (node (lf 1204243) (lf 3490139) (lf 8707800048277673082928) (lf 1204243)) (node (lf 134702591025301) (lf 116558836432926) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 954858784151945262) (lf 1744981) (lf 1744981)) (node (lf 13503584176538450182190) (lf 1130533260654116912) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1286299) (lf 1335336) (lf 1286299) (lf 1286299)) (node (lf 2056371) (lf 117660629778496) (lf 2056371) (lf 2056371)) (node (lf 5973385289) (lf 1130484879457419272) (lf 5973385289) (lf 5973385289)) (node (lf 1103514964915290292) (lf 1044953871208480856) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88859811120685952352403462) (lf 878301993499017246) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581241) (lf 9371864809538799108124) (lf 1581241) (lf 1581241)) (node (lf 8523604047) (lf 1130493675953225742) (lf 8523604047) (lf 8523604047)) (node (lf 17114833121) (lf 7674737322161552801800) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 13422895236) (lf 3391803) (lf 8781442902787499622436) (lf 13422895236)) (node (lf 131404458745999) (lf 112163272900684) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928551661581) (lf 6641611587432091074604) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 1130517866685792292) (lf 16040911015) (lf 16040911015))) (node (node (lf 1946329093) (lf 3211625) (lf 1098987173078532166) (lf 1946329093)) (node (lf 11437512784544503480342) (lf 16912449576) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 134704738771093) (lf 9298023804341949300790) (lf 134704738771093) (lf 134704738771093)) (node (lf 16040927409) (lf 138004280049768) (lf 16040927409) (lf 16040927409))) (node (node (lf 10551960965571011592206) (lf 13422362691) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559221) (lf 139651667968076) (lf 12953559221) (lf 12953559221)) (node (lf 1007709) (lf 1130517864806744072) (lf 1007709) (lf 1007709)) (node (lf 113039213249465437307715638) (lf 1071986464089030764) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1400875) (lf 112163272884264) (lf 1400875) (lf 1400875)) (node (lf 47834058006599) (lf 9371729702649489375262) (lf 47834058006599) (lf 47834058006599)) (node (lf 1585320401457315920) (lf 1062934733740933134) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326211) (lf 828759097855049740) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375385) (lf 6494001589552452780046) (lf 77978150488493595035746308)) (node (lf 59927477723173) (lf 1008913530458210348) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120453641) (lf 864785690750451752) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925351) (lf 1130512368053829652) (lf 1925351) (lf 1925351))) (node (node (lf 42334217805837) (lf 3260743) (lf 9076861023945032040484) (lf 42334217805837)) (node (lf 105564995961004) (lf 1144030864524427348) (lf 105564995961004) (lf 105564995961004)) (node (lf 61029271330887) (lf 9371810775139363586092) (lf 61029271330887) (lf 61029271330887)) (node (lf 68726792478797) (lf 1130512369261789222) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2080563207) (lf 3424633) (lf 1044949469739221060) (lf 2080563207)) (node (lf 9076653868811560468630) (lf 116559910174766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 9371864833728054919240) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662547) (lf 130852286480452) (lf 16443662547) (lf 16443662547))) (node (node (lf 319523) (lf 16912769148) (lf 319523) (lf 319523)) (node (lf 8523341855) (lf 819740897712603164) (lf 8523341855) (lf 8523341855)) (node (lf 6510321749) (lf 1130493675819008012) (lf 6510321749) (lf 6510321749)) (node (lf 206716105719896) (lf 6493992579054663139336) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 1098979474081218580) (lf 1409392645)) (node (lf 8707709976289488486564) (lf 918841538447507508) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614601) (lf 954862082686615592) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 747682760361295894) (lf 7315693605) (lf 7315693605))) (node (node (lf 43433863536651) (lf 3391829) (lf 936849889374634032) (lf 43433863536651)) (node (lf 11363716799950764670996) (lf 123155772080156) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 15101206729) (lf 9297978763947629002798) (lf 15101206729) (lf 15101206729)) (node (lf 15906480301) (lf 138001058758704) (lf 15906480301) (lf 15906480301))) (node (node (lf 963870386419851410) (lf 3473791) (lf 9076861061328427384936) (lf 963870386419851410)) (node (lf 94905178124558540946620442) (lf 109963377180726) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798001593970114710) (lf 8265105231896812109908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329300533) (lf 1130537660177088582) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 810742502000967812) (lf 954870333855924252) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 175926223028272) (lf 9297969746852769595420) (lf 175926223028272) (lf 175926223028272)) (node (lf 16980353229) (lf 1130531059214909452) (lf 16980353229) (lf 16980353229)) (node (lf 114852565098911132447113276) (lf 8560081958509419560968) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764803079) (lf 3211569) (lf 9076861016248450646038) (lf 4764803079)) (node (lf 91277957943849737030778894) (lf 1135012667535679552) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 99740291179273090748661770) (lf 954875276826345512) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986864231) (lf 1130537656955863062) (lf 7986864231) (lf 7986864231))) (node (node (lf 3422740499) (lf 3408225) (lf 8781695110963702595632) (lf 3422740499)) (node (lf 9002857885867424759972) (lf 139648580960286) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610181) (lf 9372080992216517935150) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114718439) (lf 1130537658700693552) (lf 17114718439) (lf 17114718439))) (node (node (lf 1286173) (lf 11678277678) (lf 1286173) (lf 1286173)) (node (lf 9224227824150015983770) (lf 112163608428616) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 794713) (lf 1130493675550572552) (lf 794713) (lf 794713)) (node (lf 8523800691) (lf 1071975468972752984) (lf 8523800691) (lf 8523800691))) (node (node (lf 126456052375714) (lf 954870333990141982) (lf 126456052375714) (lf 126456052375714)) (node (lf 581699) (lf 9298113862040845713436) (lf 581699) (lf 581699)) (node (lf 17114603743) (lf 1130500273023090702) (lf 17114603743) (lf 17114603743)) (node (lf 17114603713) (lf 8560226073697495678984) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 1138699) (lf 3350935) (lf 972878685588357156) (lf 1138699)) (node (lf 8781505959783715651726) (lf 963882483530252364) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886871693) (lf 783720898397323308) (lf 130305886871693) (lf 130305886871693)) (node (lf 9076870068535266164902) (lf 1130531060825522212) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004465157) (lf 3178861) (lf 1062963873617641552) (lf 29139004465157)) (node (lf 105015777091751) (lf 100067101294636) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098997070630109332) (lf 954863182198456374) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1941737) (lf 138004682702958) (lf 1941737) (lf 1941737))) (node (node (lf 12819095703) (lf 13691805772) (lf 12819095703) (lf 12819095703)) (node (lf 12685058205) (lf 16912449614) (lf 12685058205) (lf 12685058205)) (node (lf 1827037) (lf 1130531058946473992) (lf 1827037) (lf 1827037)) (node (lf 140204310323415) (lf 1108015258624950299) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11745468587) (lf 123158389325864) (lf 11745468587) (lf 11745468587)) (node (lf 98530627489893313900199942) (lf 7527091324072197799966) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843421) (lf 1130537656418992142) (lf 1843421) (lf 1843421)) (node (lf 3482023) (lf 8781442889593360089100) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 7969930266636251168782) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 900827139535339566) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933703852101) (lf 954857684640038952) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990891) (lf 1130522263658627092) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835723) (lf 3293515) (lf 8560081975002093977638) (lf 112711552835723)) (node (lf 12282405043) (lf 1144052856904466556) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929465358) (lf 9298059827641410191404) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788191944845590604) (lf 1130522264866586662) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5838921751) (lf 3187075) (lf 1062968266563715140) (lf 5838921751)) (node (lf 12416630964) (lf 139649654702126) (lf 12416630964) (lf 12416630964)) (node (lf 135804250415303) (lf 9298113886230101524552) (lf 135804250415303) (lf 135804250415303)) (node (lf 16309182643) (lf 135250333057092) (lf 16309182643) (lf 16309182643))) (node (node (lf 1368227) (lf 17046683715) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 1134992876326158364) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 1130500272888872972) (lf 6241820749) (lf 6241820749)) (node (lf 1040507) (lf 7969732104954111623176) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 828752501456273430) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 954870335466537012) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107668971721) (lf 954863182198259752) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906709733) (lf 85222218039318) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961593105863866925062) (lf 3408215) (lf 1098979475960266800) (lf 9961593105863866925062)) (node (lf 99517816152213) (lf 94568603549726) (lf 99517816152213) (lf 99517816152213)) (node (lf 7718232147) (lf 7527172397661583638574) (lf 7718232147) (lf 7718232147)) (node (lf 9298226494919463764140) (lf 1130512369932877872) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5972860937) (lf 112163272884259) (lf 5972860937) (lf 5972860937)) (node (lf 1548443) (lf 117659958689846) (lf 1548443) (lf 1548443)) (node (lf 5973401685) (lf 16845832219) (lf 5973401685) (lf 5973401685)) (node (lf 134706483601589) (lf 1044949473161969744) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8412526040113556504708) (lf 1144000075715338268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581247) (lf 819740899323330588) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 1130534357749841932) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 936849886690279432) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617434119) (lf 3326259) (lf 7969741127546529169444) (lf 2617434119)) (node (lf 105015240155303) (lf 918844288233209928) (lf 105015240155303) (lf 105015240155303)) (node (lf 1053954476615417994) (lf 117653516173352) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798631) (lf 1130500274499485732) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161207443) (lf 3539297) (lf 114361557975108) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 12214255656) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 7822320306140008218676) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773452463) (lf 16845832260) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10537312397) (lf 13087703092) (lf 10537312397) (lf 10537312397)) (node (lf 4362575901) (lf 123158724870216) (lf 4362575901) (lf 4362575901)) (node (lf 123709622509769) (lf 1130500272620437512) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800663) (lf 1062977065811017832) (lf 8523800663) (lf 8523800663))) (node (node (lf 57727112241189) (lf 1144021518340046878) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 7527046288075924013086) (lf 1663171) (lf 1663171)) (node (lf 17114587295) (lf 137998239301646) (lf 17114587295) (lf 17114587295)) (node (lf 1843393) (lf 9076861008551869251592) (lf 1843393) (lf 1843393)))) (node (node (node (lf 9597722763) (lf 3473729) (lf 936838887815807012) (lf 9597722763)) (node (lf 26941189365801) (lf 1144026468625399884) (lf 26941189365801) (lf 26941189365801)) (node (lf 990906280989769868) (lf 9371729710346070769708) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15638241481) (lf 1130534359360454692) (lf 15638241481) (lf 15638241481))) (node (node (lf 117110136283283) (lf 3342701) (lf 1062968271664152664) (lf 117110136283283)) (node (lf 135802102669479) (lf 11543363628) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 7822338327135587500096) (lf 65426915254343) (lf 65426915254343)) (node (lf 1941681) (lf 108862053597252) (lf 1941681) (lf 1941681))) (node (node (lf 8191210140077751713934) (lf 1597518) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091037) (lf 138552693194836) (lf 16980091037) (lf 16980091037)) (node (lf 1810587) (lf 1130534357481406472) (lf 1810587) (lf 1810587)) (node (lf 1144050111280365782) (lf 1099009161364930670) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 15772016811) (lf 139651063988264) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575462789314) (lf 7822320294045380313118) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1843409) (lf 1130485979774369812) (lf 1843409) (lf 1843409)) (node (lf 3178761) (lf 1062950676525318156) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335443) (lf 3522845) (lf 7674521155976508391444) (lf 1335443)) (node (lf 130303739125901) (lf 954858784151855150) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166948361) (lf 819750793317302312) (lf 48933166948361) (lf 48933166948361)) (node (lf 8929278100447367282850) (lf 1130533258775068692) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552966797) (lf 3457359) (lf 1044936279760633894) (lf 112711552966797)) (node (lf 16308953267) (lf 98966515908636) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412361) (lf 9298077842039919706156) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726061) (lf 1130533259983028262) (lf 15906726061) (lf 15906726061))) (node (node (lf 100615985488019) (lf 3416479) (lf 8707800060372300988486) (lf 100615985488019)) (node (lf 499763) (lf 112162266251316) (lf 499763) (lf 499763)) (node (lf 118211661586583) (lf 1144026463994495052) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852679221) (lf 972886381565771846) (lf 7852679221) (lf 7852679221))) (node (node (lf 29140078370853) (lf 878297595318222876) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 7527046286976412385308) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 137998105083916) (lf 6241755165) (lf 6241755165)) (node (lf 2089211) (lf 747672309497905160) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 101165136642070) (lf 11074084997)) (node (lf 61026184060943) (lf 1135014320561684532) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044953874766045382) (lf 918844280247222312) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15906676901) (lf 972862741730230294) (lf 15906676901) (lf 15906676901))) (node (node (lf 10604372106) (lf 3359067) (lf 7969885249331675054128) (lf 10604372106)) (node (lf 103916265447573) (lf 105563719991326) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309199059) (lf 7822338317239982850094) (lf 16309199059) (lf 16309199059)) (node (lf 61030076637231) (lf 1130522265537675312) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 153937533632520) (lf 13087506460) (lf 153937533632520) (lf 153937533632520)) (node (lf 1564827) (lf 109964048269376) (lf 1564827) (lf 1564827)) (node (lf 729175) (lf 1130480481410842632) (lf 729175) (lf 729175)) (node (lf 134705544077493) (lf 1071971070926241872) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 56628540203047) (lf 878297595452440606) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559217) (lf 7527172387765978988572) (lf 12953559217) (lf 12953559217)) (node (lf 6510338079) (lf 1130538755796418572) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544365527102) (lf 891787497708224520) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2751537159) (lf 3359031) (lf 7305703376888051138596) (lf 2751537159)) (node (lf 96218744414351) (lf 1135017070347386952) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132727140421) (lf 1008923970718318632) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638257863) (lf 137999715696676) (lf 15638257863) (lf 15638257863))) (node (node (lf 3556941843) (lf 3260771) (lf 135252279214148) (lf 3556941843)) (node (lf 11437260579116744491030) (lf 639016) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762974708232082422267924) (lf 9371864822732938641460) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16040960209) (lf 138002669437008) (lf 16040960209) (lf 16040960209))) (node (node (lf 121506572181645) (lf 12885450816) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107765) (lf 116561923440716) (lf 8389107765) (lf 8389107765)) (node (lf 123159866687688) (lf 137997836648456) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975260759) (lf 1099005862830047336) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 26940786647049) (lf 107214061027368) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681079912863791333380) (lf 9297933719155262193694) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 1130517865209397262) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195139) (lf 7305649320498383061004) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13624270987) (lf 3178821) (lf 8560226089090658467876) (lf 13624270987)) (node (lf 11215908654132681343016) (lf 117653516173347) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1062970472298815628) (lf 9297969755648862617644) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16040960235) (lf 1130538757407031332) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283269) (lf 3285391) (lf 1108013064030961768) (lf 117110136283269)) (node (lf 135801968418967) (lf 138550008840236) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003799) (lf 954868679756595264) (lf 65426781003799) (lf 65426781003799)) (node (lf 15638077617) (lf 138002668585028) (lf 15638077617) (lf 15638077617))) (node (node (lf 15101075613) (lf 14362001443) (lf 15101075613) (lf 15101075613)) (node (lf 4362592303) (lf 139652339056726) (lf 4362592303) (lf 4362592303)) (node (lf 1826971) (lf 1130538755527983112) (lf 1826971) (lf 1826971)) (node (lf 1144050110474928310) (lf 1130538762775740532) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 59926672416811) (lf 810742495423397932) (lf 59926672416811) (lf 59926672416811)) (node (lf 126458200121538) (lf 9371864810638310735902) (lf 126458200121538) (lf 126458200121538)) (node (lf 843843) (lf 1130494775867523092) (lf 843843) (lf 843843)) (node (lf 3326217) (lf 7969930265536739541004) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3244303) (lf 6125057700878335901710) (lf 90117)) (node (lf 59926672416805) (lf 94568939372588) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 783720896249823272) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990885) (lf 85222083821588) (lf 1990885) (lf 1990885))) (node (node (lf 42333143932939) (lf 3162439) (lf 8560262117887677497380) (lf 42333143932939)) (node (lf 11879702701) (lf 1008922877850550356) (lf 11879702701) (lf 11879702701)) (node (lf 61028197556295) (lf 9297978762848117375020) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 91269867536422) (lf 15772246187) (lf 15772246187))) (node (node (lf 954862087519248516) (lf 3252619) (lf 972886377069330500) (lf 954862087519248516)) (node (lf 9076653869361651925142) (lf 109962840309806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 918844280381472840) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852679219) (lf 138004279394372) (lf 7852679219) (lf 7852679219))) (node (node (lf 15033958558) (lf 15033720928) (lf 15033958558) (lf 15033958558)) (node (lf 8523341879) (lf 711654508266242076) (lf 8523341879) (lf 8523341879)) (node (lf 1663131) (lf 698140415009931276) (lf 1663131) (lf 1663131)) (node (lf 7852597337) (lf 7674512142180183867400) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 936849887495585812) (lf 1409359877)) (node (lf 103915460010125) (lf 819754099167117364) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745161) (lf 1135002771930857512) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047258149) (lf 1107970730417373204) (lf 7047258149) (lf 7047258149))) (node (node (lf 7527046286980775231620) (lf 3195219) (lf 8560226090190170095654) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 10469621788) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556937) (lf 9298122878036193493036) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906676909) (lf 1107976778201088038) (lf 15906676909) (lf 15906676909))) (node (node (lf 117658348609682) (lf 3383707) (lf 8707908152260916215888) (lf 117658348609682)) (node (lf 516123) (lf 138550545711156) (lf 516123) (lf 516123)) (node (lf 9076798002144061571222) (lf 9372081008709192351820) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566549) (lf 1130533262130511942) (lf 8389566549) (lf 8389566549))) (node (node (lf 125906229502117) (lf 864776894858919964) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702576) (lf 9371729701549977747484) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832804045) (lf 972862741059141644) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050675347516) (lf 792708305771692040) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1006706695) (lf 3457327) (lf 1098979474215436310) (lf 1006706695)) (node (lf 91276186993368266130636814) (lf 918839882200670272) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1044953874766045320) (lf 1135017065582231592) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7986815079) (lf 1130533258909286422) (lf 7986815079) (lf 7986815079))) (node (node (lf 1543675923) (lf 3539291) (lf 8560262124484747264048) (lf 1543675923)) (node (lf 103915996881045) (lf 117658348077086) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135158341) (lf 1135002771931119662) (lf 64327135158341) (lf 64327135158341)) (node (lf 13503516619794991923246) (lf 1071953478740197424) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302683) (lf 1597480) (lf 1302683) (lf 1302683)) (node (lf 1400987) (lf 123158187999296) (lf 1400987) (lf 1400987)) (node (lf 729173) (lf 698140414741495816) (lf 729173) (lf 729173)) (node (lf 9298262528114529304756) (lf 1130531064315183192) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 127005875364007) (lf 918823944785068062) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581233) (lf 954848888547295260) (lf 1581233) (lf 1581233)) (node (lf 6375989279) (lf 747682759824424974) (lf 6375989279) (lf 6375989279)) (node (lf 17114833089) (lf 7969885227341442498568) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 13422895236) (lf 3473723) (lf 9002803831672416895012) (lf 13422895236)) (node (lf 7010555477762724118670) (lf 954875276826345507) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947140) (lf 6715398563727063498796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781959) (lf 972867689868099620) (lf 16577781959) (lf 16577781959))) (node (node (lf 3557007381) (lf 3228009) (lf 1107994372333289542) (lf 3557007381)) (node (lf 101717107957927) (lf 17046683688) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269854716114) (lf 7896125297933001785398) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1958097) (lf 129754721378412) (lf 1958097) (lf 1958097))) (node (node (lf 10551960982613777399830) (lf 13423370312) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 14227767374) (lf 12953559213) (lf 12953559213)) (node (lf 761883) (lf 972862740790706184) (lf 761883) (lf 761883)) (node (lf 140204310421719) (lf 1130534364192292972) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3154485291) (lf 13086867496) (lf 3154485291) (lf 3154485291)) (node (lf 56630687948871) (lf 7527082316872943042590) (lf 56630687948871) (lf 56630687948871)) (node (lf 1585320401323098192) (lf 1130533258372415502) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3350935) (lf 7305703363693911605260) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3408153) (lf 7674638246268285353998) (lf 1138821)) (node (lf 59926403915789) (lf 1135001675037114412) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745223) (lf 900814488306286632) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990887) (lf 936833944576983060) (lf 1990887) (lf 1990887))) (node (node (lf 9887797121270128132100) (lf 3293511) (lf 828759099599880230) (lf 9887797121270128132100)) (node (lf 1466419) (lf 1008923977362178134) (lf 1466419) (lf 1466419)) (node (lf 52232104501263) (lf 7527172396562072010796) (lf 52232104501263) (lf 52232104501263)) (node (lf 68726792478765) (lf 936839992360697894) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3691241495) (lf 3449251) (lf 1062963868517138500) (lf 3691241495)) (node (lf 106115288719541) (lf 117659421818926) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441748119) (lf 963880277192065096) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662515) (lf 138004682096708) (lf 16443662515) (lf 16443662515))) (node (node (lf 352291) (lf 16912449603) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 900805692213231644) (lf 12953575607) (lf 12953575607)) (node (lf 6510321741) (lf 747682759690207244) (lf 6510321741) (lf 6510321741)) (node (lf 206715971502168) (lf 828752500516749320) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 7969930269934786052116) (lf 2483134469)) (node (lf 8707655931444491223180) (lf 98966985883700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906183) (lf 1135006070465789992) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852564549) (lf 792718756635082774) (lf 7852564549) (lf 7852564549))) (node (node (lf 43433863667727) (lf 3424597) (lf 972878686393663536) (lf 43433863667727)) (node (lf 101716973740197) (lf 138548935098396) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329734856) (lf 7527136368864564609070) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127590605) (lf 96767425675312) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1543675913) (lf 3506559) (lf 9076870070726705397868) (lf 1543675913)) (node (lf 1564861) (lf 112162400469046) (lf 1564861) (lf 1564861)) (node (lf 1777753) (lf 9298122900026426048596) (lf 1777753) (lf 1777753)) (node (lf 68727329169461) (lf 1130538759688732742) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1026919682631049378) (lf 963856087936163868) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 175926223011888) (lf 9371756723147742019612) (lf 175926223011888) (lf 175926223011888)) (node (lf 14832738461) (lf 1062934733606715404) (lf 14832738461) (lf 14832738461)) (node (lf 16980549869) (lf 9002803816279254106120) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1543626759) (lf 3244337) (lf 6494001601647080685604) (lf 1543626759)) (node (lf 97318524510375) (lf 1144019866924638272) (lf 97318524510375) (lf 97318524510375)) (node (lf 15772262603) (lf 963882476215304232) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 747687708499165220) (lf 7449927751) (lf 7449927751))) (node (node (lf 10134659219) (lf 3440993) (lf 8781713125362212110384) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 11543085096) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 9297978767246163886132) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911023) (lf 1107982275759226928) (lf 16040911023) (lf 16040911023))) (node (node (lf 10478164980977407000588) (lf 13087653934) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548349) (lf 13422411848) (lf 1548349) (lf 1548349)) (node (lf 729161) (lf 747682759421771784) (lf 729161) (lf 729161)) (node (lf 7986896983) (lf 1130534362850115672) (lf 7986896983) (lf 7986896983))) (node (node (lf 1035927981531652258) (lf 1134996726899245086) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 614467) (lf 9372080982320913285148) (lf 614467) (lf 614467)) (node (lf 15101321375) (lf 101165472792590) (lf 15101321375) (lf 15101321375)) (node (lf 2072801) (lf 8707800026287440527368) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1006739467) (lf 3375425) (lf 1044936279626416164) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 1008918479804039244) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323533) (lf 7822203208151649861676) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908841) (lf 1062939682415673380) (lf 1908841) (lf 1908841))) (node (node (lf 46732801187861) (lf 3195245) (lf 1098992670636671056) (lf 46732801187861)) (node (lf 105015777091735) (lf 105564659515436) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269653364884) (lf 9372080996614564446262) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 15906709713) (lf 138005085356148) (lf 15906709713) (lf 15906709713))) (node (node (lf 14966579351) (lf 639011) (lf 14966579351) (lf 14966579351)) (node (lf 16980091061) (lf 17046683726) (lf 16980091061) (lf 16980091061)) (node (lf 1810643) (lf 1062934733338279944) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 1108015261108060268) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11611234443) (lf 138549404860456) (lf 11611234443) (lf 11611234443)) (node (lf 98531217785703672605851654) (lf 819741998834958366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101272273) (lf 1107970730014720014) (lf 15101272273) (lf 15101272273)) (node (lf 3514795) (lf 101164465553420) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 8781587005880947834894) (lf 1204363)) (node (lf 97318390292645) (lf 918841538044854318) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874309) (lf 963864884028997672) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925315) (lf 1044920335634071572) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049477) (lf 3391821) (lf 9002803832771928522790) (lf 95118293049477)) (node (lf 12148170899) (lf 10469310492) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 918828887218683948) (lf 1712209) (lf 1712209)) (node (lf 13429720636300764741676) (lf 1044926383417786406) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 30238650327059) (lf 3219847) (lf 1108015258624950340) (lf 30238650327059)) (node (lf 12886417590) (lf 100067638165556) (lf 12886417590) (lf 12886417590)) (node (lf 119311441649815) (lf 9372081006510169096264) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056519836713138) (lf 138005219033156) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1400995) (lf 17047249022) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 1144000075715117084) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 101165472776204) (lf 8389369941) (lf 8389369941)) (node (lf 1007731) (lf 9002749773083725561864) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 7674584207470803320854) (lf 4630814725)) (node (lf 1433647) (lf 963869287243235380) (lf 1433647) (lf 1433647)) (node (lf 119311039013001) (lf 1144014369366392872) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443580645) (lf 891797948437413910) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961593105864873598982) (lf 3424599) (lf 936845484885573680) (lf 9961593105864873598982)) (node (lf 134702322573477) (lf 95668115193886) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839151123) (lf 900815588220796974) (lf 5839151123) (lf 5839151123)) (node (lf 1957999) (lf 936845489918836784) (lf 1957999) (lf 1957999))) (node (node (lf 153933104447496) (lf 116561319460899) (lf 153933104447496) (lf 153933104447496)) (node (lf 2056381) (lf 123157516910646) (lf 2056381) (lf 2056381)) (node (lf 6510288983) (lf 129752774959212) (lf 6510288983) (lf 6510288983)) (node (lf 139104664461525) (lf 1130531063778312272) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1368103) (lf 1144021518205829148) (lf 1368103) (lf 1368103)) (node (lf 106115557171377) (lf 9297978754052024352796) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510338135) (lf 1098963530625744908) (lf 6510338135) (lf 6510338135)) (node (lf 69826975227967) (lf 972878683709308936) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 4764917767) (lf 3375413) (lf 9002758795676143108132) (lf 4764917767)) (node (lf 97318524477583) (lf 109962102161480) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 139646433083432) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 101166076878884) (lf 6912794663) (lf 6912794663))) (node (node (lf 7748434236364146507923) (lf 3162467) (lf 118759604551748) (lf 7748434236364146507923)) (node (lf 1499191) (lf 12885426216) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 7822338320538517733428) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144045712696983726) (lf 108864000450630) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12684861589) (lf 12215148598) (lf 12684861589) (lf 12684861589)) (node (lf 8389140541) (lf 138551887888456) (lf 8389140541) (lf 8389140541)) (node (lf 123709622493385) (lf 101165472743432) (lf 123709622493385) (lf 123709622493385)) (node (lf 8523800631) (lf 1130533264412213352) (lf 8523800631) (lf 8523800631))) (node (node (lf 26940786663433) (lf 94568939094056) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728707) (lf 774706002561171486) (lf 1728707) (lf 1728707)) (node (lf 1144037465621446814) (lf 891797947900542990) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139654889996480) (lf 828744804203675660) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 11476770955) (lf 3506497) (lf 7674737337554715590692) (lf 11476770955)) (node (lf 35737416622125) (lf 116559171977294) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062963875027697804) (lf 6715425585324827770924) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 128108541542600) (lf 1098968479434702884) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 99516339626117) (lf 3162479) (lf 1098997068683182168) (lf 99516339626117)) (node (lf 135802102669463) (lf 116559775957036) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 7896125303430559924288) (lf 48934106488855) (lf 48934106488855)) (node (lf 15906513073) (lf 138001997414468) (lf 15906513073) (lf 15906513073))) (node (node (lf 12953313437) (lf 14228414548) (lf 12953313437) (lf 12953313437)) (node (lf 9298023808193998979228) (lf 139652204838996) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1827027) (lf 1098963530357309448) (lf 1827027) (lf 1827027)) (node (lf 1144050111280365750) (lf 1130537662861443182) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 15771984011) (lf 783720904101576748) (lf 15771984011) (lf 15771984011)) (node (lf 117661167575234) (lf 918821190637289502) (lf 117661167575234) (lf 117661167575234)) (node (lf 843877) (lf 738675560972320788) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 1107986672799105036) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597587) (lf 3359007) (lf 6493992585651732906004) (lf 1597587)) (node (lf 103915728511141) (lf 954870335063883822) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259970569) (lf 900815587817930792) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 1071941933398343700) (lf 1876069) (lf 1876069))) (node (node (lf 774704907278172292) (lf 3178833) (lf 1071957877524906022) (lf 774704907278172292)) (node (lf 16308920467) (lf 100066027552796) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 9371864818334892130348) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639757) (lf 1071947981182058534) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118208171532435) (lf 3441021) (lf 8560262136579375169606) (lf 118208171532435)) (node (lf 499739) (lf 12080234548) (lf 499739) (lf 499739)) (node (lf 135804653068487) (lf 9298113888429124780108) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329415253) (lf 1130522267014070342) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88255274378863047984037892) (lf 810737553593761820) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 6715398554930970476572) (lf 17114325167) (lf 17114325167)) (node (lf 8389369885) (lf 891797947766325260) (lf 8389369885) (lf 8389369885)) (node (lf 2056435) (lf 7674593206973476683784) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000375941) (lf 3375405) (lf 891813891356016662) (lf 10000375941)) (node (lf 25841409253391) (lf 1144013272338382900) (lf 25841409253391) (lf 25841409253391)) (node (lf 972891882211819656) (lf 109956397858856) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16443547813) (lf 1130522263792844822) (lf 16443547813) (lf 16443547813))) (node (node (lf 11678113930) (lf 3391835) (lf 8707755012281399296048) (lf 11678113930)) (node (lf 134702859493557) (lf 109961766567966) (lf 134702859493557) (lf 134702859493557)) (node (lf 14295916691) (lf 7896125293534955274286) (lf 14295916691) (lf 14295916691)) (node (lf 69826438291535) (lf 1044931880975925296) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1269787) (lf 10940039198) (lf 1269787) (lf 1269787)) (node (lf 2056383) (lf 112163071557696) (lf 2056383) (lf 2056383)) (node (lf 53332287332425) (lf 698136016694919176) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041812513980628) (lf 1130534362313244752) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 88858040197222780681601030) (lf 810737553727979550) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1581245) (lf 7822338307344378200092) (lf 1581245) (lf 1581245)) (node (lf 6376054863) (lf 698139315632504846) (lf 6376054863) (lf 6376054863)) (node (lf 17114783983) (lf 936823494653018120) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 4899282953) (lf 3424567) (lf 7674638258362913259556) (lf 4899282953)) (node (lf 131403384971431) (lf 1144024269602144328) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 1144031961552699432) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 891802896575283236) (lf 15638257831) (lf 15638257831))) (node (node (lf 5704425491) (lf 3309923) (lf 936857586492899398) (lf 5704425491)) (node (lf 11437512784544503578662) (lf 14227767336) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726248130400518164) (lf 9372080995515052818484) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040960177) (lf 118759605100632) (lf 16040960177) (lf 16040960177))) (node (node (lf 8117414155484147122316) (lf 13087801408) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094009373) (lf 117661435084876) (lf 4094009373) (lf 4094009373)) (node (lf 123159866671304) (lf 891797947497889800) (lf 123159866671304) (lf 123159866671304)) (node (lf 65428660084791) (lf 1130537662458789992) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 57727649128485) (lf 100066497314856) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115941660810297348) (lf 9371720695450234617886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 972862741193359374) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3219847) (lf 7674584201973245181964) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624500363) (lf 3195205) (lf 8707800041680603316260) (lf 13624500363)) (node (lf 1369121227842879528) (lf 117660831105102) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 44535523139655) (lf 7084369473998944649260) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726091) (lf 792724804284579878) (lf 15906726091) (lf 15906726091))) (node (node (lf 810733704834072708) (lf 3309935) (lf 1108015263054217324) (lf 810733704834072708)) (node (lf 135802505322663) (lf 139649520484396) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427317907527) (lf 1135012667535769664) (lf 65427317907527) (lf 65427317907527)) (node (lf 1712305) (lf 118753161936923) (lf 1712305) (lf 1712305))) (node (node (lf 12886196380) (lf 14362632278) (lf 12886196380) (lf 12886196380)) (node (lf 4362592287) (lf 138553498501216) (lf 4362592287) (lf 4362592287)) (node (lf 1728715) (lf 698136016963354636) (lf 1728715) (lf 1728715)) (node (lf 9372058511608756486326) (lf 828739306377019400) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 24741897609229) (lf 878307491996762156) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 963857187447881758) (lf 1646665) (lf 1646665)) (node (lf 843811) (lf 792718756500865044) (lf 843811) (lf 843811)) (node (lf 3195149) (lf 8707800028486463782924) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90119) (lf 3162391) (lf 6493992582353198022670) (lf 90119)) (node (lf 59926672416781) (lf 107213927071788) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933703852103) (lf 810742494416699432) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876163) (lf 137998641954836) (lf 1876163) (lf 1876163))) (node (node (lf 42334217674763) (lf 3211591) (lf 8707836070477622345764) (lf 42334217674763)) (node (lf 12953460911) (lf 1135023665269669972) (lf 12953460911) (lf 12953460911)) (node (lf 43435743043599) (lf 7527136367765052981292) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224444023324234301610) (lf 137999849914406) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1237015) (lf 3375481) (lf 1044943972181000260) (lf 1237015)) (node (lf 9076626847213796245654) (lf 112161863598126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511405016791359471638) (lf 7822338331533634011208) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986896979) (lf 129752774836292) (lf 7986896979) (lf 7986896979))) (node (node (lf 15033958556) (lf 15033172035) (lf 15033958556) (lf 15033958556)) (node (lf 4228243487) (lf 774704900767809564) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956932425629850) (lf 1130485979237498892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 206716105818216) (lf 828744803935240200) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 2483101701) (lf 3522847) (lf 972878684514615316) (lf 2483101701)) (node (lf 130303739076749) (lf 864790095440904244) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013063) (lf 900818886352863272) (lf 119311039013063) (lf 119311039013063)) (node (lf 7852630117) (lf 738675561106538518) (lf 7852630117) (lf 7852630117))) (node (node (lf 918828892453707908) (lf 3277139) (lf 8560262118987189125158) (lf 918828892453707908)) (node (lf 11363716799950764785700) (lf 116558702215196) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14027432137) (lf 7527091332868290822190) (lf 14027432137) (lf 14027432137)) (node (lf 16980484301) (lf 1130538757541249062) (lf 16980484301) (lf 16980484301))) (node (node (lf 117659959222418) (lf 3408255) (lf 9076861048134287851600) (lf 117659959222418)) (node (lf 1007679) (lf 139650057355316) (lf 1007679) (lf 1007679)) (node (lf 9076770979996205891734) (lf 1144030862041055310) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566517) (lf 1071965573368102982) (lf 8389566517) (lf 8389566517))) (node (node (lf 125905692565637) (lf 918841536836894748) (lf 125905692565637) (lf 125905692565637)) (node (lf 175926223028284) (lf 6715425576528734748700) (lf 175926223028284) (lf 175926223028284)) (node (lf 16980353237) (lf 1130522263121756172) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675216444) (lf 7674638242969750470664) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1543577607) (lf 3506479) (lf 1107986673470193686) (lf 1543577607)) (node (lf 91277957943850287122169894) (lf 918841539252813888) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663051) (lf 1144024264971190312) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 1130534358420930582) (lf 7047274567) (lf 7047274567))) (node (node (lf 3422724115) (lf 3318163) (lf 8707836077074692112432) (lf 3422724115)) (node (lf 134702322458773) (lf 123155906297886) (lf 134702322458773) (lf 134702322458773)) (node (lf 46734814781461) (lf 1144009971320078382) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114718443) (lf 1130534360165761072) (lf 17114718443) (lf 17114718443))) (node (node (lf 1269907) (lf 11544059948) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 138551351017536) (lf 2056363) (lf 2056363)) (node (lf 6510288969) (lf 1130485978969063432) (lf 6510288969) (lf 6510288969)) (node (lf 1135041811574325428) (lf 1062968269717995608) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 100067236438178) (lf 918821190502998046) (lf 100067236438178) (lf 100067236438178)) (node (lf 1597507) (lf 1134992876326469660) (lf 1597507) (lf 1597507)) (node (lf 8523603999) (lf 1130494775464869902) (lf 8523603999) (lf 8523603999)) (node (lf 2089185) (lf 8560181037701221892104) (lf 2089185) (lf 2089185)))) (node (node (node (lf 13422895236) (lf 3506491) (lf 9076590807967389319204) (lf 13422895236)) (node (lf 8781505959783715651750) (lf 954875276826345539) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 7084333445201925619756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 1130522264732368932) (lf 16577781927) (lf 16577781927))) (node (node (lf 5704491029) (lf 3309929) (lf 972891881070067792) (lf 5704491029)) (node (lf 101717107957911) (lf 95669054717996) (lf 101717107957911) (lf 101717107957911)) (node (lf 990910679573217428) (lf 9298077847537477845046) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1958065) (lf 138004548485228) (lf 1958065) (lf 1958065))) (node (node (lf 10551960982613777399822) (lf 13691543628) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559197) (lf 14362001486) (lf 12953559197) (lf 12953559197)) (node (lf 778323) (lf 1130522262853320712) (lf 778323) (lf 778323)) (node (lf 140204310421687) (lf 1099008061853302892) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3154468875) (lf 116561319460904) (lf 3154468875) (lf 3154468875)) (node (lf 47834057990151) (lf 810734799580200990) (lf 47834057990151) (lf 47834057990151)) (node (lf 15101321425) (lf 1071941932995690510) (lf 15101321425) (lf 15101321425)) (node (lf 3416479) (lf 7674638245168773726220) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 8560081961807954444302) (lf 1204357)) (node (lf 90671650296583557193433100) (lf 1135014320024813612) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166964745) (lf 918828887084204072) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892547) (lf 1130517865612050452) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049483) (lf 3342663) (lf 7674638259462424887334) (lf 95118293049483)) (node (lf 3691421747) (lf 1144031966183538774) (lf 3691421747) (lf 3691421747)) (node (lf 61028197523471) (lf 900814488709169196) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792429613) (lf 1130517866820010022) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5838725143) (lf 3506553) (lf 1098992666072973380) (lf 5838725143)) (node (lf 105565532897460) (lf 123156980039726) (lf 105565532897460) (lf 105565532897460)) (node (lf 122610110881991) (lf 1135017065582280776) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880275) (lf 134150821412932) (lf 16577880275) (lf 16577880275))) (node (node (lf 417827) (lf 16913031292) (lf 417827) (lf 417827)) (node (lf 12953575599) (lf 918820090991149084) (lf 12953575599) (lf 12953575599)) (node (lf 8389402717) (lf 1130494775330652172) (lf 8389402717) (lf 8389402717)) (node (lf 2056315) (lf 738665110243147784) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 9076861015148939018260) (lf 4630618117)) (node (lf 8707709976289488486540) (lf 954862087988478004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119310502125705) (lf 900819985864507432) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852564517) (lf 101165472858134) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961448981879698046982) (lf 3490133) (lf 1044936280431722544) (lf 9961448981879698046982)) (node (lf 101716973740181) (lf 139648446742556) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 864786791201767470) (lf 1728595) (lf 1728595)) (node (lf 130307497500845) (lf 138000521003056) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5972877333) (lf 3539327) (lf 9076897092324469669996) (lf 5972877333)) (node (lf 1548467) (lf 12214452278) (lf 1548467) (lf 1548467)) (node (lf 53332287348821) (lf 9372081013107238862932) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664576213) (lf 972891879123910736) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1026915284114751620) (lf 1134992876326379548) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691389105) (lf 7084369465202851627036) (lf 106115691389105) (lf 106115691389105)) (node (lf 16980353181) (lf 1130533258238197772) (lf 16980353181) (lf 16980353181)) (node (lf 16980549853) (lf 101164197117960) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 2617368583) (lf 3309873) (lf 828753601907441700) (lf 2617368583)) (node (lf 97318524510351) (lf 918844280247222307) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 1135019264605519912) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 1130494776941264932) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013707411) (lf 3490145) (lf 9076861030542101807152) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 11677319208) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610133) (lf 7527136372163099492404) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718383) (lf 1130538758212337712) (lf 17114718383) (lf 17114718383))) (node (node (lf 10478164998020038606868) (lf 12080930868) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575925) (lf 116561655005256) (lf 4362575925) (lf 4362575925)) (node (lf 123709622509781) (lf 1130494775062216712) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986896951) (lf 1130537661385048152) (lf 7986896951) (lf 7986896951))) (node (node (lf 26940786663461) (lf 1134993975838007326) (lf 26940786663461) (lf 26940786663461)) (node (lf 680003) (lf 900806791724859422) (lf 680003) (lf 680003)) (node (lf 17114587351) (lf 138001058480142) (lf 17114587351) (lf 17114587351)) (node (lf 2072769) (lf 8781587002582412951560) (lf 2072769) (lf 2072769)))) (node (node (node (lf 5033271307) (lf 3408193) (lf 1062950678135930916) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 1135019269370642508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629901) (lf 7895990184446622285868) (lf 130306960629901) (lf 130306960629901)) (node (lf 13282128667113555558440) (lf 1130533259848810532) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 99516339626131) (lf 3244397) (lf 1107999869891428432) (lf 99516339626131)) (node (lf 135802505339063) (lf 109962706092076) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269854716052) (lf 900825483825446976) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 15906709681) (lf 138005219573878) (lf 15906709681) (lf 15906709681))) (node (node (lf 14966579343) (lf 1335374) (lf 14966579343) (lf 14966579343)) (node (lf 12684992669) (lf 117661971955796) (lf 12684992669) (lf 12684992669)) (node (lf 1810635) (lf 1130533257969762312) (lf 1810635) (lf 1810635)) (node (lf 140204310192311) (lf 1108015258960576620) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15772000427) (lf 138551552344104) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 7527136360068471586846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101272273) (lf 1130538755930636302) (lf 15101272273) (lf 15101272273)) (node (lf 3547567) (lf 936849886958714892) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3440925) (lf 9076861011850404134926) (lf 1335435)) (node (lf 97318390292621) (lf 95662746656814) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120437257) (lf 1135001672419213352) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 1130531059751780372) (lf 1990851) (lf 1990851))) (node (node (lf 112710479093893) (lf 3457357) (lf 936849888703545382) (lf 112710479093893)) (node (lf 16308936883) (lf 94568469331996) (lf 16308936883) (lf 16308936883)) (node (lf 44535523156041) (lf 7822338316140471222316) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484331) (lf 1130531060959739942) (lf 16980484331) (lf 16980484331))) (node (node (lf 47832447049751) (lf 3375485) (lf 7969930297422576746566) (lf 47832447049751)) (node (lf 12886417588) (lf 105565196386356) (lf 12886417588) (lf 12886417588)) (node (lf 135804250415255) (lf 954875276826361932) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 936857584546742342) (lf 2007157) (lf 2007157))) (node (node (lf 1466531) (lf 89620666974236) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 6420241642551826022428) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 138001058463756) (lf 6241820701) (lf 6241820701)) (node (lf 1007723) (lf 6494001586253917896712) (lf 1007723) (lf 1007723)))) (node (node (node (lf 9463472261) (lf 3227943) (lf 828753600967917590) (lf 9463472261)) (node (lf 26941189316623) (lf 1008905283517022260) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035209) (lf 900825483422728232) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241445) (lf 1130512368188047382) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911371) (lf 3490135) (lf 972874282441408560) (lf 96217938911371)) (node (lf 134702322573461) (lf 98966650126366) (lf 134702322573461) (lf 134702322573461)) (node (lf 102158438002440724053245970) (lf 7896107279136445759534) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69826438324303) (lf 1130517867491098672) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 153937533648916) (lf 10940022812) (lf 153937533648916) (lf 153937533648916)) (node (lf 1564851) (lf 138550679928886) (lf 1564851) (lf 1564851)) (node (lf 6510288983) (lf 130852286586990) (lf 6510288983) (lf 6510288983)) (node (lf 139104664461493) (lf 1062963871671484496) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 30239724216359) (lf 774708756708950046) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559225) (lf 7527136358968959959068) (lf 12953559225) (lf 12953559225)) (node (lf 6510338127) (lf 1130537656284774412) (lf 6510338127) (lf 6510338127)) (node (lf 14093884496544902529118) (lf 1044936277747367944) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4765048839) (lf 3391797) (lf 828759099465662500) (lf 4765048839)) (node (lf 131403519221927) (lf 109964249645128) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551710789) (lf 1135023662652096552) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040927463) (lf 138001058660388) (lf 16040927463) (lf 16040927463))) (node (node (lf 1220629) (lf 3195235) (lf 127555697705028) (lf 1220629)) (node (lf 65424633258007) (lf 13422362664) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762089264516544363790356) (lf 7896125296833490157620) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040960233) (lf 138001998348358) (lf 16040960233) (lf 16040960233))) (node (node (lf 12684861581) (lf 12214362166) (lf 12684861581) (lf 12684861581)) (node (lf 4094074925) (lf 139651399532616) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627905638600) (lf 138001058430984) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 7986798679) (lf 1071984265065775208) (lf 7986798679) (lf 7986798679))) (node (node (lf 57727649128487) (lf 107213926793256) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115943860034904130) (lf 7822194193255813709854) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843297) (lf 1130512367651176462) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 6493992581253686394892) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13624254603) (lf 3522881) (lf 8707755005684329529380) (lf 13624254603)) (node (lf 35737416622121) (lf 116553870327875) (lf 35737416622121) (lf 35737416622121)) (node (lf 8707854109071898132620) (lf 7527082324569524437036) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 1130537657895387172) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670533) (lf 3211631) (lf 1108004267937939544) (lf 117108525670533)) (node (lf 100617327796375) (lf 117659287601196) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 9298077853035035983936) (lf 65426915254295) (lf 65426915254295)) (node (lf 1908945) (lf 114354578554907) (lf 1908945) (lf 1908945))) (node (node (lf 15100797085) (lf 14227767363) (lf 15100797085) (lf 15100797085)) (node (lf 1564735) (lf 123159664394326) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 1130537656016338952) (lf 1827019) (lf 1827019)) (node (lf 1144050111280234678) (lf 1108016360619688046) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8633859947400709554314) (lf 878297596391964716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 126457260597442) (lf 7822338308443889827870) (lf 126457260597442) (lf 126457260597442)) (node (lf 876645) (lf 1130493676355878932) (lf 876645) (lf 876645)) (node (lf 3227913) (lf 972854491232108556) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 873787397950750852) (lf 3408159) (lf 828752501322055700) (lf 873787397950750852)) (node (lf 97318390243469) (lf 1135002774548742190) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333810761) (lf 918829986595848232) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315726437) (lf 1130534358286712852) (lf 7315726437) (lf 7315726437))) (node (node (lf 918820095354028164) (lf 3211601) (lf 1098979475289178150) (lf 918820095354028164)) (node (lf 8929043885775664726162) (lf 105563585773596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396644407632502292552) (lf 1135001672419491884) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 130307900154029) (lf 1130534359494672422) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782145171) (lf 3506557) (lf 9076861042636729712710) (lf 118209782145171)) (node (lf 1007677) (lf 116560312827956) (lf 1007677) (lf 1007677)) (node (lf 135804116066455) (lf 9371900864724097204300) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415221) (lf 1044943975603830854) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88255274414891845003001860) (lf 810733699330375708) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325151) (lf 7527055294175667142684) (lf 17114325151) (lf 17114325151)) (node (lf 15101305045) (lf 1130512367516958732) (lf 15101305045) (lf 15101305045)) (node (lf 2056427) (lf 7969741112153366380552) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074117765) (lf 3391789) (lf 936849887629803542) (lf 11074117765)) (node (lf 61026049810447) (lf 954870335600754742) (lf 61026049810447) (lf 61026049810447)) (node (lf 1044949476249747592) (lf 954873077803057192) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1099008067021611172) (lf 1044920335768289302) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 11678236815) (lf 3440987) (lf 7969930285327948841008) (lf 11678236815)) (node (lf 101716973625493) (lf 112160789856286) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 9298077843139431333934) (lf 16309215443) (lf 16309215443)) (node (lf 69826438291503) (lf 1130531061630828592) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 237595) (lf 10603749406) (lf 237595) (lf 237595)) (node (lf 1466539) (lf 12885540928) (lf 1466539) (lf 1466539)) (node (lf 6510288981) (lf 1130481580922486792) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513980596) (lf 1130537660848177232) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 88859811084653856798556166) (lf 878300893987373086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953526449) (lf 7896125283639350624284) (lf 12953526449) (lf 12953526449)) (node (lf 8523604055) (lf 698140415144149006) (lf 8523604055) (lf 8523604055)) (node (lf 9408965512754617893054) (lf 972852292208853000) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9740205152082650513412) (lf 3506487) (lf 7969786163542802956324) (lf 9740205152082650513412)) (node (lf 131403384971407) (lf 112155421147171) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 1144037459110920232) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577847527) (lf 1130512369127571492) (lf 16577847527) (lf 16577847527))) (node (node (lf 29139004465171) (lf 3342691) (lf 972886383511928902) (lf 29139004465171)) (node (lf 11437512784544503578646) (lf 14362001448) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134704738771155) (lf 7527136373262611120182) (lf 134704738771155) (lf 134704738771155)) (node (lf 1958121) (lf 138003206307928) (lf 1958121) (lf 1958121))) (node (node (lf 1302559) (lf 13422362659) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 123158993305676) (lf 8389107757) (lf 8389107757)) (node (lf 778333) (lf 1130512367248523272) (lf 778333) (lf 778333)) (node (lf 69826975162455) (lf 1108013062084804712) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 57727112224777) (lf 109955994943523) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115943859833552900) (lf 783713201815928862) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348696) (lf 1044920335231418382) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227907) (lf 7969732107153134878732) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7453250302387237781643) (lf 3227973) (lf 8781587017975575740452) (lf 7453250302387237781643)) (node (lf 1369129474381430824) (lf 138551552344142) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 61028331806791) (lf 7527091331768779194412) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726059) (lf 1130500274633703462) (lf 15906726059) (lf 15906726059))) (node (node (lf 954848892909928580) (lf 3342703) (lf 1099009163311087726) (lf 954848892909928580)) (node (lf 135801968320663) (lf 98967723868206) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 1144019866924728384) (lf 65426780905495) (lf 65426780905495)) (node (lf 1071986469257216176) (lf 118757658394692) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 15033680028) (lf 14362001475) (lf 15033680028) (lf 15033680028)) (node (lf 8523358271) (lf 139653010145376) (lf 8523358271) (lf 8523358271)) (node (lf 2056403) (lf 1130481581190922252) (lf 2056403) (lf 2056403)) (node (lf 7986913385) (lf 7674476113383164837896) (lf 7986913385) (lf 7986913385))) (node (node (lf 59926403964965) (lf 900827139401121836) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453701) (lf 1134993975838097438) (lf 44535120453701) (lf 44535120453701)) (node (lf 106994141370981130044981282) (lf 1130500273425743892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 8707836057283482812428) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 548871) (lf 3277079) (lf 7674584203072756809742) (lf 548871)) (node (lf 33538124849165) (lf 954870334929666092) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729796874311) (lf 819749693805658152) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876131) (lf 891797948303196180) (lf 1876131) (lf 1876131))) (node (node (lf 42333143932933) (lf 3227975) (lf 8781713118765142343716) (lf 42333143932933)) (node (lf 12953460909) (lf 1135023667417153620) (lf 12953460909) (lf 12953460909)) (node (lf 61028197556239) (lf 864785691690139692) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941613) (lf 891803996086911014) (lf 1941613) (lf 1941613))) (node (node (lf 2080563219) (lf 3408249) (lf 972891874627551300) (lf 2080563219)) (node (lf 9076653869361651826838) (lf 11677581358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215052822) (lf 9298077857433082495048) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896691) (lf 138004547862596) (lf 16577896691) (lf 16577896691))) (node (node (lf 303139) (lf 15033983072) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 810733698323644444) (lf 8523341871) (lf 8523341871)) (node (lf 1810525) (lf 738675560435449868) (lf 1810525) (lf 1810525)) (node (lf 206716105818200) (lf 7674521149379438624776) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 1044936278552674324) (lf 4630585349)) (node (lf 6936768500368374268044) (lf 918833285130903604) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035271) (lf 918833285130780712) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 1130493676490096662) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3375445) (lf 9076861025044543668262) (lf 1171471)) (node (lf 11363716799950764785684) (lf 117658213859356) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 15101206733) (lf 819750794927980590) (lf 15101206733) (lf 15101206733)) (node (lf 16980484269) (lf 101166882185264) (lf 16980484269) (lf 16980484269))) (node (node (lf 117659959279767) (lf 3441023) (lf 9076861052532334362712) (lf 117659959279767)) (node (lf 417835) (lf 105565330604086) (lf 417835) (lf 417835)) (node (lf 9076798002144061472918) (lf 1144052852273938510) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852433461) (lf 1130534361642156102) (lf 7852433461) (lf 7852433461))) (node (node (lf 125906229436549) (lf 954852741669879836) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702576) (lf 7527082315773431414812) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832803997) (lf 1044920335097200652) (lf 14832803997) (lf 14832803997)) (node (lf 14020088513050138345532) (lf 7969786148149640167432) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2617319431) (lf 3178801) (lf 7969930271034297679894) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 1135012670153392192) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302231115) (lf 112155421147176) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 1098963531296833558) (lf 7047274535) (lf 7047274535))) (node (node (lf 5570207763) (lf 3375457) (lf 9076770958549554233392) (lf 5570207763)) (node (lf 6936804533563976614036) (lf 138549069316126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51133264076869) (lf 9371900848231422787630) (lf 51133264076869) (lf 51133264076869)) (node (lf 16040943791) (lf 1098975076504469552) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269899) (lf 13087637548) (lf 1269899) (lf 1269899)) (node (lf 2056347) (lf 139650862661696) (lf 2056347) (lf 2056347)) (node (lf 6510288969) (lf 738675560167014408) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 1130533263338471512) (lf 2023543) (lf 2023543))) (node (node (lf 126455515504802) (lf 918841536971112478) (lf 126455515504802) (lf 126455515504802)) (node (lf 565315) (lf 1144000075715428380) (lf 565315) (lf 565315)) (node (lf 15101321431) (lf 792718756098211854) (lf 15101321431) (lf 15101321431)) (node (lf 2089153) (lf 7969930263337716285448) (lf 2089153) (lf 2089153)))) (node (node (node (lf 1638537) (lf 3522875) (lf 936849888569327652) (lf 1638537)) (node (lf 8781442908838841073806) (lf 954875284275494988) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082829) (lf 7527055302971760164908) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503777959) (lf 1044925283906158628) (lf 15503777959) (lf 15503777959))) (node (node (lf 5704687637) (lf 3342697) (lf 1044949475108126800) (lf 5704687637)) (node (lf 135802102669491) (lf 98967589650476) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 9371864823832450269238) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16040730801) (lf 130854233006190) (lf 16040730801) (lf 16040730801))) (node (node (lf 10671546511) (lf 13690830915) (lf 10671546511) (lf 10671546511)) (node (lf 12685058221) (lf 15033172046) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608356753915930) (lf 1044920334828765192) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805995245751) (lf 1130537662727225452) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7181033515) (lf 123151745089571) (lf 7181033515) (lf 7181033515)) (node (lf 98531217821735768226848834) (lf 9297969747952281223198) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1843423) (lf 1130534357884059662) (lf 1843423) (lf 1843423)) (node (lf 3449251) (lf 7969786150348663422988) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 936849887092932622) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 1144021519279570988) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259986953) (lf 94563234840616) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892515) (lf 972862741596012564) (lf 1892515) (lf 1892515))) (node (node (lf 112710479093899) (lf 3244363) (lf 7969786164642314584102) (lf 112710479093899)) (node (lf 92487031301390908245950482) (lf 1144052854756982908) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100948774286038799349235726) (lf 7822320301741961707564) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 972868789379727398) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5838659591) (lf 3539321) (lf 1044953867785797700) (lf 5838659591)) (node (lf 105565532897460) (lf 138550143057966) (lf 105565532897460) (lf 105565532897460)) (node (lf 122610110881943) (lf 1144024264971239496) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880243) (lf 138005084799044) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351843) (lf 17046986878) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 954848888546983964) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 792718755963994124) (lf 6510321693) (lf 6510321693)) (node (lf 1024123) (lf 7674584199774221926408) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 6493992586751244533782) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 954862082686738484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 918834384642424872) (lf 128106595147913) (lf 128106595147913)) (node (lf 6778560549) (lf 138001058545686) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961593097067773902854) (lf 3359063) (lf 1062950678941237296) (lf 9961593097067773902854)) (node (lf 134702591025331) (lf 10603528222) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839167571) (lf 9298023799943902789678) (lf 5839167571) (lf 5839167571)) (node (lf 139104127393965) (lf 891809493645049904) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5972877321) (lf 13086556195) (lf 5972877321) (lf 5972877321)) (node (lf 1548459) (lf 116560447045686) (lf 1548459) (lf 1548459)) (node (lf 5973401685) (lf 90170356359204) (lf 5973401685) (lf 5973401685)) (node (lf 139104664576181) (lf 1130522267685158992) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1026919682161262724) (lf 1135014318951071772) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575609) (lf 7527091322972686172188) (lf 12953575609) (lf 12953575609)) (node (lf 9298167940976408625308) (lf 1071941932861472780) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9335178535360133824700) (lf 891813890416492552) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764852231) (lf 3277107) (lf 7674593222366639472676) (lf 4764852231)) (node (lf 131403519221931) (lf 918844280247222339) (lf 131403519221931) (lf 131403519221931)) (node (lf 15772246155) (lf 1144026463994478632) (lf 15772246155) (lf 15772246155)) (node (lf 7986798663) (lf 792723704772952100) (lf 7986798663) (lf 7986798663))) (node (node (lf 12013723795) (lf 3514795) (lf 108863999754308) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 12080021544) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51132995510293) (lf 7527172400960118521908) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203773485231) (lf 12349300804) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10478164998020038606860) (lf 12080144436) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575917) (lf 117661166649416) (lf 4362575917) (lf 4362575917)) (node (lf 119311441764553) (lf 792718755695558664) (lf 119311441764553) (lf 119311441764553)) (node (lf 8523800679) (lf 1130538760896692312) (lf 8523800679) (lf 8523800679))) (node (node (lf 22542605918217) (lf 1135014319085289502) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 6641602572536254922782) (lf 1630403) (lf 1630403)) (node (lf 14967038111) (lf 85221681168398) (lf 14967038111) (lf 14967038111)) (node (lf 16980385985) (lf 8560262102494514708488) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 5033287691) (lf 3440961) (lf 1071957877390688292) (lf 5033287691)) (node (lf 1450033) (lf 1144026466477916236) (lf 1450033) (lf 1450033)) (node (lf 1062970472298815690) (lf 9297942734051098345516) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15638257865) (lf 1071946881670430756) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108525670547) (lf 3309933) (lf 1044953873154637912) (lf 117108525670547)) (node (lf 101717107859607) (lf 112161729380396) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 918839882334961728) (lf 1761367) (lf 1761367)) (node (lf 1941713) (lf 108856349327387) (lf 1941713) (lf 1941713))) (node (node (lf 105014031999119) (lf 639043) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091053) (lf 123159530176596) (lf 16980091053) (lf 16980091053)) (node (lf 2056413) (lf 1071941932593037320) (lf 2056413) (lf 2056413)) (node (lf 135805189939383) (lf 1130538762238869612) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11745452171) (lf 139648916504616) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 864777995108745246) (lf 127008023060679) (lf 127008023060679)) (node (lf 1843417) (lf 698140415546802196) (lf 1843417) (lf 1843417)) (node (lf 3383707) (lf 972878683977744396) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597579) (lf 3490077) (lf 828744804740546580) (lf 1597579)) (node (lf 95119232770189) (lf 107214061289518) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745221) (lf 1144008871808172072) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990819) (lf 1062934734143586324) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835717) (lf 3359055) (lf 972878685722574886) (lf 112711552835717)) (node (lf 12282388627) (lf 95667980976156) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412365) (lf 7896125292435443646508) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906726093) (lf 1062940781927301158) (lf 15906726093) (lf 15906726093))) (node (node (lf 84023517546408279781031942) (lf 3391869) (lf 8560226107782356140102) (lf 84023517546408279781031942)) (node (lf 516157) (lf 109963242962996) (lf 516157) (lf 516157)) (node (lf 135804116164807) (lf 1135019264605536332) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389566579) (lf 1130517868967493702) (lf 8389566579) (lf 8389566579))) (node (node (lf 1351717) (lf 878296495806578716) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 6641602571436743295004) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 85221546950668) (lf 8389369933) (lf 8389369933)) (node (lf 2072827) (lf 828753600028393480) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 7969786155846221561878) (lf 10000343173)) (node (lf 61026184060967) (lf 1135006073083625524) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906121) (lf 918839882200645672) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443613413) (lf 936833944711200790) (lf 16443613413) (lf 16443613413))) (node (node (lf 95668115988618) (lf 3539287) (lf 1071953475719954480) (lf 95668115988618)) (node (lf 103916265447589) (lf 100066161770526) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 918829986730311726) (lf 14430150867) (lf 14430150867)) (node (lf 69826438324271) (lf 972874286937866288) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 153937533648904) (lf 10469531676) (lf 153937533648904) (lf 153937533648904)) (node (lf 1564843) (lf 139650191573046) (lf 1564843) (lf 1564843)) (node (lf 5973401673) (lf 698134917183275016) (lf 5973401673) (lf 5973401673)) (node (lf 139104664330421) (lf 1130533262801600592) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 30239724199943) (lf 878296495940796446) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953559225) (lf 9371810766343270563868) (lf 12953559225) (lf 12953559225)) (node (lf 8523620447) (lf 1107970729880502284) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902398014) (lf 1107986672530669576) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1122313) (lf 3424565) (lf 792723698934480932) (lf 1122313)) (node (lf 131403519221903) (lf 954873085252239432) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551710733) (lf 1144030862041055272) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577798375) (lf 90170355908644) (lf 16577798375) (lf 16577798375))) (node (node (lf 1946329107) (lf 3228003) (lf 129754720993348) (lf 1946329107)) (node (lf 65424633159703) (lf 13690830888) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 9298077846437966217268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1958125) (lf 114361558589520) (lf 1958125) (lf 1958125))) (node (node (lf 14832345229) (lf 12886237248) (lf 14832345229) (lf 14832345229)) (node (lf 4094074909) (lf 13690847308) (lf 4094074909) (lf 4094074909)) (node (lf 123159866687700) (lf 85221278515208) (lf 123159866687700) (lf 123159866687700)) (node (lf 7986667575) (lf 1130534363923857512) (lf 7986667575) (lf 7986667575))) (node (node (lf 57727112241161) (lf 95668450738216) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926090784102505085681668) (lf 7895981169550786134046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018385) (lf 936833944174329870) (lf 53332690018385) (lf 53332690018385)) (node (lf 3187075) (lf 828752500785184780) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476787339) (lf 3547567) (lf 7969930278730879074340) (lf 11476787339)) (node (lf 35737416605737) (lf 116561319460942) (lf 35737416605737) (lf 35737416605737)) (node (lf 1062970472097464460) (lf 7822230229749414133804) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449960523) (lf 1107975678689460260) (lf 7449960523) (lf 7449960523))) (node (node (lf 117110136348821) (lf 3244399) (lf 1071984267011932264) (lf 117110136348821)) (node (lf 135801968418983) (lf 123156845821996) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003847) (lf 9371864829330008408128) (lf 65426781003847) (lf 65426781003847)) (node (lf 1908913) (lf 114359611818052) (lf 1908913) (lf 1908913))) (node (node (lf 15101075615) (lf 14228676692) (lf 15101075615) (lf 15101075615)) (node (lf 4362592311) (lf 138552827412566) (lf 4362592311) (lf 4362592311)) (node (lf 2056415) (lf 1107970729612066824) (lf 2056415) (lf 2056415)) (node (lf 1112522164304265398) (lf 1130538762373087342) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1417261) (lf 810742501865848876) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789314) (lf 9298077834343338311710) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 876647) (lf 747682760227078164) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 8707754992490189996044) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1089541) (lf 3440927) (lf 7674584206371291693076) (lf 1089541)) (node (lf 130304007577765) (lf 1135014320159031342) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933703852041) (lf 95662746484776) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852597349) (lf 1098963531162615828) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891447050372) (lf 3244369) (lf 1107986674543935526) (lf 918828891447050372)) (node (lf 1482805) (lf 109961632350236) (lf 1482805) (lf 1482805)) (node (lf 1513254010252525640) (lf 1144008871808450604) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16980484325) (lf 1098969578946330662) (lf 16980484325) (lf 16980484325))) (node (node (lf 118209782210711) (lf 3539325) (lf 8560262142076933308496) (lf 118209782210711)) (node (lf 516147) (lf 117659824472116) (lf 516147) (lf 516147)) (node (lf 9076798002144061571270) (lf 9298122895628379537484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 64329148440629) (lf 1130531063107223622) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 88255274414894044026257412) (lf 819740898585133084) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 783712102304301084) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 936833944040112140) (lf 15101305037) (lf 15101305037)) (node (lf 2072701) (lf 9002758780282980319240) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074183301) (lf 3457325) (lf 972878684648833046) (lf 11074183301)) (node (lf 34637770711055) (lf 1135007172595253302) (lf 34637770711055) (lf 34637770711055)) (node (lf 1044953874296258696) (lf 963880277192015912) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1892455) (lf 1130531059885998102) (lf 1892455) (lf 1892455))) (node (node (lf 95668115988618) (lf 3473755) (lf 8560226095687728234544) (lf 95668115988618)) (node (lf 134702591025317) (lf 10603839518) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 9371864819434403758126) (lf 14430134419) (lf 14430134419)) (node (lf 69826438094895) (lf 1062946279485440048) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 253979) (lf 13087522846) (lf 253979) (lf 253979)) (node (lf 1466523) (lf 116561118134336) (lf 1466523) (lf 1466523)) (node (lf 6510288981) (lf 698139315229851656) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513849524) (lf 1130538760359821392) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 88859811120682653817520134) (lf 819744752982736926) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953526449) (lf 9298077833243826683932) (lf 12953526449) (lf 12953526449)) (node (lf 6376054815) (lf 738675560569667598) (lf 6376054815) (lf 6376054815)) (node (lf 2089213) (lf 1044909887320522760) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1122436) (lf 3359035) (lf 8560081973902582349860) (lf 1122436)) (node (lf 131403384938639) (lf 112155421147203) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 1144052852273938472) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911047) (lf 936838892849070116) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190509587) (lf 3178857) (lf 1044943977549987910) (lf 46731190509587)) (node (lf 11437512780695877238806) (lf 15033172008) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 134705007239381) (lf 864791189248278582) (lf 134705007239381) (lf 134705007239381)) (node (lf 16040927441) (lf 127555698122856) (lf 16040927441) (lf 16040927441))) (node (node (lf 10551816850382935736334) (lf 13423108168) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107741) (lf 138552156323916) (lf 8389107741) (lf 8389107741)) (node (lf 761939) (lf 936833943771676680) (lf 761939) (lf 761939)) (node (lf 69826975031351) (lf 1130538761970434152) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 57727649128457) (lf 109964249595944) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 9297942726354516951070) (lf 1630279) (lf 1630279)) (node (lf 1585320401457348688) (lf 1130531059349127182) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293443) (lf 8781388846397831544844) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1155085) (lf 3293509) (lf 9002947946860493013028) (lf 1155085)) (node (lf 1369129474381414440) (lf 139646433083459) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 44535523106831) (lf 819749695416352812) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943819) (lf 101166211096614) (lf 16040943819) (lf 16040943819))) (node (node (lf 954862087519248530) (lf 3482023) (lf 1108019661100728436) (lf 954862087519248530)) (node (lf 7010591510958326464662) (lf 100067235512366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 9298113881832055013440) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1990771) (lf 138003205521476) (lf 1990771) (lf 1990771))) (node (node (lf 123158188507292) (lf 14362894422) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228309039) (lf 139654889193596) (lf 4228309039) (lf 4228309039)) (node (lf 1728667) (lf 698139315498287116) (lf 1728667) (lf 1728667)) (node (lf 7986913369) (lf 7674485120582419595272) (lf 7986913369) (lf 7986913369))) (node (node (lf 59926403964941) (lf 918828892922937388) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933166964805) (lf 1144001175227056158) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892581) (lf 101165472841748) (lf 1892581) (lf 1892581)) (node (lf 3162383) (lf 8781713105571002810380) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p39236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dda966c233017d4b2e02e92c9804e41c2963c88b256606f2962d1f9025e40ca961c15100760292960c3c90c9e13c41f652bf8256407a95ec5ef0aad0886110821506914aee2f78558a573465444252b789c20b0408052b5877a0c4a959c8c5106d47862ba846e8a1f0e548f0450b8a1e142c2c252b1a44e237a957c2f321014ab611b81bc8ae7184439d4527878e18ac26483da8a4b14942b98526a55712dc29152a989960f6a953c03b02a249a2952c2d7251d4a8e1de817aa5431e0c83382c120fd4a7e01280211fb54a7632784fd07d90c1e46287f6860b0c1419a8306a53700d493a52998c6619ca94bc04b00d60022947c189251d4a5641a92939206200a1fbc51307ed4a460068120a51f191c02881be87e30f3c1f842d1886e019a166c2d1065a0b3263cc353069a0d3c63c528d806a017a945c18f007a06a2944c37b0b7248423a2c0cb01f51cfe3a286030e7d4a1e251859f08f120fe47f883ea50b078c123528380e2026a940c119019e0b3c187527f87260bfa93ec0cb024549ee43488e68337061c015820b033549e60658100a4ef03dc165527580e2027a939c7990f2e1f4a3bcc7070e811dd63ba860b0ef149c60c881cb8cca072a906c38d241949be05d81eb00e208ba433c32910ee219a42dc90b10b549b632e87bb0ee549ae3b9877105fa1482934c0710139499e0a381410139499625c8712a4c701c405c5261832607ac00e52458092491292fc65324bb0f241f5525b879201541f6525985220d2292bc1910cc2186292ac8750fe1494e33081c6a4a308d4583524fa49e2c8c3918b1ca49f1c943938b7090530174414924d92261fca425c9031095492e33681bd249321d446f48479222211a923d227113549161e483eb2487017444189110fe149063be8f3ea47f07a4131523d81d648ee3918e20a473134c48d88ab921622aa91bc6190f361c342c25235879206244188883037e1d5c1f65233865221ac491885ea4630de41d149178b3648c43f2c9170fca23242ee52318b361e82917c91b12131e1c3f3c7e7121148b61a987a2a45716343d05229878e0f621f3c3c907cd489e48888828fc71f8c4405225830e066a3d1c78f0f45488e3c783590f451c263cd8708a4430f1c310841307b11c263848584814b032c07e40a18142002c0525211a422177290fc5a308e1487609f83810216058a90dc13f070a02ac0b251e586f2479290cc7330e5a186290bc7910ea21ed290ac35d0d1e1e9a909c5df24230e9c907c8cd119e21ca906c1e9050209a2905c5890a761762904c503240f462c40f40ff81fe00340815205831e00e431d82bf035d1f6e00487db0fb1480e33f8450a403177c3dc91ff9242231a8fec90b101947ae2f6851323d50fe61e7851d0cc60fe28fdc623033547e60c891f8a39b0f3c8e651f985de07228fbc1910cb6071a8fac2fd23a947ce0b391f1824647be00980b8a3db060c2d0817aa3d710942ac51e985320d228f3c291060147961a983a6a3c74394873878121d947862f78182a3bf032c09247bd8f321ef28eec4b70b0923ce48888f29bcb379c6f2858490ff231443f51db8242004c05b51d9922620a28ebc167017947563838776a3a70a7c18751d1884e473e32c91c2a39b144c21283f6a39703341a451c9807e0b1408051bf82ce46fa417c7e3105d01f60a3807c849709441258348a38f460c1ed51c580f202e21f9c3cf07e5470e1e783f4a383197c8ddc66704c946be1e791ba903746bc40d48218d6609a23f4c7e910411e863c787a0a37f02e40098120a37b1e640e586610cca1ef28ddc66707e946e633281c8a36f06440e551b5819e04828d9c0cb024146c60a48184a35f248c46351ad81ea03bc00e51ab83d209a28d4c5a309c9469e33191a5879e0fe28d1c3cf0cce0fe28d0c1910cce072a8c7c6a9231d467e2cf84a308e1467625b84eaa33721f43fec9030ff9225e491889691db240c47651998e0e1cea8cbc59f08e14656489887aa327199c0e4519191da240c43e48af924622ba8c7c4a508e5226640988c88fd31fa444c483d923220f28c6d143119122d646788b4a3171f9c459485d916a233c42e518990fe231441651878b5211da8c2c36322d5460e43d891311c146060a18147017145fe39283590f49215e42b890b123545f60f48264a2f70eac48e517980fe1a1c8b551778cba1dca8bac0f909d945ce4908914a2c70d5c8b15171861245be19e826ca2db064c0ca8348a2d707a41165169889a16128b3c79706de1abc3d748d38f1e234a8b2c00b0171458e3c7859b0e4a1e928b0d14b0749457e43688139232204a8aed14b0745456e1b3822699230d4c1a78c90a2b321b442ac91910a9455e1e883d30b09455623385848a5f14bc25784d6a2a7035438a84e6a2a30a448a7c1e906ce0d228a6c13d0b3605328a5d14310d91fbe3f788af0a05452614682dc91a7166c3d24875922220c23f6c7ed10e91f5e3eb88d30bf9210e47f88429083248c4205147819600728a2c4b709cd450e48c8916a28321ac89fc923103544f64958823919e208a490c923124144ee03f822ca2730d9c11451378bfa237c48888d2902f0e9c3f5c921124621aa1d5c7eb102d0ea61d58317075144d609e858f06a20532899c13f0b720dec0b145e3889611ba2f0c5e30aba1782898c377075144be34283430b09) (ReplayFast.packedGroup 6 0x61295ec3c707b5471e994904f1f1e04ac80f81030c8e471c95e53299f1e419c95f82ad20b6398472f81910cce464c0e3812b05e20b8c125901f2102054c99482b901fd06fe0c481bea57f3e3c839804920ce040c32283c9265a13bc1f6888b118a20dc156905b257e0efc9a3904f031206f42f7818302ce401c12086e520f94afe7c7906702060ab482d9033269642043be907f077e0c5416092bea69740cc7c790730092419c081864507924cb427783ed111623144728837055a416c96f904f031206fc169812b203e0ef418782c120fe4d2630f866ca5bf064496f534785de0c4a963c18926260904963533d8f761dc299dc7b10ee91bfe1298255200e4c4c83e46518c6e1bfa156cf8f055a4cec277865120e64ba6081812f2066147497446518206108c0ef83c90c8a01241f6888312221fc43c1865120fd4cee0818f8f055a419c98ec12f206604c480f91df05e64ba63c09080a593064499d52ad89e60fb21dac18925590ab696490771f1e419c15685110a264204819812b2682407a156d077055a0fec95d42ada59241dc7c792e9203e0ab4289931c855b3e3c83b92c925d2407c83393010046040c0ef812b20664aec1569081076a0172980c047267a064482743b5a6021fe2156c663055a0bcc1da8311024a475406782cea60321a44739300a68b06441789192917b13fc2b388b39166242c45e52e9a59241dc83392e90a224d0e840934182061df483f933f85824c9e1e08314a5d341dc83392e925914c0608181df264d4ba608191a50c1617fc331930125d2420299ec047008a413c819933b85de464a99cc64725a14cde03a8584a66b138495e53338c424cc6320866ca5934b2483b532f87820ab2964c10320e63e3c024866b087a4b2296fc66525bd4cb6081866b087a4aea995c8e50fef23143fb805ca653040c27092e98efa41fa8e3c10309824ba4838866d078e009c8e352c9a5764b2408190730c8a0f2420784ef07da220c48887f103be0172993c10320e218841fd92ef8c8619b293dc7f924f619b283cd27b0ff1146e28d92ee91eb1fdc13d88c51099235632c82d1879e0b42273c6750d8617f447a891311a90fd62d184e685a30fec1fa410385a2040c1fd91cf20f148062db9200a64b0524990c39f02f523ae48988ea85a341cc08182d120ee0ffc83847ff92221ffa47bc90311ed0b4683c82d126414c8e102862708c24bfa990cf8f0206100c8384831906209ea98fc23304f5476e0c492db037a0b4c11991daa63b04ac819531b80164bda42fc92310be0ca298cc45325f54b460c481d325a10b9e0c482d305ce0c2c0e0823305114c5e3838770a62b123498593138c96123492e52af806e0182081c1031f1e41e495792eb879e196421783f489db06448c944e989d215ac27652afa0e60f240818f8f20f2419c989903325b2413c02a865300ce10dc83b907100be003400f8037255e407c1f684cb110a244c43d92eb07b54c4e033843720ee4c460969310a55f13bc27892af02494c4680f930f806e017a986d25d261702c49498886908f18640f886c704d120c64238830a6130cbc1315307806a0182402c91110094ba627092e920e14c1615c8314a60714541798126a6030b042708740855b0bcc1894215877a08540a8817b062a0c4c1ca82b9055a0d2297fc6750d254bf616080fea5f7054404e42e785ce0bb411052f982a205ea1fbc659079e10ac1fb52f782ce02e297ac25323ed4bce306860f00394ace959888aa5e3059c93152ef8a2e1612976c23301754b9e0a8803b0139040e83c92e702054bae31386e920f54ba6315907ea583012496042fb85ee0bec1a452e78dd241ec31390708ca301740978131003e4a7c8339033203e05441608744820741e432886e902054b1648988d50bf9040e973810325d24b1295ac2f325694ba696e8103a0e6419c83d810325cf413c0e986f720b54b5e03880ba842b00ec0a88073042a026a081c0490792064432d91f90392071c81982f105d2420494e8885122621ec1e492c90256407c96b90711cc2397c1ec845308c23f6c01d8151020603f48a8801301454b9611b86c2a5bf0bc40e452cb878e009c1ed4651a0f21ba432852798a2a477a37fc7070f561cea328d07920f61bfc96e907725ca413c023906725961fcc489887b0ca241c41e3802707b60f6429384cb25be1304230907f203e42047ed82c105ae00ec93c9032a5bf0f1c96f4651808e06243f987f71226231443d8837037e17e4328908120e24b7e01383db0a4e132c96f907f0582407a972d2dd258b41dc32c92c520cd4b8e0f88348a49b493443d52e1804e149a96fc02707b6149c260907f0c661de296ec659079e10ac1fa46ffa0f641e437f9072a5b7062432981bea5b3196c8fc52d58f7641f237fc049259201743fc8869111a0f2437f904f25aa420494e90330cb647e483352d789820f6c83852d58dfe413c96a82f120cd4b5632d92d38322072237fc0492592017437f90810ca606241e487f30ff21fdc4898869118a2354446883707da06fc3ad85fd0cea4b4a37fc0492596194c0c487f70dfe231496a905aa59f4ad482d46ff8cae194c0c483c90fe61fe43fb891310d2231437088d5111a20dc83e92cf0cea1bfc2fe52d5906e06f411b92d38dba41f2968c23503794b3e1e481890ca606fc1f682d309de)) (q (ReplayFast.packedGroup 6 0x11fc92e4839809e4c4a406c05525b5201e20692c09007064492947d98f3649920cdc62903351ebe02a925e8f5b0f4490147138b86486a069c14501a51b6e3cd871283eb064c0fa41c78322071a228c3d108a1056e0a0815a8363063c0d841af831e06ba0d5c18f035506b60c781ac838b06440e246858f3a1a1214ec195053906a60c781a882e3050c0b8450f8f2e1eba285c35f11a50bb62d491668207013c02a900281b70cf419b83008167040c83980db01660bb402790072636017a081c0b305da040c83b842d253d040e17681030f021e0c833908120fe0f6e28e866305e64752118c19104a6071a115c22b065e08c2176c0b305da0f6c83b850f0a16036a287c0b307b641dc176903300a641cc285c667085a470a1edc0b3262240ca176d033209e0bb483b812d203e4c3c05943d98ace0ca498288c0876f105c95442ed8166014406d842d00ce02ca173c03125510b960a880fb0026026a157c1d51165072632f91c281b7040c839926d05ce41cc081906701b641dc3c08783210241fc96f82f30e0e23f482740dba0ce040c17382af20b64ad4840877d20fe02cc1df831505760c4c17282eb0392413c0c49279203e41c495690730792017c36d80350dca401c7ed907d262601ac442891301b50abe956810320e6191417690810392413c0ea92351222237c33641c985ce419c93c901f02061df483f907100624ab483983c91cc2397c0c8930105de22141898311038a072448983af076e0abc305860d0bfe182443d834907b60f640f788030982114c39d84510f5a142a176d2ad20ce0b9c08190730c8a4b7c28a82f3209e1dd40ea88b325a90b9e081907324da40cc3ec901f025a41dc83388e720b60ef418983150522201c173850f06110b9e81987d9203e419c096907711ce416c40683bd062a0c4c14882ed05ce1b6c803480d877a4ca418a46db9cc2397c1a4824d26050b9e72f8e6120661f6480f906711ce416c1de83150626201c827818920e200c495680c3020641cc32283c90db621a43f08839252e0b9c7ed46dba0e60f24446888126260f6483e91b50db5201e81987d9203e419c473905b077a0c4c169812d20ee030c839930125be222484088f909fa201c08b85ef1019239e81987d9203e04b483b92ad20ce030c83988e7209e4c0496f8889210223e427e88070bde0f0418982d3022e20360ae81828fb31f6482d890b101a41da485c10325424adc833480d8fb2416c05990670a56035402b83bd02722034485886f119617841d485ef16851f6683981030fb249b620090708fb340cc08187d9209e49b4473d0730206075432283c911ce21a441c92db02220fb444588c511ca4afa3ecd06725be4d0a06dc03110f61f641ed80db001145461c99150a60b233c4325301a5be420408190730c8a0f241f6929d09de40cc1778802a57f040c32292bea59f21a441c52bf83aa19b295bc3bf062949e605980370206032c95b907f0efa42041799278a0f70e5418946db8db641ea958c2e306914ab6081926d8c4241c247ec10324da41f496781890c8a0f240ea8237116606f42fa883910d2223447e83ed0d8213bc99d524b80be46e600580baa36b02cc230928d1fb53e3e32e933c91cf040c32288e70cd922ce0c482372495220e924866c900702cc37fc125099f003402f43eb80620f244198839122621a443d888d07d5131601883c911c2237c489891110f6220c1f5c3d907b60fb41f584cf098a16ec22385671166140a1d9c19105fa46e2156d16500bd0946958866c81673e3c83380b300924c0483942218886470a059cf8f02064ab483382ad20b6397c73081d7209e02cc33392e907664b24819812b260a407a059cf8f02064ab483380b3203e075c82782ad20b60ef499690812682419a059cf8f020641cc32283c9081e1bfc27783ed110e240c40192ad03ae413c0c89067055a416c7308e5f257e40cc17791f9038a1984119825104a641f4803848d016602c40ae806900d60ef494891b51fb60c34125822106d2026a37fc1031f1e41cc20792ad03ae413c0c89067055a416c98e82ef0392071433082530dfe41f48038887091a240c40182ad20b6040c7c792ad03ae413c0c8906705de071412990070466049c0ae80b2a65b0bc418941cb83220bc40e5531da06641cc0818f8f081e4ab483381d7209e4b7c84084fd0cd610f45a7530380ee02ea974c1910392071c171824aa57f04ac7c752ad9f1e040c3f1841b20e14a7e28992baa3bf2324454c91911511f8e94f91df0fc641dc9748f8ea5530f1c31092a8a53f477c27787e320ee3e3c08190730792191402483ed110a244c43d810320e21884013854307b54a068af83a0a3bf419c3f190771f1e4c7408151c787924ab28c9c66505e247523f1c1031f1e1f8c95f85112102144c8199067055a416c7308e5f0efa41fc8c9904f254a20cc489887b0256407c27082c10e7e03fc3d5815120e241ec7ed929f078e188423083d8a3270efc0c886672326071c171824b05760c523f1d2bf1f1e419c98092bf238e40cc83382ad20b63e3c08191df2102190c3be907f077e4d1c8278189266a407c94080230cbe41f42f791f30aae401c260824120e206f41e3862110721f8c1ed5281a34a4afa8efd2bf238e40cc83382ad20b6198c98182f323aa477c09283bf061e4a04994c5ef06d2) (q (ReplayFast.packedGroup 6 0x1174033924710f643341fd842d086e4474894805303aa401c9a190a6a36f400487d924710f64334889806707f610b42198437223a4494894864508ba23fc43e8fdb113e075424f90a708fa11fc177912b236e40529a6c49308ba11cc606425184a249729a5d229268f460c33652b380e24aca015c02b040248929a1c47d08fe44ac9569014a68318ec0d7533d8bfe470a98ec36722d54bb631a81aca56f2204417819ca48f449c43d90cd248e4c7488e92b7256a422402f801f006e00d4889902d20020ffc265820125d94cee26592bca56f21ec86692b703b607348949339a14e4cd696c90faa63b449c43d90cd00be007c01c8037006a444c844902d2002132c100931d04024ca48e79128a653076c20b92eca63b21ec86683fb085e4bb40ed91288447088c0d4531389e610141f6531180720182985c03904554bb6317922523124af295cc65b0c6a492e96981c7035e45440d65247a092449c096930f205921ee968887b214e2374895924b202a491c88e804f107212344428887232a4a4c946900100d64ae489280b1046647dc89488ff22254ae695c9127258310cc03352b990f6429c889930f205a4a3480080292496405446e912b248e447441c8885232a0edc37c9128a48f4b04923842900cd491e43d90a711ba44ac987902d249640548928481235e10b42179113224e44a492382e690f74bb489392d1261e40b49259015257244a488980310996019c21a842f224a447443d8885232a4af41eb861b0c5e1174844900100724c0610e81aca5734ae487d924b202a4c3c81692d125da4c048449127240a1e0c89653018c8e013401786232602230487d81f70cda237c43a81bd04664c161de8288a603191c97ad1d911c219b2976d2d124964054033842d086610dc889911d224a44a443d8885232a23fc96052db833a422296ac03903514b461fd8066a5834a34800524ba226017c92590a700ce0fec960800b003e00e401b9089205a18bc0e89129086e10bc21a9127223a449426592bd10f2489c3d7847d0176095c895524b84a6492a960d11325a2017c03383fb085a10dc219911d2252449432292c0a5a3449c987902d25aa44a497a90a7222600c4265805f001600e4844862f00ce0fec21792bd25a2447296ad12722264c3c81692d522cf105c8b352d58c7e191c11890a6a5a34acc43c52c78066188c33688e1232a4764914922508a607dc94d52c1806a3f6c80052bf88e6117456b4e618c8e398295cc1d1256f422495ac03900bd11e632381d7037911ce239856d08f1239e3298055046e11f44735235806248d2959c65300aa21d497681bca36f097c33091b6a55b097c4014fdb9fb623fa954c395060549ae14f80fea38f014c8e351f58cca47d210cc2190cfa49aa950c02d08ba401a94fc5dd11122322803c49f113a226c8ca9227200d4a76027883904724c2a94bc291058d4a5633281c6a4f307c430c51fba44e47ea936c68124d701cc0fa524788ba491a932c5d50305497e83988fea337189c035802d040a022c8cd9228a4a7130401892bca493116c9105247a0e6127a91ac4cb07ad486e1cb8348a42f17540be52158cbe4692901c2c109c523f602688fca3f7237c4884e619cc2244a8eac15101fd46f6923849ea36b03c406948ff805a23fa8bfc62b257945d611a81bc8013002405851718526034a8b3c4cb124544be32b9316a10341ac82681d520a900269498008a0ff4ae41f6507d8b4641de272857b08e141ce44f887ca0e32b6424c8adea0cf25b424c8982a0b717440b8504f889a01f272dce5b1cba1612819c39322e1407e22e9228a00f48a42f9925ca007035c3ed4fdba3062442730d2491221397e43583a492472444310803111c2465495e49198c8a4972489c04d046a191c0de49118c4219b2485c65f07e1240e959880c91ff117491048e791ce1eba47ec87b0ca608d447348f981624a540de48e7911a4b3c0de48dd84aa200a46dc66707e12366332926a85cb00ec17242af8c8e0aba46bc64b258d234e0c891bc919f1e7489748cd80864ce2462c04725a1230e1e4929c9183061c8fd48bf8f1e485245dc5bd242d22e62d19174829b04f40a6415f827e057a0b2c13f02c91ea63c787a8833f061c0cf419d830e06720a7c13d029d052e09e814a87ab0f1c1ea43d7878e0f5a1eec3c707b9058e09f816282c304fc0b041c1831207020ddc18903750fb61e483ec837b06240de47b78f221eda3dac7910f6921de3c7917e8f4b1e3c3d243e987920fa23d3c78f0f4d1ee63c887b885cf105c173482590ee209240cc8771031203e43b880e911f233c44748ad919e2332434c8cf11590a3e434828e8fc321a43f047f990d21fe2430c8c510c11f7e46287de91172314445489591fe2252444c9191111213e48c884e9127246444948919246224242cc92310b1218e47c88628fbb23e43ee44499206112244fc903113d12d648984b48ff7244c3fd4865922221923eac9110fa917f646e85fc9167236c2fe48a591b217f2451c8d70bf9159e4618566914322fc2b348919172159a447c8c10acd222645d8566896b228c25a4865914212d2431c8a509691126447844890c32244224432990ca0ca2428c8630651213e4308328851f214414747dd909e0a3a004c7dd00111f563ea80088fbf1f7c00447e18fc2002243dc65300aa) (ReplayFast.packedGroup 6 0x422401e803f2002444c816806b078e106c31080c300ba1fcc18387db11ca17ec3365339803e21ec7e881df0c464d4c88e91c307f64dc2111d0fb10f63f440ef8043267244748e183fb04464224012862326e301743f987f523b2212c0ce827d053e4dae1cf831491eb21b41d2422390f63f4411182b7200206a410981f711e94d76425827aa67321ec7e8804326a64224111933920014d4e322840f26a54d6e4018068a6a700949a1c62325e14ce6322887b1fa2103c99c8212a6371a040fa480591ba01a2286c6450cd91316311864125ea00aa109c02100860172060c0cb057a0402034c0690182412443d8fd10426011c02190a7202a43ec17791be8427143440240c18a1a21ec7e880c1200200841098045098944ae01f82c5268101a618388e50a1a44ac03491290c82084c98d52fb80421904978d27b00b91436034912910f64bc47e845098a1a14242c240c180d244a443d8fd101824bc620d9112a587094c96b48a188a648a2060c0692252030484486232256190410988a124f62012450c87b1fa20114021904925e24052402c8a1042621ec02e8fd08e8b00ec0a892c30e8a130414f92b725790306450821310f63f4406090150086131602e912b00d244a4320821326710306060902d24c6045e43d8fd102564d72060c87b1fa200f4262911d079e063c9a1901500e200740659049008a2284109805d0fe2201443a80c100d244a493180bb25f6057411984ef08f2045c85382d309d94bee43d8fd101764694119866725f54d0e450887b1fa2010c895806922521904109805d26730c1c472931b9222444a98cc24108f1228643d936b1fa1131643d8fd1009244ac03491290c82084c7b48f6d114200ec889902d0c4219b449184cb0256131297dc479214d2286450912b202a12341098ad8914321ec7e8936b1142444a128c64108fa0942450d12b00d244a432082130c424d1c03888a100d244a4310922908a64bec81680692252188443d8fd1009244ac32082131ed23db409584c50cd9228603491290c4244ac320887b1fa222841739229263240b2450c04910f2489c29c83ec8aab17b425544898bda1552241c62f2452489422981f724e901a643d8fd1267244749a1911322564ce488e864b10f63f4402480690dee43341098f691eda009c922805d0906122423e87f30fe246548ec8875244e0ed41f690a726364224317802b112b4af49148591095e119444a88a0a63721ec7e88f6f1ed64ae401f902d25d23dbc7b5931b25714ce643d8fd126a60114023933920914d56100827aa6a74d548e8912510f63f449ad935326d7009c889535b90f63f4420a9112a6a71bdc866912b23a24494109887b1fa201743f987f10fea465443a884b076a429c9ad935320014d6e9ad803f21124d9c889535b9ede3dac8899367257242229a9d12b04261bdc86683b5214e19649a981c6876b19341da535380761bdc8668069042608cc13d81f7269b054494140698dee4334895887b1fa24054021823921f64d4c43a92270ffe4dac853865b26e202c4034806b20024d3488e84ed038e0ba413481e926b6054401d809aa6b7405487d887b1fa244ac37b90cd26a621d49b590a725b24d6a9b8c481091a44948e8911ca6a743ec9b8887b1fa2010c10987f100ba0fec43d8fd12226100c9a9537190f63f4400f802500464224816936f8c6a4db615e81aea69b4d3441c536b8c9a23129b4c62f2451086e326802104354d9e317901ea6cb21d491381bd238e08cc8eb9048a6c7192c010847d24894d862258684a6bf0a44181535d82ce41229aad33520590eb632680470437090402e8215a4aa06f2109d12b10f63f4410993552252086c1d69001007a42240e781d904290eb69aa912910f63f441d690cd03a6076485390fb21124b6401f935ba48e41221d6d3552252007c43d8fd1075a429c0e7908921f600fc889902d266a447437c912508fa11743d78885232a0ef41eb831509a20afc89653598262449a9abc659085619ca99ac87b1fa204ac098904907ee449a1d6c65b10f63f447b78f6b266a412409583ad21f54d5643d8fd103ae077c0ee90a721f64334844803f007a444c816900108364d5488e804926ae412417781c50466094c80a806b26294d5e43d812b1fa14d5643d8fd121f6075c85392c925d304ac824421b8436422431a83fb10f63f4497490cd03a6429c32d8672843721ec7e883fb03ba076489490cd04364d4e8e7911ca5d321ec7e886f922261054892421b90f63f4420486f92249084e43d8fd11ede3dac10d9129042642240e781d9214e433487d865b25b2412409583ada05a0ef418a82b925d1084e43d8fd11ede3dac31a81af035a0d9c95c90a703a643ec8668213049641247b78f6b05560d241d682eb85d60c4a125c87b1fa204ac87d82bd2059086e43d8fd11ede3dac0eb81df03ba429c87d90cd2112086c97485ff035e06b4155821304960d2417481c48437086c15b81a8a6a3199c0e3534f84260d2210ad0a7219a43ec96c904910f63f447b78f6b02560854816534d90f63f449a1c4032225491e095902c84470adc111487ba51a21ea8dbc4070cd921ee923887b2582449243dd001248e46dc43d806507f610b421b911d222644a43228fda90f746dc800887b219a00e48899089045608049a651b7a00246dc8249113005a)))) (q (q (ReplayFast.packedGroup 6 0x4e2e14682a4a713162429e85d8a70f18ec31c850e898f16dc26353858d1e165c3d453838b2e22fa9c0c31f054d11962238464a6ff22ac26b47df8fbe22ca9bec6a30d3218629bdc37d25b716f496d537986fa1eda9bbc91f1ed94dd61ac872b0f494dce22c8502a6e30a44165515da2ba1e929b7c5c50a114d961d1914b0f4d4d6e223846290af0d6442b87a4a6b3216c40f533992421ee299ac4bb01a542460e79090a64f1fb448752e9a2861e9296dc7510f6d4b5e1138639035d4afe1af859b0d0e1e9a947c4b70a41491e3938786a3b71c54165512d836a0b6a894c4470921449e06a82cca24b247445685d88fd31fa4248511d8a661782889c3890f6e43ee89e8164a19b1afc3dc50a781c6053242bc857054d42264929049a28621da816c2cf20030cf41144fd18b261c8c3d24f6f8b8214227b6c7230a153da63c388b58fce249a447c38d04d121ee26e858490bb0f8428348518ebe1eda41dc11105b914261c184c78ea61eda23dc1b304c9116645a892a87d718ec0d543299026202a130c03f035108fe08287470605081e31a81aa83f706ac2ff81c6805718bc015416f8c6a056601c81ac822f194c0de40a9819a0a72034c02510521eb200dc83b0152029c03486b310f63f447b48f6d255a429c023801b2112009411f805d0fe61fc48ec8875022e05bc96b900102b244a43238623118211e40df819d040e07ec146837f048e210c428416f847e21ec7e8806901524ab485380471076006c844802500ba1fcc8ec8261200205bc0154261822e4b5c054424b8c4619b208bc23f10f63f4403480a9255a429c023883b00364224012805d0fe221d43f991d9232a045c0e4823304ae11e40de90cd225217cc015842b244a4004893911303ee01c43fb9229205a114c01d809e822f098488e824b022e01a405492ad214e194c11f887b1fa2006c8448025008e20ec7b48f6d248a01743f987f1232a476443a9227244a067440681bd07da0d54146837f03c616ec1949353225210c4892911308f648a495e8459095e223a1ecc653004a011c922805d0fe61fc48ca91d910ea489c91492bd244a067440681bd07da111c25784c706aa0a341bf81e30b760f62130d127223a01a405492ad214e194c11f887b1fa2006c8448025008e20ec02e93650fe1092e00d908902df188c89481598dba01a208bc23f10762b5200dc06910f63f4400d83fb03924474207840926e244a200dc06901524ab4853883b0036447432f81c9234a045c816912b225a476c894861f02de1094289854f22264494824815910f221d494782d321f6092c188415990f63f4401380691ede3dac47f92292002114c2fd850921f6056415e80fe82df045c816912b225a476c42e9128822f006c88e80690cbe469443d8fd10262449c28992e8803701a405492ad214e21ec7e892db205a008c87d801b02de412413082bf225a045c8bf9112822f21ec7e88653008e20ec054887910ea489c40683ed05a613bc08b812884c30fac8948635035e00f4800911300d220ec36f92bf224905be43d8fd125b6491a00dd0fb10f63f4496d902d07d644a431a80690caa02a40c78f6f1ed600340d782ab057e0adc974801b0026034436d86190d020d24130816f017d45fe268917ea5b70fac89491db807e4dbc87d43eba1f601a405492ad214e194c43d8fd1008e20ec993824b057a0afc824902d225a045c098861f23b621ec7e8806901524ab48538653008e3da47b683eb222540562688922907702a403492ad214e01a443d8fd103ae074c99c9128815321ec7e88223214e02a441d81cf266a00fc844483ba1f608fc43d8fd1202a010c889802700ba1fc443a8223214e20ec8ba81bf219a0b4c9ac91290c424b6c1de830ea5b743ec11f887b1fa240540219113004e01743f991d901520a7c15e92daa6b3088c853887b1fa24054021823f2226009c02e87f110ea20ec0df82d321f61fcc8ec80a9100a4224188862f053e067241dd0fb047e21ec7e890150086444c013805d0fe647640548223214e17cc3239129100a42240ce829f062221ec7e89113004e08fc80a804300ba088c853864722521fc443a806905a606ec11a9338847f21ec7e89113083644a420a91250dbe01a211dc623004a191c02187f30fe2476443a88c1033a233423c81bf051a0d5411d823f10be20ec10853358152088c853887b1fa2073c0eb908921f64dbc894485d8f06449a3fbc02308324cea245c03d035902a6816887b1fa202a49ac40c5a3a60672054c87b1fa204ac80a87f7225221ec7e880230086088c85381d7266a01743f8887508f20624323852b037e08fc054911d00d2197c8248513234902a6011804300ba1fc491387f3079249141f6848b01521f6c06180c7018a0b7442e8502a66b21ec7e880690842103c892911d0cbe473497447f790f63f440118223214e405402180690fee42240e79335223a194c9ad90cd22ea20dc183805d08124dc636f9124a6b71b8403447f780d21fdc99cc6e121991fde31a80690caa21ec7e880230446429c80a804303a64cd488e8653118a19cc41b83fb0fed201601f936e8e171c2c14e47ad8c4600aa2fdc0750f59088e80a8805219a01a411186dd2251088e034866125a643ec43d8fd103be01a433080431ede3dac17782e905c641249ad823304b60d24111801f2672) (q (ReplayFast.packedGroup 6 0x49ec109484d909a0814a054ed385de3b4aa05c5830ae211dc9f68ef0a4ab118420d9228909b160c2b8865f23860fec23b884d2302502a426c20523364954780823303be09ec10983071099502e10293ed1b9d4956021919b1e02502c0ef823508f24954109540b838e3a0a9fec0d70fa9374e6e993fd1d0d50263918c98a80f05040718b98a80b493402e54038dba02daa00c4d119294ffe0a3814327fb097c05f46118c22211a8cdc46123354fe619f857f25be4fe29fdc33f0afe361c6d38d930c6a196c96f93fa91df23bc43f9228a7f718649fcd3d50db54fde05c826898ef13441518c769093476442453f39aae00e472b53ed88c22bba05bc343067202dc9ecd18104d138967188ecf18cf0bbc94849f388624a62478c145028604ac7298e2505de048205bc9f3016e23c46338331068608b49ec93db27d94e9e2dc93a6a7db051c0a193ed1805319e6a393df03be071c32d8e6691e302dc4f988f127be07640ed81c70cb6359a478c8f106620d0c11689f327b219d49ed8629033620ac476869308be212c9fa827f028e050c63380bf1bad319e1cf8141028617c40c048f1816e0cc41a1822d13e64f649ed8d871a6e07641988343045a051c0a193f3180502de1988343045a26d44f993d927b602dc6c388f103b607346d391f71b1523c6314801f0282050c912882b10964fbc6bd8239264209e205bc5710b0626d423b8331068608b44f993d927b6051c0a188f118ce066c41588ed10964c8c9fa80b71b9d4fd611c827a98cf051c0a18e5708c2319c9f6c239016e36fa478c8f11cae1184633823727da392a478c1db039a23c42308f0123ee3a0a478c1cd0c5200dc33a801f02822e6434988f1105e4fb40cf80e31bed4f669ed85830ae236bc73784771e12118460681db039a4f629f3c0bf1bc927ce4da8331068608b42c18571007211dc4f98f091b5e35bc2308205181a074c0ef93d99d3647dc7aa49f38ae2160c23b89b5007e00e41988343045a19d49f38d971a6e35fc31389f31b16071c31f865b1b4e077c9ec49f383a627ca9f3c147028608149f3846118ce4fb405f93f0a7db319c2bc8339038e19943de8c9b0d7e324a9f3c2051aae4f9c74181c70cb63c040ef8acaa7cf08dc0e98c0293e7051c0a182370c9a011c0de8833106a465447b87f70d86368c05f8d7b091a12046cd812b1b3e47ac6c149b586620d0c1169175136a0cc41a1822d028a0ce40a393ed27ea27cc1328191003a4f6c4a349f3a7b6051c0a189f327ce3d8411c80b71bc14f9e4f98147028602fc0a2814727e206449f3801ca7e708e405f8d7aa7b74fcc9ed8daaa7eb160c2b88476a7e708041028e6aa7e34fc411c82351d354fc62c185790ae215fc6e182371bc94fbe0a38143017d4fb61988343045a160c2b88ebf27de363a4dac331068608b42c18571136a3afc6c793ed27df11dc727820b27c6118475553ed9b1e3afc2c181450ae2051c0c7801d08ee3aac2308968a7bb3a0c11a8dcea2eb05140a393dc936b45d42c181450ae2051c4da8203040a361c0c7801d08ee0f3c6cd86e31406367c530847f27ad4fae92a805ca7bb06b40c78605003926d61988343045a4f748ba85710b0611dc8c089b4a7d30dec1d253e3828a051c4ff8a010039280e501845f08b6365a501cd9f08c23bda4dac343028a0ce40a3814304c627cc9f3801d140626d49f189fea7cf050c5028a01136e4f8e0558dcf08c235ea9efd3df039a07646a553df9c96074c6a352cda59a076c0ea8e4aa59b399c0e68e92a2eb05140a38dab22ea00740c78e6b04020cc41a1822d128945d61988343045a4f7474b8dab028e050c1e78f051e4200b43298055259a39ac100862f039a48948ba8826a59b18140d6517590ea45d40de92cd1bc14f760a281470322007430293dd1b564f7c0d68e6aa7bf08044a353dd8ae2160c23b83cf27ba080c3148a0127be365c6cd803327c6369c322840127cb076c97a88c0a7c715c42c18477040628049ef8d9708b64f8636f8d9ea7bf118422f86e31ded4f7630293dd040a251a9eec1ad1b0d27ce0a2814713ea27cc00e53db8406361a9eccd97007200fc69b8d7f0836248c2688db30c764f546c953d7a30235ea0b0c10d02c14f5615f81aaa7a702240a753d18d2e1a8430c53cf87a60f3c29053cd8c6e138a9e5c58d279345843d353c78b1e429a9e2c4a508854f0e08d801ca783129435285a9096e153c9d684e30bc648629dfc5250a5212dc2ad53bd896e153c272426b858a09aa9ddc1ef04d14ee61e8846e88cb162c23246958d3e1a5430c53b78e5e1cd430c53b58b6e131c8ff85dc9a0316cc2db8d00a767182c2ff8740a763110c21d93af8cb24692263c383098d4eb633783ef08714eae04a815aa75315ec2ba8522a74f059440dc81b0bb9445e8848fc90806445a9d2c3fd082a3eba9d1c67b08a117ee2fd8584a24b0d3c13993a284d718ec0d8426784d60cdc13348bf8b16449445f53a383c608429d0c6a508dd036e06d8264a48f1edc45a9246a73f1fac3db539d8e4a1c9c688539b832e08329ccc58d10ed4dfe25f80d292374dfc48d5397871217143dc539586aa066415453938c7206b28edc0d523b54e46160873ca3670bbc8d940a98e1e02a2422c787116a1eda410c0a71041091e4228246a71f18e40d54845904621129c6c3270549) (ReplayFast.packedGroup 6 0x37ea8cdc12918ee3adc05b8ebb007210b472781d1235e39ea6dbc1d71d4e39ec96481aa825302dc75d8eb702523aac2098db31d6518a60a281430a26048a094c0b71d7631dc763801f1d6e363c2c181410ae204a401c80371b663aac7278dfb1d6611c447f845d110220bc0ce80e3171904a605b8ebb18ee3b1c314801f1d6e353c094805d1b6e3a9a763c6211d5536de3f991d9232a007c6db8ecb23363aac935803f1bf645fc7638707057e1d02935c01f0282393c9358040a337465400f84c1257a3aaa6dbc30711ca4bba094c1450286012402380451d5e39ec715851302520bbc753462998ee007c75b80b71d76363c02c81430c3617fc31c86371d5636dc8cd8d4f0082106c93d84c1257a22043fc8ea700ba011c0228628a4f73aec6a7841b1c9e050493d882d24d749ac0ce527b860e21fc9b38eb300ba01240228eaf239a38aa8cdcec71c9e3aac1988571067e15fc01b8dfb09d60b3c26882a3163936de7278ec703a23a9c73d92df1b6d31de63b8db31d6d36de3be8eca98ef02dc0a3814518ee007475d818f1c9e064473d81d11281325e1e0817e98ef3acc05b8ebb1b1e160c2b883cf1d5611c4209845d14a2017c21e49f388ba25a24dac145028e4bca36fc6090d6118a671591b31cf515063758058816f1ba402cc0b700b23aaa0d5c12b1c55016605b8d8f1d7e26d41988343045a160c2b8862708c211dc2a0820b1c9e00e401f8d4f1bf601640988eb680b300fc6fd81410ae215fc02c81ab0c763b1c27584d119a6038c5dd40598072353c0d380590836100c75d93571d5d016601f8dfb0072353c1e3801f028248a443c8629149a30e45dc805901024ff2314c03f1bf600e46a781450282050c0958e2b1d4e4a44091830b0aa205fa2a0c5710b0611dc05b8d8f1d7e11844da8331068608b42a0803f1d4e18a46fd82bf280e31d2314cdfb0ae215fc76384eb280115062b8858308ee02dc6c78ebf08c2189c4da801f06620d0c1168e4f0a82353c0208ea70c5203e41608c950a1e5024763462988c2050c5e88627028203fc26083dd110220bc0cd805b039e322c73d91b31c5604340978c970a9e3ada2a0ce4f02822e6400f80371bf6038c0a0819f105a21fc36f83dc816f26d400f8331068608b42c18571016e36ac23b8f050a8235ac01c803727b639ac70b862913e6280c79a843508663d447a284cb2651280e22e8aee93e7244c79089f315da0ffc6d98f4493e73c8479a83fd08fe3232314c0b706620d0c11689b51e0a15046b5803927b615c42c184771b5618a40e4842915de117479a4629816e26d42a08d6b007239ac9ed8f051b563d84314802b1056212c9fa8913a3023782314c1cd03b63a5c7a8865b085e470a308cdb31e6915068c080b706620d0c11689b51e0a0044007801f1b561504735803f0c223d4420d81df0c42385c6f08043042604c43f987f1060e3d148ca8875244e239447f92bd12263cd42608e9726663d8431485eb108e3c841f6884d89de155a423c425039118a632186451ed63c84288842511b5184678285411cd618a430883fb0806473c79046298c6a160c1a1833903a63a5c771865b038e4fe430c8685255a211a308cf050a8239ac31a8e170c221fcc8ca917f1eca4f547714611826204ac02e8f451c8201241fb8f208a830764015882d060e18447a885411e420124201805c8c230764015882d060e106c109805d098a37840238f6127de097c74b454183b200ac416887f11aa4d9c8e88f348a1b04c47a240b7936a0cc41a1822d0b0615c405b86110a1a081463b8db708ee150442693f31dfa27cc21a84291e0218a477845418afe15c401b84e50b0611dc28682050a82118464a8a031c1e49ec0e48e069407050436fc0e5173115062bf8571006e139410293f31dfa1b7c5018c8b0a82325236fc1c91de218a436f8f008c5318a40ed86450816466a6dbc331068608b44da80b70c2214346db84611aad36de30880b7136a0cc41a1822d0a1a31dc6db81c91ab6358c102927b1aad4bd6035808aa4f7160c2b883ff08ee322a8cdd2f5033536de1fd89b5016e18441988343045a14348c08d3b2336355a63bc331068608b44da80b70c2214342c1857108ee31dc6d9c14102861fda63bc20513e7280c577484d840a4fb23fbc5ed02f9143600f85830ae234dc01c803708ee365c9ed8d871afe14346d386550fee1b7c501884d086e4a62426cd7f1b2e15c42bf8da309ca132c64a47f79afe361c6cb83310ae20cfc2bf8db3059e13ac63b450d8c4e076c460882d23b221fc4709249076e367c6d184330392366c200850c8c2302dc4da884d0c22366ca018da70fee077c32f801f007e35fc4f9865f238610940988da293e7365c20d861d1b3e49248ca88e10cda04c432191a51b4614446db47f7909a26d400f814102864f6c6c3862903b249ec415884b264209fa308c84d016e26d400f91812816369c32a86110fee10249f047f7803e502c6d3804900ba1fcc8ca91d90fee361c314927a8fef007c01f8d971afe189c91487f722fe280c6d189f31b6518466d389b5001e00441988343045a0ce40e981d91b16361c9fd81c70c6a184293dd3db244a361a426c0b7136a007c1988343045a500c426927b281650368c08ddca817012430e81df081e1914978527ba4f63c04201919aa4f718740ef840f0c8a))) (q (ReplayFast.packedGroup 6 0x86c05b8583028a05042b881470286369c6b38f311e3a008420483c90092194466782011cce063c238843d1e022ee45268a510102007401f8e1301be1fcc02e81d302563a4c8dd8ede81bf46543ed80df07ad333e6d38d671e623c7432884090b0605140a08571028e34dc733818f08e210f45dc8c8b14a2007401f81a11c26038c6674d378ca20124204802103b201743f987fb25ea5032328c45d1e01086e0948069017e02dc7988d671b4e051c0a283cf0436064400e801f1e021944733803f1c2634dc9648ede9a6f04ac71e4651882a194471c45418282050c0bf421b80b2086c36a8e630a82352c05f812906860ce41328d6f046e357c69b85830ae211c46ab845d1839398e2a08d4b017e357c69b821b00b218c4094858306860ce42b8857f27be354c402935708e2355c69f84e51ac6117426586d504ca35bc11b8cb88a83016410d8631025215040e993df1cfe20149ab8df711ab04c474745418252086c02c85411b16011c46a919b00ba1fc443a83b50daa36ba46ac541017e367c20a8d968a83086c46a8540918b4d5472b4541825202fc10d80590daa00841e78145028e15040c7801d007e2314023805d0fe61fc48ca8875076a3ce47848e1b08ba48d496e8f48918b15040a38145079e063c00e803f1bee04ac0988e2907ee3a3a2a0c0210a823a2c7418e4b005619468c493668a830084023805d0fe61fc48ec8875076a39bc0158f0885a33a2c7418e4b08ba0804645421b817e01a40948da71ace3cc47498f01008e074c010845d082a01743f987f1232a21d491485f3118a06f43288ddc817f01a40948e630a82369c7aa8d67004202fc10d91cd1d26074c02383b5106620dc8ec830700ba0fec7158ddd05a226d401f8f011c72399a8e6c3cf028a051c0c88667003a00fc7808e6703b200ac4168307281a0b461688212843704a403485411ace02fc1a18e630672473471582692406369c6ee8f551c263c0410d91af1d25086e1e3806b008600840c4821b076a10644198f410fb647ac0618e3ca407074c9a88e92a39b384c21281311e8102fe03485411cc60d0c19c8f1d27b202fa8ddcc671c7902fe03485411ace398c7aa8da70252051c0a18f0108063b3c05f8ddca36709949f7519b8042009c6cb4ed38282050c0be4ea78c964912731c6d900b138e60ec802a9c6f21d44628ddc900f012492188069c5b356c2008d5680d301a47168e339c66357c2098d569c67106c2108ef69c5b1bbc02c4e2b86860ce40a38143017e46ec8e14d839e924ccc77e4c97808601146ed91cd1b79211e7198ed302411eb677e88471de1194611993ee80d304a464b865100b238ac6c180690f59383e77891931cad1eb601081df0cd6160c2b88471087a1eb47788ef70c8a491423f8e2c8f5b00843d68f150c8a012471c47ad88ba30e2034cc9700b204a43288e2b1b0619ac2c18145028215c42bf8147079e1eb479680691cc6063c00e8efd08e2110c01f845d09ca383c5dc80e51a0901a60ef8069098a011c0218f491d1e4ffc6ed47ad80b204a43288c971b0605040a187ad1c6e17bc0bf83c11ca538de71580590252325c3288d830dae0f3c0a28147031e007401f8e371c63380c314812b1c6138de1e781df1d4e23848ca919b11fe04ac3148e369d4f4ccc488863f0c863a9c7ba519b828a051c0c7801d007e382c47f8e028f5b077c10087ad00d220ac0218045109609ec119862927de36f26c1c1df1b46466c8d98d87004a360c18388e51b2e077c99986d71b5d360e02e80451b0546ce0ef919b079e05140a3818f003a00fc6bf812b1b0718a46c1519b9b3619140248d97004e38e699589109c57325c328812900b21b6471c8db31c55464e02493529c57077c6d18f491e320084320804900ba0c1c7158efc9c73016436c8129192e077c3288145028e0f3c8c98da31e9219042628e63031e007477e803f1222383c4728307042604ac6ed92f71c71464e2128ad4992f01643778d571a6e05040a18d5f11fe117443e889f1aa612842ea8c969d9f01ac246929c9d971b5c02c4ea78a224692723c1db0f59363e28891928ca3363c3284e2da302373a328c52b00b21e0c3c086509c0f0bcc09046518ae215fc7678f0d0ca23c426c7c52b025201643c187811c0e077c6c74e078ae215fc6a98d731aee194631b86510e0e1eac9c884e49b1f04a402c8e2d1b1e465447093330f021e0c29585710afe381c27193cd09ca1b5c7ba8ee70e0e1eac9c84e079c0e0162716c0270f021e0c31087f3060e465447292bd26661304703c6d71c0d38ae47289109c0f3dd43288f709b6f01241f64d8f83be009c310814705ce4af429384c11b1e364c109812f1b964bdc7164d8f80ba363c02381411d3e4bf46fb4d8f8282050c02e812f0092363c8d980ff0582391a6c7ce07259237ba63bc67924ad04a60948ea6835717c40be4129825202dc75d8145028606ac09082f30f023b2a0d5c1291c5606ac2958c77028a05042b8857f01fa480c07d41ab825238ac0d5803718ef04b46fd41ab9c5604bc6a74129816e3aec6c781431d6e31dc0948db71d5e19140d58d4f00723aac727840103a236cc7538e7b1d664b7c47f8c671d9621e4715922700a613f41f641ab83ba075c7278ea71cf600fc6fd814318ce06aa6dbc12918ee02dc75d919b1a9e07746db8e4f007e) (q (ReplayFast.packedGroup 6 0xd401d8d6b1c2e04c42aa8f44911b100478247db84463d44782840110023c142298ebf04463d443ed8829a60e35aa3edc62103be009c3ed922890030d0c1988141028e0274050803d04511f6e01380492809088e0568f350446474479091811bc2123436e8f608df3100c92e4223815a3cd41118d6b23a23c840a281470df201a475f8f050806294c61d8a55003a076401e8e6a8df302b437c8f3484474c1c37c8058837705140a38191003902b60dd80ad1b56124c1a18331044617e60a0814325463b8a2f9c62f00660fde4149224844708a42c181410ae211bc050421388de028a0ddc0ad1b5600f424985710b0611bc933412184a64fba056c0ad1225044e326841303a23f6a056c4930b0615c403f8475028a051c03580ad1ad6044c74b8121090211fc7b08f21079e197c8e18f05085e00b422e8f5111fe21f43fe808b03ee06ec4b2801c8377050401c8d7f199d048624985830ae201fc23a8f0508ba2d5a089c4930b0615c403f847500b23c1446e845d1ec212045ab40ad80fe01a40568ee2815f04bc72040ad80d602b40899195004215e42bf821302423d8405792c90cce3c1496f91c3234a23fc291842b1ea102be2408043014e3c842049315107208cc44381cb2526088c05781bb1c820bbc0e241bb8af215fc08284fd020e14a453c87da8243010c05385790afe050c0dd866104aa47e49a881cb1c8214a4790822308fe230c27e888d17f629e408387e08227010c053888502263d840dd866104aa47e49a881cb1c823c844618222822722144008043090202c411993511e42102441c40ad8042010c0358e970312048472080ad1a6e074c0e78ee31d7e39ac4028e170226030c10987db10021b8405884811ec1084e1e38f04815b02b40ddc4151e0902b603580431d2e17e47b081211c82008410987f30fe2465405682351d7e1b847a888ff1e09048674b8021008606ec1fb82130fe61fc48ca85f310ea06fc16981208be717cc80f8f0487ef1024210841f1e423d441fb8f44824305140a181208bf30904326848111f106ee74b81890042010c03580a70686050419c8d3703a6073c7718ebf1cd6201470b81bb022602c440086e104da2e7c50a90028227090408941bb8902044e3708f60815b06243ff8875037a06ec05685f902261f526c3c1cf0842191c9a14d7f83a239aa6bdc5c502c934de74b81d71ea1324e839922894a318740eb866c9413166c1af87a694071c4c462d141074921c620d84231df920fe210862303ba4bea418c59b0f4d20ae41f887085a32a8c578808916ad086e2e2936f227a4872094c40926c5040e11b8831076902fe36c8268805700cc31780bf005501a60348141028606aa05fd189245101a67658d7b00d2040c0c88129028a051c05f821b1b3e3cc416883cf26a2007411980390166076c723935d10550b466bd821b1e623ce477b8d9f0252051c0a18f1508023b3c05c8dd6843701a408183430672051c0a1821b007226d469b421b825201a40818d7b017e160c2b8819108e201641a18331044e0b4400f803704364d441198a5114063c0472b8a09118a21247234a519b4e365c2098d7e8437160c2b884710436324c6078a0908ba361c0ed8da694133c040ed8e568437086c50187fb9de211f478442d1828a051c00e93e30c0a184c3588a05092e1f2c50440bf83ee0b4405f8a5085a300e48ba40bf8ff602fc2098da70402399a05fc1910ff605142bc857f028e02fc16883cf0cce007400f80371afe080472992c925be46948e1842d0a4535fe0a08d871b4e36bc6bf862f03b619044919333099623846d191d9085a06740758b8a817f1fec05f8d871b4e36bc31781db04a2013c9eb40bf840211747338e6f24be02fa6bdc10306860ce40a381430cb634de9fb81c694a3367c10080b28ff729446cb465188fa001622e80048207460408142d18b0615e42b8857f1b36080472d41038ff6194409480591a6e040c9f886d505a235ec723882d10fe23fc9ee4d7b9bba08d474942d19c9608d46df41038ca204a469b83390686098c08183310ff6089c16883fb1af62b941008e570826399a6bdc5830af215c42bf8acd239e35ea168c1291a6e0d0c08183310ff6089c0348583028215e42b8857f08e2333c96682d1085e35ee6bd8e8685a34b342c185790ae215fc8e782d11af7073472d4d3786720d0c13187fb0252362c6bd8d87039a08d456641038ca204a41a183392302098c0818d8b1af611fc928410386720d0c8c082630b060cc43fd82270ca204a42b88e3908e234dc08182011405040e72581031b7e194c23f806b046a4c3271cc3fd1a6f395c6e78e83040211fc11a8c68999f2a4c56b808915952ee61a18339236529461008e5693e719142038fda8ff71944034812900b2160c1a18145067215c40a3818f007211c400e87fb2302098c4f98a5127e21b545dc8e931b863a0c203847f009e4a825dcc653046a373c1fe8ddd03aa3f6a528ca13142e117423f8dce93e7362c6bd847f046a285a3fdc3cf1b3627cc7784651a3023a2c6cf806902520d0c0a283310672051c1318dd7046a252c4a4801d0072089c059820115c9086e10d8d9a800b0ff4016849f2542227400287fb0115086e23e8dae81bf160c1a18579067215c42bf8147028609949f340bf88fa127a05bd1811bc901a60948069017e) (ReplayFast.packedGroup 6 0x8ec01d803d0f261f6c17e93ff0ef218843fb9333122239bc70d86431eea3b9c178927104661fe443e8881109620bc13e819d073e474a3fcd33322fe0b9c7b88d8f1b051fde0a188e111ca46548ec8307257a017402287e31bde319c6ff47e384d623c23bcc1431c0604ac71242fd807a00ec1e7812100b20bf472b8e031b9e188c021805d0fe60c1c8ec88e5033a19b415186430c823c3478887e31e110bf601e803b02421de40a18881232a1fe4470805d1222010c02286431b7a37ac17e92908ef3188409092bd0ef21fcc02e8043008a150c6de86291bb51de631092bd024247643bc88e5060e01740218dbf04d636ea3bcd1d90c424af4260812100b2244432187f71be6388c0ce829f0e4e387c31b87788fef048448886432666476431092bd079e01648bf826b1cde39dc73987e38cf21c1c31b92568fb701a409d823b007a00ec0908e4f1d563b1c6fd87951b8e010c02e87f3232a476413592bc8f2b050c931479380d208ec01d813b01be04843c9805d008e01146fb8e290c5223523c9c069047600f401d800f0276037c090830711ca1e4c3ca80471b0d1e5618388e50fe646541e7812100b23a0c1ec8df70cf2197c8bf89111d3e190c31b8ea30e0e18623c9ce571c961d1631086118c8e19b211dc0df079e04840a281471282007209dc06900b2040e013802505a2395a06fc069024201640a0814701be040c00f80270f25040e02b812100b205040a38611027602741db809b047607dc112888102061f8a11dc4530aaa08ea09dc61102421d1403f812100b2160c0a085790ae215fc0a3919523b21e549108453014607dc11288c10276396a3cac12100b205040a387939c1e089404d4611824200f43c9861108a61d148ca85551c1d1e4e01e807f0242160c2bc85710afe07dc3a2919523b2230472d813b1cad1d163a287f300b91d160a381430092011c0218dd28c230504050426b81ce067209dc621078e048409d80490c8a017492287f1060e489c47283ed0c221e4c3ca8d2f030e1f5a081c82f1181037e0348121028a050c06f810304d63c94778933311ca0c1c02e8045108d09ae03f812102760124322924500ba1fcc3f88307232a489c47283ed04d634d478486118b76191431091b72452111c44a426b8242016423e933304d600f4707426ba4ce08ee2358ef68207048402c8141028e000400f802700463c247788e0f1c06089413580a31e1a11ac30f82511ded037e090834306720994308804701be3abc76188d727de371a06fc611008e0d0c19c826500d201fc090813b020634d43a2801f007a0174737823b01bd1d1602c83b702063c9409085830af215c42bf81431e7223f405e8de48207191c023812100b205040a38237076a0abc0818835106e17d431081f711ee0c1c361805d003e028c23587fb1ded1846034812100b23a1c8c982d11c9517e622985558c4248a2218c6d900b1109e1208dc687b33a4c74d93331d05088e8c687a68243016409086e904460f64168806887b30f6475d81dd1c9d0f660ef81d91ccd088e374822300d2353c6b382d103b6351a168c03d07b106069ef8e7b1c9e073c6a7412180b21bb402c8181044604842188d528243088c09080ad007e354c6ff81311db5048611181810dda109c09082d0884f109c6a942d19b661554056803d043e060446e8ee71dae372c24085830ae211c40a082d11b2515560c082231aa6060437684308a1b1db418444319dbe077472944279dbe075c73f43d98c7208940d64223844605040a183c302f50ede235926684474a3403441818282050c95140ad843e4e4a02cc181015a3cd402c8d6b08523c8421a8f510c8a10cc7a283fb028a050c1118879244e471c3c08e411ed6381c7714223830202b479a80591ad610cc7a28f05044639ac317803307f605140a092bd2676130470b80af806e03f202cc141028601647a2817d015a17b479a4059815e060402b80590a5610fc7908f05044639ac317803307f634cc09d83b707b2201c74b83b31ed50ede1118e6b039e3a5c96c8ee280b33c141118e6b0c5e00cc0c083fb015a3cd40a08143084a109c7a28f5103ba0edc70b812f1c823b8c0bd8745077a01621dbc0ad1e6a10c40c04223830202b479a8223007200fc6b58e17076e3c84218c4250a190ede11180391ad606041fd80ad1e6a0edc7a284311ea219142fc87f1244e36dc2778223007e385c01c8d6b028a050c2aa45f9830202b479a83b71e8a10c411180391ad6012401f8e17003e0fec0a1805d1a6e04ac7718c671c81155609581231c810ede11180391ad600fc2aa422384463d441db88051dc50ede0c082231ea202b479a84311e8a10d42aa8d6a844702b479a8181044635ac2198f45076e088c6b592051dc5088e0c78145028e088c79083cf0039088e0c080570cd60f7c111843e8aab04c470b43b78f063d92111c0ad0c2106060c085f900b106061118f51015a3cd40a081431e0a18842aa8f2103923d843ed801f006a00f401d8d6b1cd6385c20d81dd0fee48a41db84531e8a028440085ed050e06023fbcf05232a238499947db8aaa3c844da91c28aab088c7a88f050c4205040a387db111a155422987f7013607dc10e8e6b00664da4440882f244a077441447f7815a3cd40a08143006a00ec6b58e1702621fdc7a24555815a3cd40a08147013a))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc04c815a992f1acc1224c67867a08ba5dcc29125512e7e1b38283034629e60f482288d8f1b1c365861894a7108497d4a518f22480211ac4010469028e20380a2942b191c52849d986a64f2a128c40704a1275e32291b6936b104c7ed46f980921be2232c49708c905862df816092271714889490b86ae429a262c1db098923e6029931291e307748c948d7808e4c62432c3cd10c9218e1e68862896b0f3425a428f831a0a3a3eec18d0fb911261e5844890c30f2c430482986b620a23fcc5c50ff11f8e1c187e286730d7c19c48d580664da208bc055022d233631d93d49187164c9ba48a188324b8244ac03122fd22361ae9384910714548fa48718c6a06ba428c0531185211e246864b047219d43614837871244fc49085c50ff2058c3a381050a4520d69c6820c905316649e948078b1e0d5c2a485dd11324f1a3fdc0f502b51fe61c487b68fef0d7c2cd8813228605348ed850a8fe3164c072835f02991f8e2de88508fb716f41be8751273e0ea23d6c5b70bb91e5608591328f2716cc2c785dc8ef336946d185848db348240b146c18b7e04340b146298bba47fc3db4567888e16442b3457f8abe15741be875108f34dcc3db443184d201c400e442786ce400416443d986a63f4219cc59b029d0b861ce905a85bf18dc63b42358c8a009c31085430a7241fc95e41bd85c20c7c16f41bb8cea1b0209dc04708f104862149306817f05140a3813a816f14443ba40a380aa094202cc8830379014602c80a30ef20f6469d80bf1abe06ec02884810daa35ba028c0a300a21de41ec80b71a9e34ec6a582350862048419c834304c6109a218cd4f1a76352c11a83390686098c0348d571ac615c42bf803b1a7e13942658cc0816f01440518779037610c46ad80b71aa510c63bc80a3017e357c1ec8d3b00a2048423f8d631abe10141ef843b187506ee3bc80a3017e357c1ec8d3b00a2358c0908d67083a06ec6ad847f009e191492e91fb1aad06ee02880a30ef202fc1ec8d3b0242358c6af8d67083a353c6ab84431cc246bc6a540bf80b20f641a18339017e18a48fb862901461de41ec8d3b00a2358c6a780690242359c2188d6f0472190436c8d5b079e06ec01d8d5722ce34fa36cc3df0816123421f8cb28c53028c3bc83d91a7601446b180591a9601346a58d4f0db2355c6b7846b0dd6359a235c621082e0aba1ecc79500d109ae1358f191e2a1044778426b84d63bf42028ef684d70ffc1fe8f2c80a30144235842d0f59014623583cf0146048402c814100d209ac1fd84250856357c6b38d570c4201440dd801f007600f469f8d470f2635cc31b83d911c24ccc3368d6f0c8619e492b87071aed0f668ca91d9244215e422981f7014101466ab842b1ace353c1fd8d4b0c8e39844888d3b11be21d45dc865f27de46941198513037a01446a1426b84d6028c23591cf1ace36cc719426b814611ac13591cf1acd09ae05180691aae11ac09083d90c4209ac47093330cda35bc321890b0a2235da235cdb308d6028c31480691c5a355c3108d5b0c8a04846af91b711c20f64135d1d9232a188400f803b007a4af469f826b1a8d0f6603483d900b118a631480a31ace11ae23587ada60e01a23c9d17f05464ada3bcc0690ef20162235c05908d601a43bcc03507b111ae1fd86290146048402c814100d2356c6b38645087a11ac1ec8d57014200f448881f71a8e23848ec85788c531ba402c4579806618bc9124427828a051c4eb89d900390f660a0814701360ede354809c8147016437480a2847711f475340df81ce039454c40b78afe15e496c92df0a46468a051c05700d2028c05b840f083638cc4388ef10f2600ec71840b7814601a402c8f01082a3cc41db84191e82100c78e803b1c2604ac3148e3c8147048405b8ebb1e02009c06f8e9301463c74329804700ba460471b87f081470f3c05b8069028a051c0518e670277063c01e801c814701a406f80b71d2604840238f01004e01743f991d9232a18bc05192bd033a00ec0738e1281bf02dc034814301be0f3c0dd813b1dbe01148dd413b816e01a478080df079e06ec01e8e670c5e00ec7098027024201743f9919523b21f8c95e40df80b205040a38f1d01be399c1128103807a026a06fc0491e02028c01d8e130c5e0124013812100b2050c02e87f30fe23b7c8ca91d9244e4af48bf819d09823d6414f86370e821c1c7ae88c32375028e780862f004e04840a0814700ba17cc3f981f7232a228405140b780d20164081813b01be01a402c80b70476109c1e783df037600ec77b8e0302621eb211dc06901be02dc1e7823b037600ec3bc423b816e04847419181008e017475593f107b102de11d813b00b202dc213c6d91d16011c2138121086246046eb93eb1199109e02c86d91d6502de11d86210276037c034812106860ce413280b71cf63acc7618793007637ec0988eb7084a38ac2138c1a8f270edc02c40b7a3024fc405b804300ba0f663f8830710ea239423c83d8816f370c05b82fd808e0aba11dc06901be0f3c0dd803d0076188409d812100b21fdc11d8e0b26661b6470d423b8242037c0348621027608ec3f9919523b24af41e781bb007a18843f1423b879e06ec01d803d0c421fdc333805d008604c411d93ff266602da11dc043192e375a05bc5830af215c42bf80b68277037c03481210276) (q (ReplayFast.packedGroup 6 0xe341b192a89d1f0e2474751c786fa471a989c013001a0272410d13f12422082986c72b0b26039c42b5301869a4bda97ecf3512154bee96e886aa5ef0df41d252f590d64bce49092daa5431c1c3b94e6f872e39ba94ec6590c313d461ca8f50a19b1c1c9d9877284b70cf412d47e184ba4332074d2a12539037606e80e90fc14bbe17a8262a5c708a4970c03d10e14b7689f8d7aa59b077485652b7a27e248411f833d10414aa60f49179124a2074410490f901e243c3c452a3894a11ca950c819123e458a94ec59b121545e61af859b1026450c8bc4821871220828bcc33922f21e9a08ac1150b7e0b749ac8162a52718cc39e47a98b360d7c3d48338a52308b4114927b807a4d0293cc1db03b23ed293bc3d309c549c601e803b058d356e1a7820e8d9f1b3c6ad490987521d1c484886ea4d71d4c7b44211869e0842052c0a52325497e165803f059149460a8905aa48b00ec82d5243802e004404d52358b8a0e240b1522586d61cdc2d2850e9af70e246bd520981f246a2901c5a308ee15ec27552018df611ca8fdd19300720b1a747c3a522823a3a8facd6305e60b828eec60d0cba36ec00e51db83de023c82747a3813e056a0fec1fd0f45449e38a9126a3a70ddc89887530b824e7a8e8c6b3014e099a8e6c54f096e46a20d3c1a70599471e72987b884b71eec12d51bb832606441324fe1a15e41541058fe0a36f0da46af80f720b543ee9cb83890b8a43ea8d9d26304d1466e0ee8fa0a3270b1c81181aca3231e74971425b84b60c028c4c25924fd45fe25b854f22cf168c2714f1192423c443c88381027e44fc4908d7b05aa029c8b3885ea2eb24849cb516783c209a28a6c11900390b561c185c50ff20b540b14d9b8f36366a892c03b007a0b32889c5a323b9433603b931a9a53150c69450a78e2e1f5a715c5ab06d238aa848d30f251a056a41dc7571075116622c84fe992f0d3c1d341b38366325a83fc81f23fa04d282dd02309160b1a11fc5c5071244fc490823ea0470b1c31d82caa03f217c147c28f0bf934de1488d36a0070d747e84fdb9b7a0d227cac5a90d4a143a7bac92b10461b027b8c11f1dcd3dae1cf818483730df41d341b7837206dc3ef4f6583c608327b0c5cf02e13d768a5850a9eb3116c46a4f5581ca3b2a7a8c5cf023e05c27a4c6630ee53d1633287728f5320643d44f418afa15bc2724f398ba2455a79ad15f07491b662df86d886530ca409c4f258b2a3c9278ccf1920be42447d44f199e32075c0ee904a9aff05ac08c8d7e9e6319bc37e4f2d8b2a0d44792c0e502993c8619e82b304513c760eb90ac9e333e240e88f949d2f0d9c0d08e969d6f0d9c0d08eb69e2b077c0e990989e231acc9cb4f0986be4532782c3b31ac5393e1c485c51c9e4e5a780d03d1f6204ac8114ef188023f02751c3891d453b9e14882fe9d070d7c7414ebf80fe3afa71bc35f0b3638da3d4c91f0f510ede1db82269dc71cec1644edfa286142a489c75312253b6e1b3930f251a017c0d082c7067a089a667c5a7199d3b5e1a4858100f93b3e32b87729d970d7c8a6881926ed3b1e1c392da9d870ac41a443ab923a0eac3f84ebf87560ce275dc367034203cc1634eb7806a089a751c1e904c645f405386b31d4635ea759c65b04c93abe0d184269d57070c1324ea784d2098c33092d29d4744f49cb46d187361b4274fd29100bd3a6e1cc914e973f1a8c5cf4e978126089a749c10b05b9357e2d38d5e9d1f171490e4e8b8b2e117c3d34e8786ee0e92741d14d0a1639fe06a8dc29cf704443af81bc91a717441ce88d29cef0a4c06582c69ce70d4c3d24e6f8eda1ef2735c86b0751399e1b38c67058d1b4636886cf1ba5398e354822a9c6744941a7883d1c6539861cd86d104ca19946b14e578b824332729cd431259393e89e8162847f1fe411f81629c9715ac2bd84769c8306546eb4e3d86fa4582410d397104235ea71cc46121a138de3d3917b067107b63ce81ed0691372e04c8dca9c6721b41d34e31a2861e9a716c1450526453a714c59b06be38a40a64e2b81e64eaa714d17b0a15389638b92c49c4706849344e1f845e1bc411345fb86ce1a8c0d1822e82af055c04c85fa9c371cec1654e17a3221a4a709c0ed01e60072707c5c32439057e8a0815e9c17168c2374e0786f623143604e038e2a37fe1b492769bf745040b24df786ce0cf415882269be703dc0c24def822204d26f5c1b52115378619e832f068636ba6eec0b50039376e16482cb007e06b26ebc2930039374e1b3914f22da0a5430c4dcf8b4634bc27142478e260e141234dcb8b56056a6e3c2d1059d370e38a82ce9aaf1dac6ab4dbfa5a609926dec44b089a07d26ddc1ef04d936ce1cd87990ed61d946d7d16d24f20d226d5c03d25d9369e01e92829b4b21b48a183d89b470ddc8b083d89b3f457c1d44d9b852a0d226cbc3cf0871364e30185ff0eed363e1a4916d03da18626c5c0710459361e0d1822a9b07231490e4d7fa2ae49826bbc36705564d3a6b9c01302491c3638686189adf469421c4d6b80ee07d26b3c2ab0691358e2e8839d0f79357e07b815a9ab71b4430c4d578eca18626a9c539026d353e0f693609a97054423b4d4786ee45826a1c7ed074934fe28580d50e2a13a269dc36d013208b269bc395069134d601e93009a67247c3f683a89a5f15ec2374ccf86ce) (ReplayFast.packedGroup 6 0x74c02e525b8ca6496a477c461005a23bc991549d8f6e2494a4dc8131e1152662ce84e2a92715ec2b684e2a923042c1c0881aa91316840ad51458b3a15348a254558b3617648c6850aa5f74bec1d4543986a61eb43d0cd4311a1134e9178e7288ab14f439185970f1e12bc2d99389118e2324454914309a61e943d0831b08aa2242a10d45528721a942c79491153a524c55694210b122a94a2a922515320d34a44948ca92f22b4a4ac5490bc14f669ec83a4a9271efca2a54918f9a51529ecd3d910e5523e1cf93eea91b1784a45d20f25ed52262c78589154a24d449c9455287215142998a9f27822a9aa10d45528721a942c78589154a24d449c9455287215749128a991546126454f93c1154e1efc3e68aad153a1d441a69361a8424bda34dc69b26c11aae35587330a1d521e1c492daa90b0d341d247e981561fa2a41c5b30a66177248dc8c30e56246aa3ac3870c5108d602482349caf0e1c72b53c786ae4f1a198c34300a21a1c198822c890700cc2414431a37610c241ac3551069401e1fe9006a48f0df49234f9d9f3a430c7d381d7211d504e1a89474a147076c0e690a29f233e44a0949d986ee2762757c6331d5d26e61c389b8a67316dc99c85dc87e3144c1f85433879e0644a1953f9a2364fe47e7cfbd08263f3aa40c35d0f4951fe2c6858f135d51f61ad814ea8f70cac18154799c7a4e0aa3bc3531c6131ee4148c7aa8eb3cd40a754739f4a073c846547193521c8c4d7546f90261fc2a36c5b70b722b228bdd17b27051b061bd86c0a8d70cf43fb513b8fee0ce419e913aa8d34e0c57554678cce1862a16c3b30a3d07ce0f986849f5f3eb42008faea1bf435420190dea15750b48555443a23650967de94431f9d3e76a128fcf03aa3e72a32c36b0a1d4ce699c88c6a8c716dc9bc546184ee2beaa2fc5b706fa484aa2ed20f07513e6e0e681d91f3551160c794449c470d9c1148e230459516e2d6850ea8b3075c73e545786fa2942a24d4491d5151562c6858f1555514e19e82911b7d5146006829301e2464a6afc3691abd400604e81a1200249c28dac4bb236950e62c7858b15411f6614a87d8a857513ca159438a89f2d549da8b28a89b106c8834d37828634daa25c6a72449126e4b4849b12c551266aa81df1dc1511e1e986150c1a1dcc28f4f1d8fee232278acf151e3951061a8814ea23751048878403223551160c98228a88710047e15441881e106c881543f8b1616246785401a8022abaa1ec58d0b122a1a0dcc353037150ee31c86b0a8732d8424d8b54a86f14fc59f54358d0e0142a19c66727a150c60e2929526bd50be2c5858916b13fee10182011ff54fce9f98ad4a7bb4f74558542d9f66077c877542b893650a69da8b2a8ae718dc2b986b0a84f18cc31a82c8a7db4fb459d542583a6077c85254238b1a162467f54218fd64de2a0fc37d22b934ae29f85351a5550768c687a490d321a4439541b95f62c441398b46a833163c2c5858917753c861b38f20a82f162c9da541586d64edc28746298b6e18a2617cc4f276a30baa09d05d211e073c7d34f159e2a504c0ea8f96a8273c547da541195262b847aa8adaa81f0da472082cb0592063c7094f91a81e3e740e68f90a81f07640e99050a81b16ac23751b5852646d20acc63902b11b7e2ff86dea8130ecc13354078e720b22a01c58d0b1e162c5df5401956209dc55c47d98e621f629ffc58d0b162d7a43dc0f900bd137e26f887a9b1f0d9c6c74bc98b1a163c2c48bc89c7338e487453fd87b232e29fdc81310514fe688a911f081e3f1a816c367205937ee01b82ce903716e440d81629acf0dec6fd42b7856e359a90dc7990522486a9fbc16701a54fd69fa93f703a207747cb53f79f16075c82653f5a0d642640e78fb4a7e7126c56b4e678626399a9f8c33d065e0b3a78ed08b1e3a3e82735d13f1cd54fbe2ea8184a7db2c141398aeea7d716342c58bf6a7970d3c1a98a0a98134f2c60453db8b1a162c67a4ca1895e32826ebc369028245b46eb8348a76714f42a28b4c98132c049d993db18114f9e30585ff0e753b8e0c781951dc545761a9915ca7c72acc55c8275155d3b8e30b86071dc54f861ec835322c14f7e8a193829fcf3f9c105905ca12f425c87781d103ae41a401c8fb2936f271c4db9383139d4f769c18ac6a25b0dfc89653db84e22b4a70dc58d0b16162468d470785961c1c8118e1aa7b322b42f053cba7962b9413b8acca7af15243c453d5869e0d4c57c53d38b6613fa9e5c27304ea2b2a9d9c27115d54e7e1be881725b540860a1902102e14e3e9c7928b08e54c56256852890630d7c4099143067220c403f9314a72312dc41b538d86920b8c1314e9387023a4a813c63b0e791e8e009800d0f4540861a482f985f24e32386d1570e1a161280ed021204e074480e538d819e4e16387829c822b0e0408a48b5916a1e226e5c36d1b951fee2d3836d01261fea9bbc5cf25554ade1c992b6a6eb0d341535369873e060a9b3c03f044d4d8e1a987a6a6bb12f42c252378cc648da9acc7470f0d4d5e45785008a5f039c2974e93903e216c749535583c60d5442753538d5234ea749c28d1d253dd61c48f7525b54d3e049815aa68720f442782a1041d4cee1b78348a65301e4228531b802602ea98cc5a309d54c56343822a9bdf14e46f747118e2212fc14e52a98502))) (q (ReplayFast.packedGroup 6 0x4b046a044f78f361e643b8877309de0bc492d8e948397008437a83df1e863d3c32294cb1e9a3bfc7a18c190b2213dc37c8e110396359227bc79b0aee1e642be84f711b23a420e5cc190ade1e5c2be912b057a09842718f4d0f1a075c0ef8e911d720a0c0e5478d988630f43958c248df33bfc60c920525be3d3474884f7255e38422c8ceff1e8630642b7857d087e481496f84e31e9a3a442448e1109ef134449181d50df1122601c80c1857a133c08040218dea0f7c27b848900423d0ca83843e8043122427b86f5299610cc0108d451ad1008627b950b2996193c37a8c190b224db415e861b0c7221343c688e111be465491392cb10a2130406080ff1c8600840a88d84909b4db431c861b057a009c60c8f53109a38fc4288885232a4b2c91484c108c203fc0a88da8909b532c7ad936d0bfe0af413091f91a623a5443c8315062221d414382d31d7a074c406459189ee1224a8594cb0952193c37a8c190ade15f427585911eb6385444a8879244e21346db4591804e0124a65864f183218843c688e111be23948ca9227060e214402e8c1903ae077c4f388951c923a8476491f905de198437985ff038a3dcc2c88f6693cf077c0eb8c191be237e46fe91f905de198437985ff038a387470c85919a6a094c41c80211af9122627b86f50b225424a65864f1832540c71d862113ce13043be8d750f1a237c91384888f1b306433681df0f1912263278db709de12224f3ce3b13ce540ca658c190ade15f495d936d09d62d3295dc621183217fc31c91f90efa35d47b38ea12596460c50a4e3b8dea279ca8194cb0c9e0f2460c856f0afa3d6c6b4862b0e0234c443c8e3b169a13ac9b685ff0c7247e47a98e9503121f5c33a86e31ead38ee26084d101823852698c62b183222549658e15098203024f3c5770e8e15f41ef852925751e363be86fb1d91164627b87470dea0f7c60c85770afa3d0c28f95071aca164471d84fd187e077c37cc6fb1d71164677f86f51e8613dca838d65183216440eb8e9123f217fca8045918aee0f7c3a3857d0a3e193c3cc8911188a30fc46f875f10ea203461682ef1d2113de37a84f7295e3d0a27bc4f70dea3b8227bd50b0dea13dc27dc6fb2a06512227bc6210c9e124c1e48c190f1a1e6448888e111be46549138d312a0635540138db70df2533c2aa84fb09ee16442238891118e176ca8687590dde1b8c2f58ee51dd2279c33a92c4aa1b31142548c5caa171bd4a84d4f11e05541e902877d1e9954166b686f31aa1540e01c843300c14db601f936caa031df49688f4ca9ff429c43c52d18f361e5c89592d0a9fb3dcc8958e1ca9ef38648958f66a5a33d0439d4c19a5a253dc60c86f529f753ec20484031df153ee6b083fd1ab130669688c1929ee357477984150dea3c5aa7cc5810ade11c4168846ea9ef53dc9688c19295153de60c92d1297752ec6ae84011ab153d678f8f0307fa3ccaa73d4e729ea3c6c1fe8f2ea9eb10441ff8f16a9cf3bcc77c84051dfd30661fd8c192622539aa79c345066606a40d786390459306660c94e91e06306421194d38f361e6477f94f129a63c4aa78c77d1da2532c78754ef9eee53b63be8f72a9d71bbc78354e7983235626a2c77d1ae93066a73841b031e53ac40783fb082e104c9888d4d0f361e741e786190cbe15dc2b78581068e48dc6bc8d611aca0cec1a091eb1a8a0c2416b86fb1ae235341a2833b04ca35440ea8c18a9d70fec99e54e7a9d2539c6b483fb262153a60c786352539539e20c841507f60d1419d8f331e86536c7af91eb1c7e539c2768e9505ae07247ab86fb1d7a09940e98c19846e3062a73d4db06760d048d783088ef71e6c3cc86630ef5539677587831db9538e7708ed11dd640547005467804e4922407c79d0f360f3ca334567881e1914024922724ba36dc2dd84ef29c21e346988eed0ace21444078134a9c31e6c3cc94dca9bf191448854dd8cca1dc2060c03f01815366a6c8e9129963a84a6d877d1d49536e3cd879929a553661e7879d0b020d1c2bb856f031e1e0475292370c761e0c7504f498f361e647a454d788022252a6ad4cb1ae9534e33185110ee1534678787831dfd533e310841b25954d263c18f1aa657191c0238ead29963b249a480272655532e3cd8797299541e63369079293d53363cd87971e561df479494cb857e409aa64c3c124e523f674a8ebd0f3a0d1419d879904c6377c36988fd0cbe3c7aa63c79b0f321dc43b984ef05a6240e481925aa53b1e743cd83cf2539531601e821d24e9530e3ce8581068e15dc2b78f131de60f3c91b54c18bde49ca92ace91026237e2010c0210c3a4952a5fc461245152f67a1919511411dee288877aa977103c20d8ef29d9f1e6c3cc8ecea96f52dc77f84131e5d52ce7408ee929660ed2a5cc4e10e7552de20b841d1df152d6a5a840708263bcaa5acf1708023be2a58c79d0f3252c2a59ced500aa3a02a58c65f0da552be3c08edc8e8b3a043a28ed0a95b3d8c9998f06a9571e0477654a99e3e3c0c2018d689fbb188430f8f0e9927116c3138c93094121261018fdc84ff076c1018579109209faa53c3fd08b6189c92e8001245101663238058a5df0cf4977543986fa1634a1c46d186f616e4909462d8f321b420cfc0270c4e4af2017c02f0c5a067aa52c433260d528e15f927aa9430b4c406549f808e) (q (ReplayFast.packedGroup 6 0x18ec27584c30c8a13dc80a8f3c89ef49248c194de89873ccc7ad845b09a23122128c1290c4e0304018802118321e6c3cb84c30c8a19b449188e1098213448ca924904a1130e09486270d0e0304018802129f20f7c60c879d068a1e6c1998f3308b630e44f09229087a21e443e803911da06b40fb92ff1eae1b9492b822d11fa4acc74a41298182008460c879b0f2e04a479b86390dd23ccc322892309821344128c73b1e7904a609486b9018203540948f4100420f7c60c82510cd610e461e84cb09a23d32128c0c101aa04a47a0802129f20f7c60c84f713ba134461e89e5087610e427d85668253030401094f9183204a412884c309ee277431584d1187a279427d8f530ace220a27dc79d0f36063c16886390b2236a227bc0d5066615bc03f845d02b631240728b8c898719144da80c1025209444ee84d115b509463cd87970c761cea094c0c101aa0084a7c8c190ade15f4275812904a2153c2a68c391882125c61d425198321e6412884c309ee30fc2a98c59092e314227bc7990ea231142a98c5d092e314a261cc4f0ea2312a128c63b18321e743cb825105a21ac40fb821f09863d7c6dc86d50ca23dda261c79b0f3244bca7087711d7a3a5432e88e71ead09463cc8f53225e006a094c4c10c8a248a060c02129f230642b787990afa04a489580c10982138c27d8251005a117461c89e1189e0f5c2a78879189621d43a884f713e6130a27bc79d0f36063c31a859089871e647af94e10eea528474a425189f604a4895857d0ade030427184c1004253e41ef8c1909ee2134128845b18720f5421e919511c2537c9468da884a344ac27b884d098230643ce879909864db415e85ff0c7209846d68f5303ee087476089d711c2238c8ca884b257a00041288f63263e1b4a4eecf6705a236d2426c6210c563d6a27bc4c1225621344ee84f711060b443158f6693bb10dc9574883983213dc1688d6d0092009ca0292ca909b18d460c879d0f36063c30fc45b0c3d13ee094802109f63ccc4028ed88c3f30e44f085918cde186227dc12900420304260864522563cf4315803f183219b44709195259610fe02f8d60818304a4895802129f20f7c60c8797087e3cf406085911b4213ec21e884c89f744ac79e87970dd213ec79b4591a256008479e862b29f230643ce83450f360cec3cb818f05a23cdc2c88eb50c3e18d4428888313da186432d86551d1a099479d82371845220e3ce879b0cde186439189e490a31e5c426cc3d0e371c8c621461f87be0f243cb8f33087a191461e89dd188630e4336871b0d1244da2c8c02129f20f7c60c87971a6a087431a843d188630e43478c0a818310fc060812889f7118462687231891030601f80c100423b62244c02d297d10fe094912b087e116c22e848909f61ba42b3c63518321e743cd818f1ece36b469a8ec10ace186432d86551d32239c7b1456793be279421b84c91e8d13ee31a8c190f3a1e6c0c784f705a235b4013823b1ec619544a1861889ef306469c8dad004e1b5411d8db08913117422d8489098736541688ee4891344ac01083df18321e5c9b682bd0c723d9c244878c887f04a401094f907be306461c8c49087e2014244c489087910fe01094f90f2e3134391812922563baa11ac47d188d04a601094f91c1a070411a812918921e5c62694cb247508d62b7857d09d6532c70041c188b6117470c82d11b0104a601094f91c1a07043cd87970e76008470683df18321e743cd83330f2e0d040c78e2105961e340d78011007200f430c8d41087a360409486551c390706199856f0f2e0d042be86390c76408c70c8e2109d6116c6248c4d0e56309a010c0210a561ae426180210a565344010852b0afa15bc27184c303821bd41ef8c19046a13dc21f84c9099635d42448e2089ef008427b84c91dd513de010852b0afa15bc27181c10dea0f7c60c843e89870704010852b0dea0f7c60c856f0afa3c0c26184e31eb6132421fcc3d256a10fa261c6f5004214ac3cd87970c7644ac7a08743057e3b820e0c6f509863c0c010852b07be4ad421f8c190ade1e5c2be86b909c63d6c9ce84c90efe33447708f5f057a070470a44c3a56a008429583df0f3615dc3cc857d0f061e0435c8d751ef2075c46c8ea0839735b40ef8ec08043072c76e8021086613dc2c881cb0dea306430f864507be1bec37786e3289219b447088df232a21d47688ea91aaa3b94a6b94b3004e067c91484c30acd00863cc879718320f24249802109ee164432285eb109a072c37a84fa909b187c4ee8c43188a31042c685b70bb2231c464892122861edc3da83170f4e19d43368e2511c1164637a81cb1dc113de0e586f51dc213dc310861d29d513de0e584f711c246544268eeb039616447684117a44e21d43ce879b0f32277c62286190cca19747428f0b0f5e1afc08b4591a25618ec60c879b0f2e1cec26092bd299e00c42c844f789ee21367a686b98c764b4227bc64503963064775866d225618ec32281cb004230643cd87971dda3b4470080310e76130495e8879244e13dc44194e11c5e13bc02983ec89ef3a040eb95031aa9072e0e585eb29910706781862b0df23a5402a865303120f242b787970f3215f406a84d1112a13ac43c8875244e13dc92d87af0cba13bc7ab877505a6070435f86b9214e34b237cc79b0f32199417887728b23) (ReplayFast.packedGroup 6 0x1184244887d11da08c40fb92ff1e76030474681d7016108c64668ed88383077c058cd61240a3b62002c6e90c6a000c05680a3004230643ce879b031e3cdc36e8f3b0c9619d400286190cae196c79f8e8d016236846d5821d1d6a074c08bd2b51ac102c60c486270792122443c92270fae1d2c92d40058006008479b86dd1e7619d405686270c6a306400892ed03ee001469a804f9b42118470b8488800b0044976800300423cdc36e8f3b0cea192c0568627079230641a283330ade1e5c2be822d1db22014a518e0d09d63cf42688895150e24cca7f4003800a1b74056800308b611740278f5305a236a2027c0050dae013c056800308b6028c76081cb03aa3b9474c92df240a014e00d877d1ecd013e37280048007001436b8005015a028c60c86e500a63d4c75e80031bbe4ab474a81d3256a35a2001c627009e11fc24f9007113a226c00188eb232a489c3ff94a7016217dc138869280a7001437280a318320704029847f237a045a029c0531b92077c69e8dcd25be48146f6877d1bd1070605192ad038239f40ef92b51a99070605181d703aa4ad46a840c184aa198436940539bbe37240ea8dc4800b02b4051802129f21e743cb818f000a014c7b182d10c721ac40948db11d8a11740608d710dd23d5c0ea8ee91d3a481496f94ee81830f7c3cd85770afa077c0e98f571dd23a7496c865b25be14a4722937d1eee13f45344053800a008405680a329f23064313845b256a35c4013922910f2489c02986f71d8a074c7748e9d100a4b6470e812b1c89014e6b883df0f323d5c21e864503ae34246db8ee91d3a1d4437c8f76800b0084a7c80ad07be030423e8c190f3a1e6c2b787970afa063c02982d10c721ac4002937d14aa298421e845d1b2a4db490284eb038236d42688a76800b02b423e82d1004253e4094879d0f2e18e435881f7000a028c118845d1b22077c0ea8d951a72363490286651b6a1df46dc423188fa0084a7c83df183208d2002c0051b51014e01094f9015a0f7c060847d18321e5c3cc86fd046217fc69a80531ea636b422e88ff1a0621f421e889f007212740d685d5050e1f4a029c47d015a0084a7c83df18321e64313845b1a32340c52e8439087a14ac01c8053035a22140fb88eb25fd08c623e80ad004253e41ef8c190462116c11acd03256a10f2029c6750c4e11f432583c9294e49741f3887900a616f447987d70d861d64258838708f108c623e80ad004253e460c8f53046a18ec7b382511b5a23fc43c9227022e1ebc6f182311d31094610e8251260a3b92128c2850f0649cc2f78f46846b1e743cd818f1a6a18646d681af88ba2982060c47d0c9630643ce879b0f32063c31a80c10c322a04530845b0dd21bdc11a81c7046606bc1f384ef0ea2538400d41af88b600440d78c190f361e5c4428887232a23dc36185f504a23d9c895873b24a60702128c45b0f2e29f460c88950e4607049658a7710f635b211acec1068a0cec74c8265046e285a060c47d0cb618d460c879d068a1e6c19d818f0cde08d422d845d0dd23a646d68d351d82099411b8cb2815b02b478180c10dd23c1a060c0211df20304785847d01823c2c3258c1904a223ec445925d00920fa2060c0c10d0e02b478186350f3a0d143cd8333031e195430c8011035a13ec370822c89f702b47818635255a3a140518d351d5a074c1f4d2b51ab109460568f030c6a008477c94f918321e743cd818f046a117c6cc8d351d5a094431f86550cb63c2c742867525c909463ce879b0f2e186453e86890dba3c2c32586c3046608dc8fb8e84846b340c5308590818302b4781863500423be460c8dd108fe08d4443889f0182087c7568d351b3108d6027879b0f3249741f4863f0c9e13bc3b88f12818323dc42386dd1e1502b605180ad1d5a53c47898ed101821be46ac81d71d09087e22f849e82531e743cb8639043e1ac2060d20529a20efca6040ad83aa3b4474292df0985028e01094f91832030477c80a31c0a44ac0948f030c8a3f740568d990cda237c9138117254e374208bc04f08fe2462056c0c10146381401f80211df253e408b8ead015a3c1c22f86e5046a3c2a08bc07f0182028c702803f04de53cc15e8ed0814700840608ef901463c1c36b8f0b08fa2b62051c0d50042030477c94f918321e743cd87970f32063c34381291e06191430e866d11be028c4ef8c4318721a3c22f8c0b1b32087437e84fb022e495c78982511d0913ee60c856f0f2e15f431d81a309d61e3478740a3818204a478186451832028c2ff863b09f63c4c2b394c71d09159e06a92df29c513ee06081292a11028e09480c11e06028c261d4f11e250946913887507920624406925b0eb61d7c3eb8c5f0d12313a051c0c102523c0c30e80211df21e743cd818f04a21864332865d1d0a028c785425187be0084094843901823c0c30e864518323be433688df0d0e53e41e4879b0f2e27b449789e10d121f5c22f8d991a6a1bf47c7854f0e2e1cec78741298182008460c818f0c6a04a477c879d0f36277c30c86551e1611f461d41299df21e743cd866f0c321b74785847d13c5030601094f918321e743cd818f0252094431a861f04a218d406080211832063c26184f7a9963b62261c0d50f3a1e6c2b7857d09d63cf442884d113ca1642128c129018200c406a802129f230642b7857d04a2)))) (q (q (ReplayFast.packedGroup 6 0x1e6c0c78d691ae2197c08b86188043000460c8675256a35a46ac861d0c82116c0518d51027634e447f887910fa23b444f8691004234f40cf8d4d04a64d420cfcd59078e06243eb8d550e2e535209dcd35022f17fc31d8d750f0635948d285110efa35e2051c0010d661a1c249826f0df90086240821e8003000c01080010146045c0e58f1e822f53a46ae84352621028e00080210006028c37a8f1e815b18fc32a86570cb63c9c7958e890cea1c040c487d68147028c37d8020814753a40008ee10042000405694e91d7a028c7ab8f0318320d1419d94cb022e3d6c74a8265008e08dc1da8c1b10661094a5e40ada9d23af402b944903a6045c74a40a38dc60082000c0210002028c3718f0a8147000401080a3000604ec0568ed4827704ec056c0ad0dc635c209dd4cb0006357479492c12691028e00080210006028c3718f268147000401080a30c3a306409d94cb04623dcc3cb82511d3a075c50a878311c23d2c8ca84250e36067a128c4ed05e208d63be8f768377075c0dd42318f3a1e6432f86d30dce08cc08b823103be5162118cc1929b206ee023805882770004010813b084a0724774413b8002008409d86e71dd104ee1e7800100421e743cd818f027618fc30c863b29c904ee33580572892028c30e8c19268e04ec3718f4a8277228413c40018042000411a8ea90042000411a82310276028c6aa8251232a06ea13cced11dba3bac173912b1c0106ee051861d18320ccc1a08ed1004e12242aa81bb1b29094660c818f11c22854740880f0c763bac3c191af084a3b7211ac23102761bec60c8d51022e39f40eb932a846304ec051861d000630647798eb11aba3b54118919511c2285474486f9299908c660c84891b3a0874a51928b1e520af444a8e088377114c10e80a124a24a2a09dc003015a4c442198f1b1daa000c90287831e5100060108231015a008411886410146187460c80011ab2077c33688df10ea04ec74281171da104ee11b813a822f15dc2be866709da4b2417891c3234a10942914001804208c4051861d183223bc0dd82351a72528c6ba8001232a238499981170efa1be46bc4001983222546a0936d04a2149c3be80011af20abc9a28d4c84a33594212933c846b30643cb8799004e077c99988e111c64654425823483770fa460c826f0cd6512499988e31096237c47988e1232a00841188641014619d430e8345067615bc3cb87990afa0f540cf892308523504361912b04f206ec128842509c509e662a8c3d0d1e12a413c839f0fa50fa660c826f0cd6512499988df11e623848ca8021046219040518675068a0cec1f4842903761b0c12884251aca0b9c2648d41225635d2214c233046e4d446a643e998324ccc471884b11c2465401080a30f2e1e640138235846a155213dcc3b04a31acc35f91af04ca306a11acae115c61a3c56c86bf04f508c6051861d0006306477988ef1b3a08c499988e1232a08d46ae819f1daa130460c94a31e52225470482bd23a908d60018ef31832529478d823505ce44ac70442359de63ca444a930f1c1108c600180a31832187477988ef1b3a077c9468d5c8147000c05186ef1e450856926949e814730643ce879b031e0f3ca7480a31e063d4c16886390de636a440786191d7a00b474a863f0cbe3d5c11b81a5039702b46b441a583a6011c10a949e81471b8c37d80a282431dfc7a340a3831e028c090880f0c7246bc21481ca8243045c73e81d7015a541208bc1d503be3534056c4292621028e08b80a3183202b47b1804f094a2b52056cc19266623848ca81a5015a009c0168d6d024236b2056c1a50c42306495e80ad035a06a431d8f670383225470c82bd1dc902b660c83330ade00fc01e80ad1c32056c21280e51715069660c9393009e007c2fc41178006063c7838639016353c4a6140a3879e30643ce8581068e15dc2b7818f014652b49998639101e48dc3a28f77299653b2051c0a30dde3b02051c8df10ea23848ca83cf18321e742c083470aee15bc0c780a31ec60b4431c8db1101e48dc0168e9d1eee4a9472291eb1e960b9c29394fc815b3d1c173878329ed028e47091950c420f3c60c879d068a16043cd8347066615dc2b78797031e028c331923726fa18ec0d1822d1ece04846b6878325963d1c26084250f19028e46f887501460f3c1a2879b066615dc19d857d031e4d4433384ed101e4df40d291af234a08b42188425023a148a051c34506661bbc1168e99024208dc09d8d6c8043000c78b94e91e6613dc010404f8f3a1e5ca1d40219e7a00163be87831e7e536c7974003804253e405180ad0006001479980b11e7a045c02782311b424a2c76c82bd1c1a535c43c9227046a3ad40ea81c0846b3064a628dd910721b9479d4231804253e405180ad0006001479980b11e7a045c0278f370c8a0f2460c823104c20af476c42318c42122443f84611e7a15bc3cb857d1c1a13ac2688c9514c6346c34587171165045e0948230809f07dc056802100060014799862118323cdc08b8f3b0cea013c0018021000a3ccc051803d043a3ad40ef843e822f000c01094f9014602b40028f3301623cf408b8da1043a08c675a81d51db2070674692df2481045e0018021000a3ccc051879d068a0ccc3cc807f045a030474681d7022d02c63108c190f3a1e6431d81c11d6a04a469a8f371b42) (q (ReplayFast.packedGroup 6 0x29ac17484cd1dfe3bf4214c5e70bd2455a1dac49308520ed4464881322860d1c1ea8339141201fc34384730fe2299a214c493079e10e4335843b07a616c42eb83e9279e147c082874700ae243c09b43f7a79e0f3ca23811f13a10fa62da85b314f50f561af881322863a2c19c43b58b360eb62a485dc868f204c8a18d3f1e110bf622e845b1c6d0ba640991431e12134428542bd87a6167415e84e505cf1c5406a8e28857b0f4ca4c42af87a24ee4238868704fb01fc71b42798992132c7144251879e107c2069100846b12946cb423189a20f72110c0350885087e86384fd206d085617492b08397039c0718b8e838330a40728b868087010c210805c8377012401283f6834b064430c8011249500ae22e802a833f189c244413b83b642a2094c0332579045e1f7851e815b52bca558f4e80a70d7c8b08a08809f3ac476684f11d7100862f794c8800711fc23e8de6800330640c78001092653e40108057015a53a4001804f26a2199c407861b0c76014c46e8253235e469422185110a56045ca69845b28ce21f444f849f02523dcc2408de8825304a4240823482531df46f641179e063d6c7ab8ddf1ebe0f1c013845b245219d432484810e0221fc52e88b280a702b402784ed0cce53a401080570002124c19d834100a646bc8d284430a2614442a78e3f060604ac70a803f057a4754a794053831e02b4027880f0c764d4411984ed000653a401080570002124ca7c8c190f2e1e64029845b022e3b24094944905e21df4766412998721df422194db1d99045ea33887d1096116c01381df04fa313c6268c9301631524a1c40539da202b402784ed05e2130a027c003015a53a401080011832013c029861d01623ab4742804703760abc11994b11e1502c600080031832008405694e9009e014ca33919511c2285473e81df29b21d12029cf031d7a3a54013862708b60854914404f800602b4a74802100ae000424994f91832013c7818e95004e189c22d8189245221e477094cb1eb61b947ab80b10c9a014a058cddf1d2a0d1419d8f5704da09042408cb680a73c0c31383c70926014c7ab86750fae1c047af866329b60882029c2572961013e00180210002124ca7c8c190f3a1e6430e804f1d0a075c50a81bb11be08cc43a805308be366469a94c50bfe374446b86d31e15014e05694e90042015c000849329f2306461c84430a56534a027c001000602b40108c1928ce46544708a1529b23a02001c0ad29d20f3c010800118321e743cd818f00a6000c7838f53004e11743108dad007a013c7b1865f0c3218ec7b380b11d32075c02380c11d8208740d4805d0fe646540e040c183ae191c83c40b18006063c3cd879d015a0f3c0278f630cbe186431d8f6700423c1c01394e91ea630649a888dd255a08cc0608ec11bc6010c02e87f5109609f43be839f00364cb4772404f800602b4a748f53031e013c74c880f0c763d9c3c18f470cce4694288819e809f000c00080531e0e11746d680ad29d23d4c3108021004e124ca7c8c1903ae011c1d682af1bc65314760400380a602b4a7483cf0042000424994f918321e6c0c782d10c7204a4027937d101e197c001845d1b5236c46c88d8d0c420bf2001c18f015a18e4a74800301623c0a029c0ad0002124ca7c83450676063c0298f07027618e409486b3101e3ab406082651d0a08dc60e4053815a53a41e780210002124ca7c8c190f36063c01380531ea618e4094804f26fa203c75e863f0cbe3a547ab82370349014e010802700ae02b4a7480010926045c22194f918321e64310922110f2465443a88e1043e313c02993310395014e10f80ad0042014c74c8647008e06fc16987530ef6006a029c0ad031e203c31d8052843f02b4000849329f203040948ee52996014ea6d8052833f1df400d4117815a53a40108001092653e460c8c39018204a47a981d7235e3a62060c0c1015a53a4010818f1d7a3b040eb8639101e39f2060c0ad29d20f3c0108001092653e43cd818f03be074c7a98e95009e199c9be40ad8042015c000849329f2000c60c8ef3015a3c7c21e80c11e460b440948d9d1d6211740ef8c388183000c77980ad1e3e188400084930042015c21e83c729f230643ce87970f32116ca338d07149a30e443c81df03ae3ac476a8e89299603047948f270cea190485340ad8042000c7798027000230643748f230c4e116c914887d11da02b40fb92ff0dba3c9a056c0031de600043748f2308b600840138c190c4e48a443c8635078e1e743cd818f040e4bb40088619015a3ca415f8ed48043000c01094e9022d00860018021022f4ad46ae40a389023752010c001092653e40c78021022e028c6b68d5905a218e409481cb1a72203c6a88641033e35320e5c3cf0002124ca7c879d0f36063c16886390252203c30c863f0cbe36c47628e9d033f07544da413b879e1e743cd818f1e0e3c2c31c865f0c31028e05183cf0002124ca7c879b031e1ae409d87830f023d9c7bc804f0cc64df209dc3cf0f3a16041a385770ade063c7a38f4d0c721df491b8f4e814700e4051411780420f3c000849329f230643ce83450f360cec2b7857d031e3d4c7818d6905a218e40948da9101e186475e845d1d2a197c7ab8265046e32c421683ef1e8632ec77085312996138c65c4021a56a0082051c42d00c9008601083cf0f3a) (ReplayFast.packedGroup 6 0x1d161a981410f32455c2e68e0714d114ee348853a8c570fec315453b8a7625c2373c3ad06a61e8229dc6b90a7605043228651131a16d424b85df1192450c1e9835307b239cc43b87150dce27244de86f381ee13aa373c5b50dce177a29dc6b90b4e125c2da86510282177c46488d110aa450c3f686f30e8a14ec7394745950e28e438dc34d01ce1c9c9c083a48de71bcc4c683d92706281a379c799131a0d4c1ec8e87147a45441d2837914351b9e1bd87a08dc34fec46446d3892e177a35cd48f0ca104ee09d90e68d27412446446918b1a162c536468991324f1a336c1410b56455a328c7c712b519364b4849712e119163cc8f38892316a4248462b8ab6031a09cc13923fa21bc1d245f78bee437c7da449d87a21aa424e46258e4a0d4c43b8857123e0c7c6a1424783c602ac123461f8d4e29e22ebc37d0bad18361b8815a8bf30d4c703453186c214c22fbcfaf081e106c86745f587a61cdc2d284ea8bcb1c8c8ae45d7869a4bd497b41158eae04522c8d06320a6074c7c945678f2e05042d691568aab457c0a6453b8e461c94518453185220c2c16544fb86a63a1a27bc29106160e2c17f44d19052133644c85e0898b17742da8a60898700bc0728a8689632a1c01789a889530df4314449f927e25c4389894a893b16ac04c8476885347fc2ec41a5834a10a2248c3d127411226140918488f329c49c18a0e887f00047368f531ec636b42628ec08853031c4b143f78b8e147a1f4d17307b10f960ed81cd2149087e10f90b887c7171c29043dda17641641058fe2878b0e3491f43b588a60f72157c2030af109ae105826a818f0abc06343ab84023ff2135c4611401031e1e7826b057a1bd40634347a3be135215ed11b081a108c20c910484d7031c37a826b05790bf62e6858484d70f3c135825187fe102c7df40c7818e094215ec3cf284909ae7dc84171f8909461e782511f7a3f0c1fe8fc684a30f3c1288409082a440a128c3cf220e100c88a414b81ca0f44792814b06b601fc8c78a0c805f00bc03285ef079e094421485f104d509461e785f129cd031e12883cf05f9022e20d8ef080cb00bc1fd801100ca031c017808b05790bf61748fb9080a3eea174c41107fe3f0215ec3fb0c1a18141e782e91f763f0420082bc85d30fec3068605079e0ba41fe84130ce63f12174c3fb0c1a18141e78fb9080e19cc7df408b818e00bc1fd860d0c0a0f3c174808b119209442f0841508121084339910484a31064128408b805e204c8a1808b0672282403f868708e6016c4f042e9805e016c4f4408b805e0fec3068605079e0f540459101081e0af63399116818f031c4c342af87f609e20cfd17b1051031e0cf8493055e0af446488132286031a15ec02f0a8a1782157c02f07f612aa13cc01100c1063629588c90bc1062e0c5818d109d067e249802f130e14ec04185e080630a0c98e402f806200bc0cf83e8805f17bc2f480110292005c4b182af013a00bc17e82e904f20af44b4802f08c20eac50442e9833e25da15ec3d107a61de42f28ff8834b0f3c00884a900be10ea0cfc963033e154c15e419f8062261a043c36105220c2c3fb403185fa52540438031005e2324409914305d2031e78483390a16282406a807f0e2a1a1c9018976810f00bc04388c90117204c8a1833908c22822043c2fd292901b61fb8a8c80630bf4a4a8931005e0bf44b183c5118e232444b88af1026450c1748f090672142c5048a670062067c315834710f221f4295854f11da1ff438b8a6901ae16cc530843f011601ac03692ff0921020ea3788c8805f0bf423c8987093a01fc24482fd0f3e18141e88615005e020c530921f0e760ed453b408385fa11e44c3848900fe00bc1e7910112c60d7c2cd83c50b6a177c46488d11026450c3f68f090a1628247e888770052189438b868708e624c45338a29068e153c53480d707c60f940418a0101021a2c3ef408388e63bdc77c89e121a20f041898a4522a20ea413a8a12805f0bf423c8987292a0bf423c898701060224043848906be166c09e878f118e232440991431e12142c5048fd110ee189438b84570d1225c41e791011dee3be4309860d0c0a0f1430a85b51122031c01780b3034a42840c480550ca61f7a017c0c7030e00bc41387d507ca2192244c48905fa11e44c3849d8672204c464949489130bf423c89870dde258c1af859b00fe12944b486fb12e216d42ef88c71192248440991431e12142c7e880d50e2a25dc274852b0a9e25fc24488bf128d12268a1859b10ee25440a4931d12963b1c4c987c7030911e62f88ef91dee10a21dac72322190abe25182ae85fb258c7aa897705fa0ed42a98986886b205445584d487d33d5454143b585fa14ac2cd83e9092e0f5446483b50a9e3d5453b43e985fa166c21a88c91eaa0fa221fc0810d161f543eb810f07ca1d5428344358926204c19c807f22862824343847312d10fa629585dd076a16d42a78a76876b0fa42ee42fd876a18543cf8605057a1cec24982af12ee25a439182fd1e1e3c3421443b589260f3c21c83b5086a241c405866b0876015c7aa8a83087e03547848133027220640828539123e2a2c28593cf0e2a15a493b443f879e0f4c27484e50e2a15a43c2878b0e8e14e428f8a8a855f167c15744358926204c8a1834707aa3c2419c850b141201fc343847314ce))) (q (ReplayFast.packedGroup 6 0xf4429585e11192450c4a383cf13190f463e685a70c0a18541e984e309ca03dc39e43cf8b4e0f441e9858d06ba52043d387150d0e352c275427f8b1a520213cc3c3078242b211ad0810922076c0e69098829747fc9c440c7818e08d4032898707a209e42388473243e161c2d585a90d0e13141e784b10a7a17744648813228609fc0a589ae84f3031c2008065130e08d43e683d10022005c04d940d0d0e06bc33685b10a5609e2219c35b1e490f3e2db877a84ff1e9c504835d132d031e063896300ca261c26282350f9a00441e88017013611c423985a30d0e264c4c6893912e225dc2db8a090932463490540c7846a06bc33685b107a250343438963018e14ac3e68065130e09e64a38847131908d60328987046a126c11a83cf002209fc13c91192216018c7e5840312c509e637486130c0a09e43e686b084f309fc11a83cf2232442c13c912284ff1f3413f426b84160804860423580ca261c262823507f600bc3098605079e004400b87cd0d62027c219843b087a14ac0d680b304d61bdc21f8fcd1f4a3df47dd8fcb0c4e23ba21fc1d9078242a2219c01100bd085612c821484d71f542db89f0846b01943268986835f01944c386130c0a1e5c0d784330d6208d42a48f46846b01944c3823504d610ce0178065130e08d40d780c7067615bc1e8846f08e210043cc8a5b0f2e295452c858d0d0e27f41ae87a7122a248472b8a11050a0d143ff826888030f3c946843a846b06bc063896308021bd40d787970c26181411a86b10c9609fc21f44018dea06bc06387970dde1bec37587b512c608d413fc969131a1a3c4a342238002399472c84c91ce906be0d786f5044509e62008962844706bc13f84a504f20f3c111427f84fe005c40a81af04fe184c3cb86050d62192c42586f5078211e4219827888f31e5ca24847890971bd421fcf07079e3c8c01780171ea6100421f8815850a02ea325c011002e027a13fc7970c96184c30286b1035e00041cf86eb0dea1bec3da8815109612346e08dd11bbe09fc6e4484b800200bc7858e711eae09fc76247b5805e0d1419d82691ec6378c760848d0472285a375c3cf0f69192e1e781af0c961bac3dacf230df60f3c0008e5d1baa00bc7938345067609a47588203047227d2325c1af0f6a0f4c01783d10aee15bc6f2864b1ba2114c0008dc10dea1bec6ef8dc908021ff23dac3d1079e06bc2b786eb08ee1ed42528a550dea4c1c3c647b587a215bc3758477035e00bc2468f0b094a258c20193071ae11bae1e781af0dd6129413c82238f1a258a0d7c52b0ade1e5c3cc8065130e00bc1e783d1035e11bc34387b51e763c5c4258dd9091a2a0453e8a050b6e16341ae82230bb1212e0d787ff8ade0f4423880170ffd1ed62b783d1035e11c400b884b0f6a1ffe3ff92428f6b00bc00187b490971e5c2b783d1035e11bc343852b0f3201944c38a8114fa28142db88478b1a0d7441cc7e50f4d06be01783cf0f2e01944c386130c0a004400b86b1013e09ac7918f631e0e3cdc6d6847d035d09ae0088017013e00043cb8815107202cc77c826b1b4120e624b89689067000405982031d69205653e8a610d1e28123d7c3450f5d203620384211f711fce2468dd88f6b00bc1e78f2701463c5a3bcc0b31f3651ca370c001044d130e826905503a63e2a248d08b03a242b223cc9e113da1a3c4ea402f805e06964c380658bde0692017c491005e1acc3f9880d12d21b844ad402f8baa3b4c40687f30b6e1b8c24884c50d661b7437286d70f9a0f043488a510bbe0c5c1c483870706231c464892122861ed43a3802f00ca05cc3bc8479139e270443b91511379019634885d50022005c04e918523c614ac26180650f4e26943478996805f16dc40a8a1f02e600bc4cc44798d2211e240ad39713721ee223cc4790bbd2036248864c901704040ad4805a9720b1a3ffc17301711fce26289928ef716d454046e18b16515a266c4cd278d130e3488a6d152226bc50685b70dc112461e884910dc61b5ca06449189861b8c24844c38fe6131435983d10ef616dc37187ff0b1e29442ef83171192204c0a7814d00fe11c42d184c28fff1b8c262877b0b6e1fcc35983d1135e163452885df062e23248a187a50f4e1a1c70594708ffb188401981db26951fce1e8849309221fcca0687f5931a00bc49c47f38fe61aa43438493092213144c9898d0fea24948a1858d0f4e0d744a347f58d664e5c49f47f38926124434386a90fe624e40b987fd131a16343fa87a68ffb1fcc49c8173098a245449089930d6616dc3dc837d12b51fd61a9835d13f51fce24984910baa01944c646e18dc217623eac9d513c222fc4f647af800208a23c6d4bb29511e161ad8205029d01b60d289870b6e16e42d9806c8efb14f42f0477b952200bc4d947798d2205cc3ac84790bbe1d6e2db85b913a111e646388c91242450c4db939708f22a423acc001068a0ccc14082288eab0d4c9084745869a3a1a368d14127d11ae62ea93688ca3163c1a886d08c8b16341a986d0881f103c7dd43299e4a0394194453b8a6a043440d44c58f7e13142c6898c898b1ae426281410b5619143cc866d0b9a1274328893f12fe251c9ea8533251209dc4a144c58ca21ae40a086910a7629b43a289c70c8a169c533853d07b2247445684c48e8b19442dc87450b4e299c29e87e507b1) (q (ReplayFast.packedGroup 6 0x104c000802b1ce2076c983805c80570004015804503aa393496f8e790f02008473240458c82104c00080451cea00843c18e64808b00043cd87970c6e1cec39e84c10582248c6fa402b8c82104c310826f0f3a0d1419d879703b600ac3fe824b08a6238446f91d90af207dc3588637008a4b1c13480c11bd208e458140c1806647640ce91950252061c1e387970f3217d438f8d131a1a1ad43eb40458c4200cc8ec819d232a04a43938db4808708c417984130c42010c36b8045004e077c060805d0c8208ec4da8d9d235e363202ec0011ce200ac6d84045808a35c2021c23105e6104c02180450dae35c2022c0011a92076c01986210f3a1e5c32093330ffa2384229919523b204a42bc819d03ee1ac431b87271ae9010e11882f3046e06442098621000216042bb856f0afa009c0ef80430dae39c4999823b11c2239472d9195060e199c40792cb00ba18dc111804507e2389a021c237002223c40ef80270322104c31086d704f64ccc47088e5232a47641838129033a010c02e80e7008a46bc6ea8e351c1201c401d914684f746bc7934237882609bc000834506761e6411b8e4d1a9a076c62288f10dae3a2413d8e9c846f104c310826f00020d1419d81d50dae099460d82371ce235c401980c085e7000472c862305e608046cc86271d0a4c1c6ac8421004a0302313c0011cb20bcc1008d990c4e4c1c6ac462780023964478864a85e7000472c862305e635642108025018223c43258e8485e70d14137833300020bcc30dd307044d0bce0008e5903b60bcc605423184de04840008345066608a41188e591e063c1c10181db18163c0c179c021296d08c609082310ade16042378001068a09bc19982290c360bcc32186470c4e193422d8c8b040639e437c8e4c8c9b3cfc37c8e8c8c4f104ca5a94b729b63cfa30dc001068a09bc1998229024239a4799820308b6322c309c41100423d0a179c56f0b0211bc000834504de0ccc11482f30826106c0598d6103b6184c2308615a60e3682309c26f10663032179c001055e02cc22d8b48855f189c019820327c908c600087971e6e39b47a980330c5e076c2098231055e2444470919523b204a40ce84c1053e1cfa157c6430c8e006c37c8e98846300447a980010f3a1e6c31e8f67046218fc323861903223a62118c0011cda18bc019891111c246548ec81290e4e0672090c01100021e741a285810f360ccc2b782f30322196c37c86190dd24a6430d86dd0dea1bdc114846f0c2608c415786150c9a3d9c00d802102411936000864d1cea39e4010877f1cc919361018c0b1916076422d84611ac24a6c6d046159e263c3c010877f1dfd0abe2b7858108de0abc77c8f070c9a4a6c30a845f1b311936a7d864ba35e3bca157c0110ade1604237879b0f3a064430c861b0df2192c79b8f3d1e7e1c0479d80010166061c1e386750c921f5c474882726460abc6d081d925363582325c3fd082a104432591c31e45192e22d86150042359230ac001066615bc2be92af253613ac0ad8615040618ae1028d888c2b00041a08333059e1e5c5cc8c95193248f463a423180023ad47288ec51d823ab47648ecd030e00cc33a845b078e192438088b310fe3d6411884151bfa4abc6a8461385e61bdc1a286dd067609a48fb42f3a39e00841794605800239f472881cf1aa10bce179860504e315f42bb851f00020d14199833b0dba1ba437a86f704ca08a41f082711d1a3a447528e9d080a11f42788d0a87c315f42bb851f1d72013c75a8ec5080a11f468542718c2609c430a82371836307c1f08c208c2b000473882031ec509c600081cd04e239940598e7909e2101465a46138002184c0e68e651ce239e4278823718d9184e6078c0b07c2304a302c001068a0ccc19d8e5d1d121b7437486f704ca3c9c1148f231d6208dc10181cd18050bce2bb857d1d9e181417980210a4118163cd87990cae1dc22fac033232a4764094872b0339174e000879b06661e5c1a08633100a4a4a0e5c33d065e0b1a0e0c1cb038116c6008863918ed159e0068122898b13142b38ff908b63fd22b3c45f08c2441a262d1211ffa117488844b184ee0ea224fce57227a1c4a24ec34d2919126e0c3862f00661f7a248c3511d0d10063a89378834b0a4411f4011834a152400843d38baa1f4a008c01112b610042ea8011127213144c99439131a159c1e9897f0b9e060a1e9d439131a0df43a885d70c5225442c483d312ed11e61be85b70b1a1d5221fc58f0f5a10a690780c68803175400891b087a703dc2fa43cf91321eb2063c35125ed01961c583ce805f0e34140917c802f14f49da40118f9a1fd43e680c700ca261c2628011093a05cc3ad83d3118e44fc008802f002e02e4906849e87a719342ef40c7802201944c38691093a51fa036c429098d0046008893900ca261c1e9858f00da232440993c712a2251c1ad814d1e4a03542fa897680db01944c383d3018e124c2ef85e10b6214ac3e1806c87a700443fa43d1a92e24721e7c30b26bd00463e68065130e0044a1e80c7092618ac0b983cf1192450c1e884a5128e26341ae93831fa2299a1e8c9fd14b2400c52b43cf8bbe1df42dc89c8835f1c8ca404011879e1f340a081af0b4e455c0088017013e05cc6af8065130e031c26286050c2a0f4c25585d30a9e1cf427143cf818e124c03289870f9a) (ReplayFast.packedGroup 6 0x384a218c01122990fc600886ce87c300446ee43bf802218b21dac0111ba50c1e0088dae85e700446f042df8022355a157c0111b6509ee0088430817f004405f4271802231da125c01105bd0906008937c84770044363423780224f0a118c0110d29088e00893c0837700449e8419d80224eda0cdc011235904860089260818b004492b40c18022486202cc0110c310076008801c8067470c3048450800b00fc95c40038006001402c8032814716342db86290bba0c5ca0e40599da2106c0338d54809f16349da40498b1a16dc41c404380764d32019c0050086000c0198ad48087010c002866b000600040338059038e198402787992892311460d91af18761afc1188f2680870124021404f800a010c2c0856f0146013c2f586ef260e11dc25540a3800a46bca5d4059800a46bc33580670f1a0044001800500860124335800100ce51240c8852b0f3a1e6c19987970f320d046218c450bde31042c685b7276a177461688c90386450c30c8877184a501c2ad404fa35e52d2024c5ef078649ca023c5931235010e02180050006011c3cd85770f3215f446c80ac808f46bc021c0050006019c0218edd08463552021c043000a000c03380011dba39547548d551d023b44323804708d60abc77486d71dc9010e00280030002019c01980430de21bec3728ee50c3a39546aa8e811db23ba40278047142a294c6e688e11b2a3b448ca91d90076120a021c00500060004019833306820b1c61280490085013e31180591dd100ce00080331ca901262b787970afa139439f403383a23a02002c0050dee00140018001068a16043cd83330ade1e5c033804925261bd437482291d52013c6aa803308de3b6405180c1082a3b42060c7971886302c39282031ecd028e0008e591cda105422d8c38806700041a28333045230946028033082a3c1c1018e58809f355400081d91ca9012600880010f3a1e6c19983410592509c2e98049253a186432d865704e23b52024c60f0ce5010e0008e551dd60a8c700402b800200ac7288d9104163b02012cbf706ba2f42010c1cd1d0100167708003800a000a003c00103b607547264005878217c493940038002001405180030c4618740cd8e508007030400280030242013c02180a3033a008400382d30002012430888e111be476491383c1018a009473c40c580021e647a4877509de496c72e8025804a03120c3d233074501260018043014603040ce80210f321d4c622400785a606740008e4d1d1a3a7473e81870c4608dc320824b000e01244708e891e923a943a692c50cea08ea0cec00103ae077472640218182028c0218121000a000c0278001004239c474e8647008e06ea010c0c10146010c00280010c82008402381bf044621d472888df142a066e3788e6c8043028c32080c10086000c00280011c9a39f43118025049623848ec819d11820a7c0fb80211b1a066c11dc6f11d3100860018021018108de0008e4d004a190412588e123b223040fb8623033a0a7c41f8d8d004300841729254844719040ddc1bf10ea237c12540c180ce028c0218005000600046a88d611a9a352432381d1049623848ca86f11ada3d646ac40598482013402c40a38242028c0338d688147048400180011cd23a540e7804315a9018e22f820b15dd010e09080210085013e3728ebd1d6a013c20e8062809f1b9475e80011ca239f40e8879b03923ac4051890309de3e3c010804e81471b9475e879b0f320b4c8bb8ecd0f02018e0108eb8808752dc7998f4308223c0a001c0050242000c3728ebd00423ae43c086f91d99000e09080c1235e000c7998f571e3e11f45a540038242001402191af077e0304000800301663c5c79d80a303ba358498380630fe606ea051c799188a30ec35f848d1836094c6ec40038242001402191af077e03040518223046e4b0c0018b4a846f00040dd847d046339c44788d70844700042c085770ade1e642be8d5d1cb63c9c0ee8c4518761afc2408c1b04a63752051d3070376018c00180a31e4d018e0318253237106ee00083450b020ccc2b787970f32343c6868ced0de2387c648837d08ea32341d18d0302534f7c436404380863ac496f802107c1010e46d85770afa4b2496f8042818346bca5a94f480bb166ca09404583b6073474a40438042148a019c8331e6d00ae000802b0c5639b2015c203040236b2002c121000200147348f331e0618bc01581f7006635a420a81d90be606ec0238f1f235e3a52019c34504de0ccc000861a805704840028f031e66184c0908005005600840008e6903b235a49578e151e0615bc2be8f4309ca132c6478201260e36a2015c121000a3c0c0008e690c5e00cc118879d0f3615bc3cb857d00423d0c01586b108a62354440882f033a0a7c39e8f5b09c6132414f879b0f2e1d0c68887251eb500ae0908f43000239a431780330ade1e5c2be8637279a3d6c2938881105e4e740ce4005846200043ce8797005602cc77c80330c5e076c36b8f3b0c82010c00293330ffa2384229919523b21ac4094819d0c6e13049ce8f3c800b000405986d71e76010c77c94b5083635840028e470c29001600080b30c5e00cc3ce879b0f2e20b443f80051e7a18dc39d86b109820ed2021c0010166076c77c803304de0d1419981f7044e23048ec88e12666106c9838d60805708c417980430dae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3548a287f106a20e94436881310d624843e28a730d5a17049bc47ab86f60df41bb89cb151e143451f460d8e2a18323bdc73d01f6451417442138b3609bc1a8818f074a1be4029941310da08144188212877f1f143bd42e9877e0ba4714461b8e2a21b430d82cc8f5306540c782c905ce0b1a3bec37d06a2166c3be478d86fa0d440ca818f0b361be473f85548efb1be489385548ef724d44c7862b12f51d6e4c48f6d12e519e6435913f124219e23aac3531a8e1e923a6d18d290509e613c831f26191cae2dc921c8e3f163473946f99eba0e92375c54927691b3e29c87570f0d0ed60a183b48d5b3cb454446799af647449cb450d872a06440ca811f0a19197636682648cab16e42a486398b1a1772306c0d5228917fe90885b51455137e29f85ea88c31e1c99383a8877716348ae43b58f320e748b642e985d20ed451640ad8b82471a034c5ad0c1900861d88020808b1c944dd403b894a11ba010c069004200ec30386170f2e1cf40c784df129a39d40cc89408077063c01086070c2e01a43cb873d042639d476481911d4207344e94021808a01a42c083330ade1e5c0c88195031e00541e082c71dc61ba437a80f7015a0eec01d846f004200ac6c489ff1cda118472c45918ea628fa1ddc1910bfe1812022c06906661e5c00380ad06160112056c9eb032a063c16482c71dc61c5406a80f71c522652022c79913de0ccc3cb860f0c2e06540c7877313b61d4c1e08f5f05920b1c77184e10159001e0c8818f000e3af472881d11cf9001e0c8818f000e011473440698776064c0ca806906910efe39287231459073e2c883bf2126073c7d541d5a0a20754841462da0da42bc1008ff08c3f3e840e7908a8bff003c02f4069801e00540a0809b00d115c60c9819506c65114a1a834889bf2624392894c877f07640e68f9e876f0d8c0078193031e005414383b728890ed607189a68703395c3f592308267015c099433f86fa09e613c88c285d30394073899a857b0d5c97e4279923e1fb4a4242718506187a128c1410f2e0dc48b642258c5a0ea2109c9f70e4a282a0d5cd67075105b61c9826c81e70e4c0f4826902820db41a48297053216c40468093003902fe36687bc809f2df43a98b32807700ec1094011809e0cc41b0833f002202fc163404f81e60e3471681e906c245b46cd804f02da44e40d1803d047609ea0b6c1ab009e0e3407981e906c2366c8b680111c5a089416687ab0c6e094436b802f04f6025c75b873b0dde1ba412091b30a4e0314333866502da10f426f93f323c50946134827104c506ae027807f071a07a41b08d9b01e645b471687cd0fa22e7c11d920d04f6024c04b91251c462dec55487150d0e1ea2027c0f322a20e340f4836122da0044716931d044e1a1c0d08ea7014e0f8412881ab0a5617bc3e387cd0d52013c5628b7d12262cca027c04f0b7209e49d385dd062e0e241c088c91c6233aa13cc58702b6500a027cac9156e013c5634251834218e41c692b9005e19e432a83b483570d840f48227256a06aa125cb2d092e2caa0d5c0f3071a0d848b681e9044e068471691511d4e0f848a782b3263a00440d584ed0f8e1bbc220824b21561f4408a84e927662d42125c6ef014e04546228c2d12262f320d5d31d0dae00ba008c1e901e60d841c680111bee0cc41a44011871a07a4008913906c203cc1588349028605440d581e9002244e41b0838d01e60ac41a485710496160c237424b871a07a4008913906c203cc1588349028e0544800401181e61a1c0289151071a07a400885ff0d5a4a9c9698262822b0af49fc82e904a23ee2062c0c504f2466c82a40c5a4f241ac0ef8f8a80230e34079868700a2453c145915103d20d846cd916d007638b413d82250cf205441da83bf018a17cc32e8655078a08d41f08011022a17bc0be4115871a14945578ea31866045462d40f386c20d043cb879b00020b2407987af0c6e1cec1b0834100020b1c1c6834501e6089c93880f10d9d03ce3e883610682000416382c9068a16043cd856f071a03cc0a88043014209a4131824b0dc611ba079c3610682000416380d505921e6c3cb86eb01e600dc07c873b284e18dca24871e8dd70d841a08001058e0354164879b0f2e1bac07680f10e76509c31b802b0f2e017ca2486f88dd70e341b0834100020b241a2879b0f2e1cac39d8d5f02fa1d0c36b802b0dd51d0e13491bb07c11cae1b0834100020b24a1386370056017ca248aca8e3f00ac37ccc1518223b2c5c246eb80021e743cd80c504761b7411a89d28d9f00041a287af044e1b5c13d46c7918a058a358c6af1a751a6e3c7859311111a560f8869a8d235174a4a467ba2821c4a336c273246118ce31991988cc316cc2f5465f897e046c291464d8026138a325c7690ec60162323c5350f2518b690785dc8c570df496d87eb018d189e1a993648c470dc42d680f5275518868ef84d68c3b09bc1d445b183d2098c8b585b1044d15561a88555018d186e06a949a8c330df430ac34d0b364bf2309d07f02c5184640991431e12454c3d246098fd21c4a2fac3511e6a3c92038c44d01750046038803b002105660ac84728be719e432f80588bd716242ee45d3812a11c22bcc3531b45149e33d807508a10046008914689c70044a0744cb8022363a264c011282912360088e40890700446eb446b8022) (ReplayFast.packedGroup 6 0x6141b48d3683030ebc4a08007031e06440b6800f00be0c540c084790bde1f4c0c28369077901161d78007008911e61d7800706250ebe007894102da017c2614021869e19e200ac18f02da064c89c800f002a357c23c809e800f25040b6802106c60ebca2286e9000d0ebe0b683af0ae111e601d857b2351091e35f8246808b2504022827712ad0ed62e391a4818726243918972805319ec8f24009818600a400442518fa647d4189416d8bfe15041da825104de00543568353131e25b40dc837d0b8221ac49087b90d6611e430f80b9127605b4747895288f3150435685ff131e25b42e0826f037221b48a1886b12424de44c184790efe1c7a39ec6e504d917fe1da87c5050a06140c98191076a0e6c00a86f70f320a14007818f0906017c18a93f5128115061288988803300644ab43bd8f320e5c8b643b5877a0a1c4ab85ff0f320ef4128826f0e7a05041b683b522da0dd44c48353074e21ac89f85408e7b0ef414382510e7917fe4c783bd050e255c128826f131225248f2886b1242395c4b643bd878617fc128826f1312255c49d894923ca21ac89f83bc8bff17fc356c3c312ad17fe2ff82511306187e0ba80188bff09444c4826f04a217fc9e586f10b1a17544a2894912da0de42da862724261a3c833861f12c917fe9e5800f002a026c0aa83b50bfe0e9c4358921129225b472b898e8a83150449d461b86a636941d3454192920ef6389896c877312dc2a6852284a31f2c1dc83c304a225043cb854122da0ef40c143b987720dc43e58184877b0e641da83951292254c0da8953131e183c0c886170ee61d4c84f42518f96186c12883bd20f6060a30dc3bd0c35187e951895e898706440c784c30d5a187a418c03f09d120be276942c905b1d4496d853911690026025806b0011209e14b937e90330a0c8b548158b1a1c949178876901f0dc4a2d4805801a0492171c2ef05c6034a109c213278d04ee09d80b28fff0d44435886d227e204c899812d02991ff6812812b1f6509ae1358fe48feb057435c425b872e096a3d4c2730f511ab613786ac8077168c01d45d38b56174a3f9c34d1c0d10062db8400800b000400247f182863a6a045c41301151fa619a92ee8fbf000495c465f8b9e197a05fc39b017d1936006864c8d5716a435542f3866e0bca293c4690a4d1ebe19987ae8faf0644407469d8d3a353a0dbc355268506260c481b68fab0e4c9c647b58cca47723d5c3431afd055e0a081568f530de4719478d866a514a3bec0011aed18c63188eae856f000415b42f3868a0bca36dc15d24c90f1624c85e085330a6436d43b78b1a2b821c8c1e926a50ba63d085dc808b25140c9819504de01141b194450d0e014417483b10ef50ba61b1826f288a0edc174826f0d0e01441c8817913061a1c4c4894d131e0d641dfc54900910ba61db826f0326063c1b182270132005497383c105d10e460c981950f320e441a443b7931209bc0c9818f06c6089c03f94450d0e38dc49a4045876e25140c9818f04de0efca22822b22720dbc1b6807f008a1df452383c513411df6022807f0efa0de449a805d13111df649a8a1d078b166c19c8819123e21da1dfc3b7128a255c1e283750d0e1a9c3548989077e25923bdc79726750f1634386a70d5225941378051032606541e2834906da1cf21e2c7990bfe26241dfc3530b2e4f221dbc3bf128a064c0c7826f078a05243bd83b7148e1df440c891f14121a1c89c80e914491df62cd8193031e0ce4485807f22b628921e2c9450322064c0c7826f0efa0d8c1e2822724c605cc1db477d877e25140c88193002a09bc4d0836d288a1b5c1338265073202e21dfc3bf12891dee0c78270877f063c13883bf02920e7c39ec01903090efe0c8819304de24d41b69445077e1b5c13243bf84de1dec49a836d288a064c0c7822701320efc343839307321df439e8353151e086c51f477d9396270c4df84fb0b2e51dc436477b926a09441c9839b0732254c4c7821b12751d6e1cd83488e7b06449f4867910da29bc54791430b2e4d8a33cc67927d11ab60c8818f098607340ec8f968ae315c4010465d851a4dd21dfc19103260efa138c36f04e118762c7941281d7165407585548c37064c3cb817b062a0c4c1b58d368bff0df41bc8a208b230e4c184416d8322064c0b6450d8b1a189a022c04514490efe1cd865c85ff1ca438e85fc85d306540c78367058d0ae62c6853a8427204c4648646808b006451a8a37126a163c1a8804514460ddc10985490bfd01169b58935003228d451b8045072a0e7c30781910c2e06540c782ff0602047c3b8854914660ed43c983731192234441887ed0c39011600c8a35126a28dc15c804506f6163c1a882130a924a2215cc58f06a21c7c48e891f115a1fb4a418e871466288c15c865513750ae628680c7147500662f783bf126a0ae44c48019032206540c7877d0f520ba419583010eda263a174c18f0efa0ba43e28a4085d30d441bb8e870c361be215dc3951ee100664c483bf126a181c00780190c2e1dea15cc3bf126a181c00780190c2e0ae439e80fb228a0ba415d42b985724c8215dc7ab0bea2a1215cc935077e1ab43da837d018e17d443691430b221e3415c82bb228a1d6a2c8c7470b222a1408f93768d5b24d41df89890d5a0df43dac7c5131d1ab61a883a50df221b438a88131e12)) (q (ReplayFast.packedGroup 6 0x209409f8163064a0fc42c686788cf71f344d64679a46a2644325c7bf1315187e0b9893c8c2f27340b98a488c1b1d1c9e94607836a06f22b8c3e513090c862b88323064115c63c883cd07920f2c2de875111790f961f2857089934e5c2408d7a87e30f341e483f0898726c42ff89aa841321a410443e589920f944b04435a286204c784860d0a150f962a5843507ca05d449b87c50f9626444c5837d0c0e15dc4be4435886a0f9649e854b07ca185c3e584c28c2f15343e289910b8e12dc41b87cb10d6136c4c543b98b8e0ee2307c73705d90f961f2897c8aef166c2bb46078a6e0c82302d485129d10d60ba8434898725d4261898a8c0318042284435886a24da1f2c5bf07ca481c36045f39a66458a264c4c90be517fe1be83208be71f2c4c54435878e0f344ba859501ca10d47964459863220ea190c3cd079216f43a8845925b509f619087151b9e524c343827d243d15de1be83530aaa183437c44c98ae20d4c264893d0f8a26441be857702ea24dc2cd85f312ea1674315897d0aaa1be425b91528be715c42a184c28aef15c42958553098625d22b8c95902ee15c21f8c3f1116214022b8c4c9127913d638a87a70d0e373a26cc5e3002913263e5898b09b2132427a454181ee451227ac7d109b225641bd83530d8e179c09f84f507960f3434d85ef021a136c435899112fa4e444ba44f590da136a278c37b0d8d136e1a993e889b313642e1896e89b31f244ac85c90bde0d4c1bd8e0727c21b1c4be8975020a042c955876d12a913262e185c514fd130e1e383cd0e46164c91c83d887cb0f341e4810d0a01093e2e7928e84870d8492c420989b2157c26d41f582a24d9c08041d587ca0752039cd5f02e607d40398209181246d40cac093011a003a039c17502e60da414880f71abe0afc1ca8141232249cc69b915100e61ce43988015048606543e942438ed61f4a10cc19302e1085e6af80f706d246dc10b82c680e701cc14882cf007a06748da800e832b358c0ca926c841b4d6418441f583ea08641b4829101ee357c15f807f02e605d41ca8141168615242c68243118e23244658921107a450c3f384f5068a130c5a0824f168e083416787150e721cc4a40878715d61d1c26586c91ac508360f0807f032e085c575835d0419093e0f092db1d8e1d4418b8b01014607a438a8aeb27360b3a121c17303ea08640ba8b430b1a0da42a4829101ee357c15f8141290617745a085b70986486c5a341f582820da407b8d5f02ea0a4415f817309ea090c1b480f71abe05d410c83a910da20f48a1835305220afc0b9807309862dd43ed853916fa093c16787150e721cc423087a50e8e165c6b18b5d0d02065404c81f4849f078403f8197042e083457b424382820da407b8d5f02ea08641d4886d107a450c43988ad06a60a4415f807f02e60e542c6871f29061c549b882cf032e0adc0f082170986083457a421982ea0da414880f71abe0afc5bd8219099201fc5708549049e2c3c13a83a90d2221ac436886f1242210441e87e709e2090c05382e11ea22dfc7638b7689e305d45bd80f71b9613765af849716d1090e13a837915f24f540f1820d0486065c0e882cf04a31c543c5424f86d20a4407b8d5f057e1324570817516f608648da814116d2093c0c98093012a2be45af8277092e1a42127c39505c23d440b88b7f16ee15dc3ed915104ee2be210cc39502ce13741778d5f0a82067414880f706d200f416787390e62082427882bf02e605d410c824f04a108660c0826684130a4407b83691abe15040ce803d059e024c0b582bf02e605d42d38141181213d40f0821903ea49b43418209119d15066af8369052203dc15f817302ea050403984f5a4361f4a278c18104d913766af829106d246dc938808d033913261b4829101ee357c15f817316890afe91287371b8d082638a92251abe01fc1b4817302ea03dc14884b709ba416c14482bf0992152486284f120ba2bac5a08b45041216cc2c6941d0bb913c63e985491212358a245c29109160b3a264cb0d16862bdc5ba837904e64f549cf8539074a2df44368d63107a1d1c1068461032e370a261cd5f00e603dc2d383450282173c7a884b70b0a1a0c26187e11cde1f4a261cdcb08a1061e1be879103c60d3c0c3447983d20cb414b8229103200f4007446b8b4e0074275443185de0bc49d443f187960f3444443e18abe15743a884fe8643168c714850b01aa247475f9076808f14fc4618047123a159445684de84d73fec13541f98b1a4224263414f864207fc0fc9281029d0ef63548488875f0a5c13d43358782004216fc4f509e240ea120c03f10e108ee19a916e846f40ec82284f1207d001e00385f28463001c32540f3800e03ca111c0070991073e003870c8377001c235419d800e10c20cdc0070f69065600383f08327001c1f04191800e0b7a0c7c00704810606003823a82db001c11b40c3800e08c2060c0070445016600381ba808b001c0ce401d800e066a00cc007018100560038058801f0074003c1930f96064c1d78941000e063c022819102da003c02f8f19062a183c30386730dd2185c0ca818100320da40618151059e005439d4019875e001c00c40c3801e250402f83af031e06440b68007062a181c30b8d5f0e76030c0e74193875e25040038045032205b4007805f062a181423c81930306) (q (ReplayFast.packedGroup 6 0x2084435427b871223d2119c04b03732d040aec27715b9012e553804b16ee1f3c2ca8b748097012c0748b1e81bb166c40889150f0a2822025c26f02ba18141b092a915ea067c5ad838d0986231c464946b104100265bc8009009603745bb81b9045f1f2c5ba41b980961b6a06ec97904662c7c5a080dd16ea0e241a683a710d624849b78b31062a08ba06ec1490b8a0e241a683a710d624843dc87b70c9244fc6bd83bb0a1a191438e8729051d012e3e6804b0ae200245bb8b790b1a2c7c064c877228617aa035c2850b1a0e342e281e9072220845ad88c70da62d92025c009163e2de42e2838912f22a9c1ab859516ea06e45a083a710d644fc49092351af61edc3dc804b0c9203240a48357074e21b4409859b22ba189c19c8f090cea01ac06e82fe837316540aec7d116e900265bc85c5071200240a0836902ba2dd42d081b916ee1e5c10d8b3107260a448a8919106922bd40f081ef02f22d041d4834f10d621b497d91c70d8e248441e80a70d6604143db87472066070c111804503761a1c16781971ab506e62e2838902f22d040dc83531d1e21ac4368b31227e24848a18393246a1ee408286b327c22db46af91b507ca2d6c9c18af503d20a0c3fd827a82bb00245bc815d0baa060c30685490c0a086c26a8b310b120a448db8b6c851f1204273400996f22a9c2ca8b75001203263e58b768013002457a829f12f203243e88b40819305242cd835b0b8a0e243c8813f192e189c8ae886b0d1a1a2c0a7913f1242217c91a87b70f72032416a87030c920a3a307c54909ab0e249da881b0c521354598459582ba485a004c2330b8a0e244bc83670c1a2d041a883a710d621b489f8921102648d46bd87b90b2a00245ba85998f960a0c8bc8b76801305243289135090200222cac33928822ddc2cc859516b6183c5b6460d85020044302c30b04362cc2117cb1f16822b743028597045e2d6a302c877123e1fb43e2930116f108be11783378f8a2de2117cb1f045e2b0c30c82a582ea2a9a117c22f10da4c02117c72506b220f442a91430a16488c5538687054a03549ba82a9272a0a2c0cb8af5260202641b6886b045e0cdc11f42a586fa372c57a827703320e8c152883510d60a2c03f9489065608fa2f5cb1f01d22a9c43688c9260219545a0857182f22dd2270c81d124a1fe491a84d58e8e041403244c38b3616dc1e6c4df0bba177c5b6852b092609f21e5c17716e906961c5830b03490c862988b1e82930c841e5814909850f2e27084d5131615c4190858f079a0f2c3c7813d0cf24a7a26ac7c309aa2642270c5490ae113562b885b70642163c1e683cb0f2204f42a4929e891f0c2c00841c99ac612dc2e881c90a45118e3b680be884b0dec9f04321864215c21f8c5cf02da05c21f2c08f012a003a1e4c5a7078f00749de43218a9224dc1f88571064216343c8860d0c3e50e44ac43478f9a060a190c32112fa0d1c3e6898a868f262c1f885710b6e24dc2f580d512b20f941e3834712ea25bc24c80c112c10f1e1e385870bc223443f6837d0c090f1e2f080d5119222a41e483c7079a162426a43c991a21fb4463889712420df42db83c9079629d4a42848f1cae28bc0538a1923b606ea1f2c37d01aa16dc3c883e5078e0f341e483cb0c9619ec2c585d9118e2324448889308c61a1c4078efb1dde3bd427084250ab519ee1a385e114ca23442c387ed290a289a325c37d01aa16dc325834714ca161c513834d290a471c435886f227e24848fe9463026a1d1c0828a5f090212646bd8a4f138a153c9bb464b8b16192a2f5c93707e215c44ac85eb0cf6162c4b3467b87e215c4325c5b70cf517ae4ac85b70bd619ec2c489748bd70f940c18069012a023c0b68dcb12b212dc2c385eb10d62484263800f01a60a5c4aa45eb86fa0e94a42834f13f10d1e1e383cd0b120d1c2f54587896e169c39b86f287e30f941f8898484130d34393820907490fc63a6858912ea1d342c589670e1a12dc49b874d0b0e0fc44c587b506e21e5c0a086230d5626442e68585089a112c118864b0fb7173425b816d1ac64ddc0e4c5290a9e07223a6c93707e2262c3a687b58f8626423a6c9590cf219ea386c32112f9185e1bb82e887e315c41f885710b1a187c4ac83530c2e19e62da896e8c1b0f341e5813f0b724a7a2ffc4bf023603b48b843f18b720fc2261c3e503090fc609f83cb079a1e3c2c68889119218e2190c57107e2041408884c3133e17fc4d18321135a16342d983cd0792177435688c7133a22bc306806486430c843e189b0864319e419045ff89860f947b544c38ae20fc426185ff12b11ab62c6874d10ed17fe356858d131617fc3df89908d5b16cc33dc5dd11a21fb41e683cb0cf64a7c191831b074919ee192831d0749192e1f281828c2f0f341e582e906460c9494f44c3821a187a1f8c57109860fc41e483cd0b6614048c588cb0bba1634325861707920f342d985012316232c2ee858d0cf624f41b885b307920f34280918b119617742c588af120a05cc5218a4b1f2a1c54340c7510f0d19ee30b87c312b1192e2b883c9079a16cc280918b119617742c6864b0ae216cc1e483cd0a02462c46585dd0afe2642261c4ef0cf6268c26185b307920f34280918b119618e43df89ac8cf70f241e685b30a02462c46585dd0cf3163433d43f187920f342d98501116e) (ReplayFast.packedGroup 6 0x1b1c05a83c68e831ca438e837d1cae521458d47338d76060a394c5b7167e2cec59e814b1601011e5b98b2501ce2dfc5b98047164910a61488308858b12a4a3a8b0080e317541e982ed0d5e372c04c84730df610a41628070887f10fc007471da6022bf2386c58d0b122dc2265c2910ede132a26bc72309ad1c2e0008ec2881f445c045840f220101f60b6812100f91aee04686ba8e0712dc27246f38ad612fc40542198732086217cc0e7008d05a61b68141023605a40b3816d05f204840468ed6875f0234049816d0b5a1e5c2e7836d028212dc9bb824f0e661cb437981570cc600543b9839903d20a0c1d781ec8de71e5c2e784b726ee093c39685850cc61dcc00c8f51089e02ea358d31b0d6110fe090904e80e302640c186af05da1bcc381843f00e21c2c951855a80e343347a88071230d1c2e2e78e4b0a451c0e6e581830de60bb4357809902364724900822a8de71e5c6e585ab0b9e050425b8585089a007236dc4b70b9e093c294852b0e8e18a2363c5a7096e0db40a080bb00f216143cd8001000649bc1f7818e8d77024c0b646b1a3720402300c1e90732173c0a087970b5a19e431d877b0e160a6c00984bf0e8218042c24693898e337a31dc36d028207a41c9849b0d4e09c4407863b0e8119ee35388188cf31a9c407467583d20a0c11346518b12162c5fa41f9956a07e455b464ba4d6131a322c1210691052e24b814b1cad187e2a48d288b23070c2c8461d9b3e3cb22a9c4a30aa610ea30bc7270f1508262a180e7041110fe176827106de1a9440c803d00624d02183c549087d08361cc871506e205043cb8e2b0e5e1cd41488d37060e07bc0e1819d04190b6e2c7858b177906260c482da8c0b16e4302460f8b1a177c8c693828c1b204c89d46058b6a2fea24dc79b23d105260a4849a831305240c445fd8292228a2f5c1490bf916660a488a48b2b1fac72b40318732050c354836703d20a0c5cf80311b361ebc04b81811c5a1d0a2b8c4390cc635ba27ac6a901324a8a0dbd1430f1e4d8c9168563036d0e46141839089cf0a5c0c944e183d20a0c1cc81430f32174405f86cd1cc20d248be870f05f61dda26ac37f22910a4e14181e906da0e640a18b9f1b363a5c0c082690e8603b471682930afa4fda214c0991cc50f2e2da85490c2d0d5e1bc82bc866f03549ca42ff8a922052152c4f50f4908be8bc88c8802f0c2c00b41b98a924e9a0aec58d0d261952063c5490b1a0c82029ce932439002600487c500a500265bc80090b822d92029c00916ea16d45b2400980120574117400980122b0c0ae8b75054a2ddc0ae8b7503722d0419b805315ea05745ba8b650c320bfc0638b1f161621b41b3859885ff0d7c26a405382ba2dd419b814916ca166c1be835f027a1e3c4bc861904f6031c43586f900a615548e387210e2e1a2c0a780d70d76407a0dcc009158605741e540cf819e04920aec15d05fe0dc40dc8b410f7e2de421486a716ca0d5c2c4858b16da2d6c6678099163e20641a68b0b09ab1afc8e3435796ca0bfc0ae800915861efc5bc84290d4e203c0dc8b4102860d5c585839904e207a4141877b0d620acc5ad8b1f0da6483c980442982ba0bfc0dc8b4115ea0d3c1b8800915860df45b283cd161610a42c4858b16da2d6c31186ab0d4a3e542a492250e5a06041d2948d0d2a21ac249801912424de42638e0b0e8e2cc4226819d0386130e18a8304885305740dc8b4115ea0df41a7815d03722d041f5c54905d10f361be834f1cae09cc40b42ff96ee0bfc5a083530b1a057416a8b6d075a0d4c0048ac3119223448a187ed10ee3a1c58f807316610d5e1be86bf019229445ad849901321aa49518b4e86431f9443b42ff8372057216acfd1231a137a0dcc00902e62b0a0aec15d0f7e06e45bc428f819e0a043f4812483730574a108aa70f9a2d0421483ac82bb06e416a8af516ee508455387c716822d941478b5b0da6125c464815d1026450c58583391412458c03f868700622c7a147cb7728420a3c55341b996ca2de416a8af516ee508455381b916b61b4c46388c91242204c8a18e5706722824585807f0d0e12242148b4083732de455381b916ed0b565bb8aa7033e2d6ca10828f879a232440991431e120ce42858a091eda035403f87150d0e480c5b641b98baa1f4c26188c71192248440991431ede3c2428591631662035438a832082bb0de4553835f28421e842ef40c9892e1afca2b406b86c20a441858f1c801301ac5ba87c5001101ae36d87c700132de40048b0b093e2d92025c3890f2204fc89f892105aa217a00bc36105221fdc270400996f2002403580c9002e012c13783710d4e09c4407927b22d5005e00b80c995ea1f340dc40178f2e012c0a0826f03d245443588b310f96512c5ba8b6d285e005a035cb7900122ddc0358af502ba012c0dc8b1f02f22dd42c680c8846706a41f5883082bb06e43e88b750b1a183a035cb7716f200241198b1f06b2012c137806b168205740f483890726208472f406b80d615c2119c04b06da050413785c50c1a2d0413d8233166109ee1a985090fd63a1a119c1e9072645447518d9b0f5e070c0c7415d9d1e2cc2025c04b168205741198b7700962d04553838906de09ea0aec15d15e909ee3e586a710322dd403f861c84672a9c0258b4106a209bc1198af503d209ec8bc832b018e)))) (q (q (ReplayFast.packedGroup 6 0x2bfa3a1cb370e865242322c143049e4ddc7a493850c8921a65598aff04362c42432c19502a24dfa42bc16d277d21462da91289097428c425484da00a40340e89008909742340e890be908f0e2c24d483f812e0e340f483631da616bc0be84e7069120e61c6828106c648343b085b081e70a040794837878205cc7a8811f04e2063c3b9c1c30ee50a7641b829d24d120de38d829d801a0a72138c28103d20d8c13847d7871a07a41b183490f361d643518f450fae14a241ac25f0609200634388008fbf1bbc7a887df038a132a17ec79905f920ce62b93b5186120c62b491e0904b1f7c02f86e9007204ea357c6af05da44ac115481ba61e4ad4166481780be3a7c1488eba901717347374227868a089a3f2cbf92922339a3efd28d2616017a3dad351252a4efa3cacf51038913369cc84cd17211dce3b7830489cb198c9504037806e139214cc4bd053116be04b85ae8ec33d440be875b832a0544382c11d104d16be04880990e090a663b38298813b16bc04e9267266d09c6244827104511d060ea905d211e074486147338026003498d83f08e534b8c116471d8166439c0e890948e370a040f4836325ae1222388ce4b0a3d05160a291ca8e0b05f41d883f0825740ac7e3812b208d1bce2be871106911b262c6858b19791b1e21184171f751b1672b8b468107020c26f46bb84ce1f7c37e456b8ad634ba34cc2751621074e12581d28cf70ddc1bc8afe8a8b15145aa463b96c2125c5b546018e72459a2d4cd25098e33a22b6c37706f2329a29ec0e51a3914562d4822289c714f45e142e7a2fe0b9c8e64463953e1264551443f962e126458d42d78b9a118a138c03d24d1092e04b847280e301c49f741d3887e024400740df81be2a940718b1c82d316e42da8abe82af1e640f4875a82970deca42407d9f6242540e990a880e317540c1807d00e2357c2ff819480e301c403e85d502ae1db43a385cd073a052c3df81410f3212dc2d385850ff605a4138830f0a56153c030824b01320e44469847305ae132e37d86f51e290b5e28a8ace84971fec1b6814109960f1c25581e90506099437e87df0451055e2e681410f3212dc2d385850ff6055c3ed807902d101f62ea818300e201f412581570ec60a4c0a582e10f7e0db416b873b034649ba16bc1570f760a4c2ff849d02960b8418991b906da138c937812100f2068c342823082af17fc24e814b0b9a1e641b68d630c021b2436283af02a2055c25e801503460c4c0e591388497152403887bf00fa1cfc927856d04961d1c3b68511061e43843c387bb120e243487e9143115a1dcc38f85e108fa2da2125c7bf0e7e0b842e680bf1ac61ac43718dcb04960c54956830484970c3c46990eb213a410c87f82d7049515b63df873f0c761db42b6463b861e43ca2b6c2e10b9a0db405f85230cbe46e40ca86f28a2b2054570407d80e217542a4818306da046c35d814b00fa15b498786010a3a145437d86f708e611042628115169118063728d628adb08b4115803f024101f60a5811f0d76046c3df86010ada46fc03e863b0cf6156c28a85131ac61b9437186dd045600e421e467b8e7e047c187924f21e518ee0d08e668c030db4399815a878f19fc99442718b9a05043cc84b70b4e16143fd816900f2059c3ed824f0ed20f1c8e1416982960e741b682e107e21aec0b481eb04e2358a265c36d096e0504363931b00f2059c294938503da114225ac11d001d12761ce85cd1cde1db47a8811f088b4ab421443af845a08ac0d0812084e31b94116414b8d321a8c11880d98dae358a038c14b168e0f4c138807116c219e42a48587164a0d342c580d928da2b241bd82e881b3161c5928715096e13042d68797028213bc2e78585088a2dac1a6858b0b6a1b4c17488c911960c7c191832506ee21543f382a711121e1c3c580d90e0a12d432189010ec10b0613a83a884e30f4c0a58b7300e22d842c58b470f2e05045b585b50da6231c468913f0fda09c4564837b0e2652145888b2522a21e5459b4271829601c45b585b516c2162c36988d10fda232442a8b4704e21c6c592427196c22dac24b8b470d220a4c588827515c5052e2a483d30296161c3fd82c100e219e41d785b704e2162c58c8b57157a4c041a6849d10d6471c24092dc84e30df43d6933911a21fb430086bf0e3a4d0413843af82960db41e986790b0e0b042db80710996162c58c8b57069a12748e384990d7e2d24582854f075e19ea265c14b07a6161c3fd84b705820df403887ad0952234435387ed0c761d4c30084cb01923d4408f871d016a064c141801d08f2034a14ec29d0c164b4a31dd4851631052e2a4814a8c034c0458d414b8baa060c038942f0f5a23443f688c712420f4c0a586010e81132e9808b12829701c41e987970bfe50bc1b68141276a052c7a891511a6e46e4090414b8b6e2cac5978b2d02960a4c57f42c180e20f4c3cb85ad0582175433c8715030612dc59d858b0b6e05042e785850a9217749da88cb164e1f9c7a8811f0f0e01e43a393770a52153c01942c185822cfc0388b3b0b160f4c29e93b5164e18ec39442c18baa060c0388b3b0b160f4ca1b85ff0f2e050433c872f0e6a4ed45938395023e132c9af82c1032a01a23bdcac7161e127c5b447779582230c55a4773967e2d144618b148e9b16d45b547438a7a2dca1e3c5cf0b4e) (q (ReplayFast.packedGroup 6 0x1b140dc433180d20cc207ec12101f90cc69ed85b50a92176c463889701fa0a6e2e78e6f1ea21acc14d4069a7de16b43cb85cf028601a425b858501fa3d4403c80ba80d34fbc03880fd072a3d448dc927500d20cc4399810086630dc43cb93031a6d0ac61b885cf0286011c07e8e6f02423d448dc87e124ea486c3588068847b08f45db429d869e19b214dc0a710a108f65d6806d8a9216dc03640fd808e03f42a481f30cf608f414e87bf0c760ac424b829a85632cb4a0b8b56853b4ffc9ea829d09b908f611e81f2853b484431385b503f103f614e869127da162c11685b50da6231c46889210fda0ac43df941b1cae03f4a3142b1856209cc3078b0e85632be427d8ae8853b2cec59e8aeb164e15242c585b50c1e4ed45a287bf168d0a6e8e98b2a837332bc6568c65037232aa11ed3ed092e08b6583827315e107e65ab868f15e107ce59d8497167906e62da860e8363113c0f940df837601a201fc1b1007e00f4034405198f20ba2023c071008e17540288391077a1aa43ac883f00e2011c14083350baa01c4023805103720a041b181e90d5208a43ac83bd012e0e443e687c7071a08b406f823d2366109c12f8ea303f108f625b814303260d2414d8145204e4c6206fd4210a92037c9da924f166a38a454d41b98b5e0ef2028c071008e0a042ea8051037208f4158848f05390ac61408051071a0d8c0f4849b106d0a768b292630e3508f61c6836303d2126c41c41b980e2011c140833500e2011c11e80a7050201443e687c7071a07a41b186f30372173c0b982710dae00bc8df829d0fad06e69ff84270c6207e41c481b8847b0a041c681e91d4d08e659a91791535074e2e68e6f0eda20d20e4c54f2555048608f876d039101460288801066104765888ac901562daa07ec75315fd011e03880470f9a17543e3812101fa02f408e817d0ec2357a08ec54910d2109c2c6829528ea03b43a9849f165903f60908071071e0f0411e804703a6153c0388363050e1f343e381210b9e05cc2a483c10c1a50841c784b7023a071499c862907621d1c11c851f0dd210bc07e8f911e420ac427441d380e204841e085cf0baa074c15d811f0f69074e0388363050e011c3e687c7024205cc2a483c10c1a508408e933903a6059c8dc86db2342473c0308f150761074e0388173284215241b182870f9a1f1c09083c10c1a047499c838f0e6607141d883af04721f7ca1586e903a51836a108b7f155a2dac2da85dd11920c168a1860c847b0aec08f94308243048403887cd0f8e18c411e858d0ef508f603885490f9a1f1c0908631060a51b42ee88c7119224848a188830c8a0e249d3864d093e08f41c4813f0f220e2c3e683c1047e0a2c42f8b6906b22c6a326cb0f27322bf2322cab50c674e645634631959213365bf815d16490c1609080710f8e1f3443484270b1a15241824427958e0c465bf821b16690c16a3685dd052a2324a3a91430ea62c4c9cc8b34852b2b24120d491166d04860238071050e0d8c1c78241023e3d4414a854f049e4ddc39991b907de1d9c05d8121031e362a14ac5d500e2173c0b982410782047c3e687c7045a50842a487b5060a1d1ca3a887f161e1c9457e424180e2011c3e687c70b9e05cc11685b728420e3c25b828706c6047418881c5052a153c21383af0a92124c2ee93390c5223241d887472286147c3188f151f2209048d484cd09b918c62178776899b3c547c886e904824b8427484c50e2a142c55044278e66059c8dc8644875f01c40b99421050e29441d883af0fbe20921d8cacd0d7e2b6214ac071071e07141438311008e1f343e385cf02e608b42db94210286152400180670bba23248a18295092650ac354911304961134399800e852b0a541d7c4cb00f90a562668ace845b2dfc59280e9155904761c1887081db4ed455b409d8d7e2c6a023c09d008e01c414385d507820ec4769817d045a1ba43d7829505223aec1d7811d01da209a14ac09d00e21f3443e8294845b175404e817d00e20f0402387cd10fa08b49f38427102e0a540e384f6884f01c43e6822d27ce0f0404e887d050e21e40e38f14845b01c41e0804710361754769822d013a05f403883c1008e19341d887cd10fa0a1c062944903420a541d7c12104850a562a4870d28da1774463892110d20a54a3a8e570ea62cb214ac743159108b643e8879013b01c41c785cf0286011c3e6828706c60f040b9941104721ba431887af013a4f9c3198f210e7619cc1a484bd03d603f4215852902da046c93883ae81fb1ebc0a1834903d6173c32f8523075e49c40b6409d80e20a1c02387cd02e6504411c86e90f5e0f0431886dd0dea0e3c2e785490e1a21f41b185d51036109c0d0873301fa0b2c298833d052a08b404e80150cde196c3ca807c813b1a74342857b01391e562e785d50ce650ac32c86570122215a11cc07107820e3c1438edb04711dde3ca805f007208d211ccf150f2a475ca18404780e215243e6870d10fa0a1c023873f0b6e493c2ee887f118e23244909143110e220c3d98777274e222c11c83c12161222e5878b0905f22bf23bbc777158d221e03887cd078205cc4404883a6724e5c1c38ab291031cfc06f80ff249e40a243fd47501462c3a43ec7c700e121e65668ad915c6127c55748758dd62c42425c84b016500de01b805e8c1b4afc3064871870e) (ReplayFast.packedGroup 6 0x5184571460f869e0d3457345a58d1e276227bc04727aa162c37384d18b6e522c2ef43cfa91e019206fc1431ea2047c064c24304b213da032c065084e0f3c0f940658192109c0b98b470b16019421380c902e601b459340c981be011c032858b0f9a0322255c06d1711037e03280de847b2a544858ae681bf011c06f85b50b6e08f206fc58b0bbe232440980df0c1e20a45d9806d1795037e268858b018b01b45744065884e01940b987ff018a01a42138047008a162c2ef88c910aa3d4408f80df102d122e1e3848b08a1037e1b885ad084e05cc03480b50baa424418a80df167e2c5456980e70e4e4e5206fc01d1e021694255404586e23d4405a811f0b9e0e640a185ff0522088c06f81bb085208648c8803d0ede01141674817884e05cc400c04715d51ffe2da85b719f903160b983d280cb17540c287cd084e17540c280691ea2047c0238399028613442c585b70bbe232440980650c1e20a45554065808e2a5440980470b16242c573836105220c2c0328ee723221dcc3fb876704b20bec00a87ab182a00040018671018908f63ff8c9e819308f42a480c88fff2f1c0cf8d268fc316dc1be83ea8fbf0ddc19a4427884e1f5e2ea87c703051a76a348b44884f1a742ea8183084e23248a187cd008e4f723dacbd910ee2f3a213c5d5084e060a3d9c39324b11eae98791fa884f231c89f85b9243a1f3403482851192450c4638047084e1ac43d0c3c1256d1a76a36869c8f2b0ef45ec448b83e20992128c251101d088e3cb814106e20e4c148834903de46442d681c30446011406f81bb0d3e122a32fc3510cbe4fa2118c231017d030e0e180c28d3b162c1d643bf861600420b4c813086501a60b48b0500d205a434e858f27fe2a843e1817316c20efc55e477b82e62fda3b0c5b7276a0b549cc8be917ea1d845f1477786ba16dc2a482d50bba50a45ac88c9228609fc9cc871516321d8607b85308ea71f345af47438e8e1c4e08f806480d715245b08aa10b6e50a407485dd00d62c62385c35d05a91a7603481690d3a1f1c5b0469d82d215241c393390d7e2d5a1dfc49f16ad07e635f82b082d305a403481f9092e1f1c5b541f98e1607dc0b484970d3a2da40fc835d077d1c2e0b486f9892e011c57846f382e64f720b4c69d008e05a45878ae50c1e16d458346e796fe2bec3a6860e8da7178446488130da51b6e57488bf16691b4e41488bf1555109e213938315d11ac65bf938315f505a634e80690d6215240b980470f8e17844649143118e248489f81690e26395c600938317b505a60b48af1117e2da2358c0690f8e152402385e1118e248436985e11192204c35846d39cae1342364c5b50b6e2ffa362c6a31b0d1a0e3418450834f1ce407c81a6879f125c2c58173008e152431d83cf0d632a8c4148af089a32ab457d854909a10226556808915f51a763e680688d071a0c1a445a58b4a4ef2336c34f06a63262330cbbf01622f0215fc36b057d197e2c787fe818b0f0406242c385861c2a318c52d0cc1085e19e821684870e2c121460d808e0022008c2810021176e1a886f8818b0f0c062450f868a1eaa1b7c36f0d4e143a2d7c37906fa0dec5f0451f86f20df4588448f8fd6131a1dec58d0dcd0cc60238aee837315241bd80718b1a01c207ec53f0b12113a038c35305d101a693281b900d201c4023833101fa0ef468b80b11a3103f6198848f196e345c1bc93e101fa3452247c0470b6a4ffc9ea848f07d514361a98351177d123e18b837906ee32f465282d5024232e21decb05077a18ea116c37906fa32fa0dcc22d00e2125c1988047160e2da40dc8af0889f0d34174422d8b1601c424b8331008e2c1c1168af10a920de41a792110b6e1efc31d433183e601c2158c54926710a6e72b8b3c83730de4247407180e249920d7c2cf0d0e319a064c58f0bc2231c46489211026032467b93b519b9032641480c9098e3222064cc7b175901c60dc81af01920a6c0388cbf197a0df4158407186f201c41588d1680e316d403883310bbe163464c83cd1a450cc646388d112421fb472b829d19350a6e06481b9035e0a6c65e86c9196e16d42ef88c911a2450c3f684fb194a04849fe429b819206e40d7807106f20a6c158c35306690a6e1988c98819306e40d78071053603241588c69198a330c2db860e8563162c2da86d311a21fb415883530c1e4bdc63842b1999231bc1be834f066903262c580c90562147c2ef83af8b6e2daa158cd270562327214dc071035e06e41d78b070b1616d436988c711a2225c3f6829b0a1a183c227450d98de32a41a78e86875f01c40d781b9075e143428f85e10a7e03f45b1451f9192450c9c18af08a1b0cc464e43afa7aa0eba247c2730d1e1432227c4fb18c50ebe1bc858b0b6a1e8436943358a924f620dcc1b9035e01c419a8b05075e2d5c1dec3cd15dd0ebe1988c9a866b0cd458381af03720cd4588858b0b6a1b4c46887ed06fa0ebc1a783a4875f01c457243358b1601c40dc81af01920cd42db85df11a21fb414e8af0866b327c198c2730d2103262c585b501921b4c46887ed053a2bea158c34f04e6517a0dcc2b127dd06be03481af19de152467d85e11192450c9c18071190d06be03493db0b6a06e46558cf50bbe231c46489212286395c67b807101fa32140d78cf0837316d403493db06621b4c4638921008e))) (q (ReplayFast.packedGroup 6 0x1efc2c580090b6603ca0f9c29101ee0afc6af417f8222043455b413581aa03d40778135020a0862079c5dd1192450c34e4069805e009403483190346002459387bf168a07cc2c585350b66177446587e723fa231c45781110d9e1d5c22a8def0e2a140c59f80d5010f12b40434069805e1e642ea80f3052201a41df91510fe205040bf406981e600bc2c580250632068c0048b0100d22ae40398b3f060a07cc22a41a386324fba0d0d14310263a0a0c8c79906ce34dc0f583970522050c0f681a3034206440ce8d63088a0b82079c02f0b16009417482c506da03cc270926481e71e640798009014e16cc29a85dd118e232489f914302c205cc3e1864486331f1c01742e9805e009416282e900122c5435683058f7e2d12174c02f0b1605cc01280090a6a16cc2ee88c922861f0c32280690c990b16017858b004a00242d985350bba232440987c7153a242c58a423d86ee1164743423983de1eca043c5a709d500be11e802f004a021c11c42718a6a0ba211cc58b058a002459b85b30a6a177417488c70632216441d4087804a00bc11e80870472162c00485b30a6a177446887ed15f612c457142398b1600242d985350bba231c468913f0fda1b0411c8ac915c60b041498b10847300242c585b30a6a1774463913f0d8223248a1830515922c941a6827116fe1a9c11c427184e21e9a182c0090b1616cc29a85dd11a21fb4592851f29090b161bb8b3685470d9c0f486e10fe10a561cf83d2851f1f742cc42718d0e08e211ec02f0b1608a60128009010b14d43a884a8805f00bc5a380870452009401780091a02162c0a78ab90f2214d42ee88c712421f8c593808500e62cfc96d84af06464a7c2238b3c810b2c542c585350bba231c49088c922861a7446587e723fa224c575875111764b6c191878727ae1c5438c8641101e1a1c34f86ef007e021459e41458472126c351818f03023aaa080c145020108e614181e9072a0db40a088190f5e023423c83488453021c2c58025005e00246808751029e2ae429a85dd058a2324465829322861f9c58a8877168a1e1c38a8678810f4fbc017c02f010e009400485350b66162c2ee88c922861f34358410f8f9a2dfa043c58b004a021c00487cd16fe1ab45928173021d021e2c58025155a002432388c9102620a40438afa821f14d4564829500d20efc5884087955a191c464881312162c944638859050e1f341b18aad16fe45e41828b1106162b8c0878b36805f00bc3e6808683a7162c2ec88c9228622fc43b8ae681f71d7c9b940c58ea22052043c58b0b6e009400485350bba23248a1814f0de6009400485350b16053c004858b0b6e177446389210fc6021c0b98ab6810f162c2db85dd02e623248a188c71242191476383bf156500be3e6802f029214d42db858b0bba23248a1808701f6031454a40fb90260f544148af8810f05242c585b70a6a177446389210fc600bc2c585dd1192204c36d86d3047a2a540438af8805f1f3401781490a6a16dc2c585dd1192125c55183d509b900be3e681490b6e14d42c585d9118e24843f188c9050e0d8c01782390b6e14d42c585d9118e24843f18ec715fd00be1b19217028600940e981e9108e03ec351818f0302070c01740fb877e07a41438363071e050c244875904e208a49898349241a1f5401e928d051e03ec3718f0083a7052414385b70a6a162c2ec88c9118e24848a1836303a60c2c15183051d8e2a5a151cec7161d074e763864c82930094004410f82221d5c30340858f22162c223849708ca1ad49ad88910166021425982a30292043c09a414f871214ea06ec75128e901a61c2853a80970df402283531c7a012c0a78a08808b21ac06e8c96804b01a43df854900d2011431d8025008e13445b081d3069e1b9c63e85870d224ed20e9d2f710d624842638b2a80d30114023863b0cda00949ff83ca804b13dc2e7863b09a2009402280691ea2047c37c81d316c21d4c1a783308ea70df43f092f7066a21ac49094630e8e2d5ca17849903922d2237cc069008e18ec02282d70cda2d849ff87e08dcf0d3c1a68c748d23162464a448f891e3a1a32fc37b1b0518ee0128045167516961ae93991fa233340398cf089ef1754012818287972cac1e58b5689a300949f7442786a2163c2dc837b0cbe0ba21e8c5b507d509761a78351173101b62da8377077901967928b58804b019401287c70c7501963e68065008a0cc49ff825c80d72a844858b18804b00940b980658f9a500c3e3804500d500963e3804516c216dc02287cd00d25254463913f004a16349f5921d07a23392012d217008a16dca4a88c7227e0094036921d165500964649143118e011402387cd00d20a14032802507a30a143d0402597ee00942a49481079f1c543b0425d8eee2d7a035c06b0ea501b60368be880cb23248a188c719322f449cc92b7061631d2022c04500ca125c03487bf0f8e0b5c37c8b69165a16940f941d382ce0dc40a1880b03a6097490d8314818b4e0c5554065808a01a43df82d700ca011c062834f0a920cd41bb8b2d0b6a1b6a062c04727aa1f7c57440658f8e01940fb87bf07a21a72032c7c710010116022863b00ca011437c834f0b161f82022c065008e162c02280c515f62cdc1a787de818b03141a787e0808b0f3c034842700ca13dc023858b008a183c26886910d1f) (q (ReplayFast.packedGroup 6 0x9d457041d3a7aa074c1bc83bb04e6109c57843bb8b1a0e7c2ea83a7077617944398715115a520c004802507d22d8c213c5b50779074e9ea8379073e17545b48af90b6a09cc07d833507d612643868b531be601cc8e68b3503a60022203cb6b0b6a06f21f4c4b71be64c621e7c5b306ee0d4c2c68270840f1dac3b2805908e507f6146835510da07f442a938a83fb1e3c435886d10be450c0fe41fb840e415433592d503f63c521e5c05b1f1506de0db886c86630efc198425584aa3c121dfc3bf0d8e08b21dfc411083a107c7df43319f9e3f1a089c11320710c9629c861e864700647ca431d8a86185a18dc53710b90c6629c8318840f42b41039054807f0dc42d69387007d0c663a88f691d8d0c5e1458dc2860b0e5c8f388030f790b6e25784d685830df41f492da854709d49cf429586be184212ed20d2366459438d4251869e51e2123c291059d08f61398246845b442488f84191f91089622186590875083e082876d077107ce08283b881f701ac3df80fa83a71d5c08885350b6644c40de886b0abe1fba07dc02f16be0094004802f03a603ec595858d290623443f684fb1675074e03587bf045a074c10781f300e6386c0128009290623248a1802f16be0f645ac41f383e60892116c0fb005e2cea114c58d26c501a614b8068844b00bc012800916be1ab458c420f81f649920d9c3970f7a06cc18441f38f7e01aa0d0c1a1174e039c5dd41a181c603946694191852206441b381a083a703ec9f741bd8a92089207dc7c700d5028e29a85b707061d7c07d855f0c5101ae0178b61004a00bc03580a3037a002429a85890baa05cc0e98557287e10041be8927125620b48c588ad0cd60f8488e83df080e124c21c8d0483a701ac0de8173005e009405180090a6a074c0f9857f02222caa0f9c55f0aba03ec66e41d380d606f40178025001201cc0e985d7163106f603581bd0146009401780090a6a08a43e6820f045a07cc7ba857f02222fa2116cf750bae2f8a114cf750ca1083e7ba8bec83af19ac3748250837b009401780a30b1a347c29a8e1b0abe01ac0de8bf703ae083c67a40fb8fc6044407d420f8bae15fc66b811100e633920ebc0a30b1a00bc035855f0ef606f6012802f1a3e14d408683890ea21b62051c02f16c201ac0518229005e00940de81d3805e05cc59d41bd8012053c3e68bec81470a5405141498fda4c02051c02f014633dc691802f029233640358173004a00bc69094831192450c29a85b317f21f9429d829106160c5c16a87a51c0634720a4c025005e1ab469040a380d605240178025001214d4a41814f118e232449091430fc6028c0b98cf519ba16947638c85052632aa051cbed17ee4b6c3a88317079e028a0a4c025005e00240a78149199a05cc5f14149805e0094004814f02921ab40b98cf482931ab45fb40858a920c82035c02f004a01ac042858f05b6500ca0c8bc106fa0524a25825d1ca610020a4c5d7174d0216035802f004a05245de808517810526012802f00d606f43cb8351084e0524a4188c911a2204c41e87ed226a242c74380d5060e2fe466c853d19ce0dac912944b0e6e0a4469b868719360b3c0f08197041e09dc62741bd8cc2143421381490b66520c46488d11026450c3f6944112160c1c6918bf919b24d8c7438ce7052201fc1f583a9045a09bc10282a3193505261838d2080d700bc035858f28061f345da406b805e485c0a4806b03471f3459d406b80d62ceca4188c7124214d40a1838f06c2068c5e08bbf0fc61d4476380a3175e2e7438a872305220c2c2988bbb0592497c07882c3037307bc00741a3a906232c3f391fd1192450c40988c710b2248429a81a31a463c2428580d50e2a14c467381110eae04dc0de878903ae30ba0d1d14310261f8c96d8317029a03545af850b0e2a14c4595406ba9062324409806a829300bc0128d2119e600940178bbd0b6e15249da88070bba338c66a88c905220c2c1b087f70f9a347a0a2c1bb02b5024e141839506da050c0f4814480d3024c0468051833a0862017c02f0f7e01a42c5802500a200242d985350bba232446891430fda4e0c043c3a904ee2b82028c149034601a4017858b004a15240dc80090b66177446388c911a221643f68051010e08f46414087a28616cc2c5878f06a61ab416a871f09f60ef4640871518e631fc19180f7088e021c444405195f2162c2d985dd00a2232c3f385d106a61ab416a82c10d9a02fc3a387890cd6074c0398af283a7162c2d985dd11a21fb41d4826f1192450c9b186870dfa124c0e942c198c201cc63540518b1616cc2ee88c710b20de402883bd07d6116464140518b1616cc2ee837911920ef41f58051193a0c7418d8073088e328444441b98b1606e42d985dd118e232489f91430d821ed43ca8bd917a60c5c191832505aa1c7c2238bd50e2a222407b80868373328c5eb860503710526182858b029214d403485b30bba23443f688c710b2068c1b6802f004a13841608319066208f46544331804a00bc0d1836d09c201a42d9867b07790c66012858b005e01a40d18149060a0b041b684e1161e01a42d981a306a60b5418c807316110c663568afc858314d42d985dd11a21fb41bc82c1077a2b82182c6b900d10ba61b38d36858b0de4a4242bf82221d5c26a40f387820042034c069005e009418c80090a6a) (ReplayFast.packedGroup 6 0x196c03383c309261bf4343842708c6245c15a43c380ce1784464914328420ad4a408a95084e515215ac5f716a50696a1084ab0fee2b8203ec29f013a131c0238173004a15243e68bc90f8e0ad41e1845300fa069421b8499289d1356374847288f342ac0ac8740886f0a7c04e84c7008e00943e681730f8e0ad41e18453086e04ea1d7c33928fa2be20d2c5490f9a2f240d283af0bb910de3e6828506c20f0421b84330dba1ba4337878d08e649149414437a51a206c3d5847327ce1b5c3c64433878210cc78a413b8a922f2409d85b5079e2b6c0418ae0827706943d68c5280fb0a7c04e84c7004a011c15a83c308a605cc2a487cd0f8e1754072807d0ab611e203ec45308f20a1403e86e90cde10dc23992d31b4e1de203ec285078204ec95a843300f9114e3e6836105220c2c389811f01be1dcc3b387070ade160402c804308e90f0e14f809d098e011c0b980250a921f3414287c70baa124c25286f50ab6019c00180df01ca0f0485542b5853e0274263804706c205cc01287cd050a0e647b08f5107823a9c19e80a524e2497c9f392d304ce1b8c36b8472833741c456a407d87820f0c03e411b8a9e47342598452822f12dc1cc8f610236173c0a1854f056a45fc259860123221cc400a819b022d03962f088c910262f24072447987824392229c0f1001d10ce276843c834b232440988c7124216a40d2858908f210cc22940e589561354072883289ab12ac0a6835b180e1bac60b44ab89562e4a268c3132325131e14f809d0baa002401284b1030912ce25b920889630e642ff8e2b0326476c1f8421d843a0b3223ccbb109c64ed21e7caab154a1c2c54a409d813a11e20d2cd25178e10cc64f409d834a02721c2c49916a5069604082b10f8e1f341e7858d0a920e142dc93a70bba12c40d2811c89630e149d380ab29222cb215ad1cd056a45fa23cc09d0562020423c44a9958251b416a44798f9a1f1c563858d0d9215242ee88c712422afc72b8ac8879f2da424f8b7e877b02ac5b442eda9ba3b9a158cafd01020ac404e41a5834a231a158c5d502fa2acc1588655118e44fc176860d0f8e3dd408e816085db0ac432a88c92286231c2dc82ed07160a44185823f0f8e1634638835d29020b5438a8dff198d0bb615885490b1a524457f42b18f9a2c3a0c8c5490b1a0bb431c409da4ca020604087c701390206040809d15fa01ac3e68b0f032200240b9858d290623248a18813152e3c2428580d50e2a14c41de41918f9a0e3c0a185cf02e62c3c2c6804706c20ac40c882e70006444c6de8243077b21d457f42b18b1a0f3c5ca8ba306ba152437582d500922e6c5d086870522168c25b84590b0a00ec001419196120ef4588409d810206445804081813a02040c887c7162902760408479164a50841c3809d0561125ea40850b172d11e6040819108cb05cc58a427f8af64c620e2c1110eae140a040c0810f8e07120fcc739224a026a0e2c081032207e40e285350b6617540c287bf168a03ec2c68dcb199e177406a8479167d07e60e285350b6617540c287bf03f201cca1185dd1192450c5a28aeb20062cfa0fccc090512234c0fc41c58012183424e81c5051230240fcc313164e37ac56940dd8eae2cda040c081032203743e68b4701ba03ec1b58b3f0b120e1c0fc8b3c81bb09fc2328a9d01ba011c5a285490b1a0e1c99c86bf0b1a16dc2ee88c71242321c349835d00e60b5467c40dd8012152405180dd0b1a1624670807319fd11965a3827f88ca05cc07d8497008e09fa24bc497001109fe2548e57124a24ac8a188ad292a2aac54a846306ba09fc7e8871522fe2a92254c549178a163437594750e862ec224bc387092e1afca1082b0892f0e1c24b94830b1a2f1224bd2f3118d11e68ef82da88cb05cc55644598b023f6a229c6eb18fd02060c8808108a6163c22c838703f111663e68b4688a701ac2298b7f0b6a020c5b9835f0b1e15242ee88c91026450c19c8f090f4e1e9403f80d50d0e115638a920288a70e1c35f858f05610206035819101021f3459e408196d6114c040853500122da429f854716c611261738b4a81030e1c2db87910b1e04f499c94750bba1adc35e88c91026450c22a860d12d62da4578835f0092020c19c8f090f4a1a3404080d70e0216642fe886308924a7a22ac58f01b905a60048d2b0f2623240b48b70805f00bc66b43e98a8e17721dec5b701050dae1b583bc85db23240de881322860bb21e8c58907d50f3e2db85b5178d0c1e08c91b483a70d3c1398f648323074c57e81d303221efc58883cf01f60c1c1a78a9707d22b921e7cb110b6e147c1b580fb07d6162458483bd8e6e3e520c8c1d3161e0ef402380090b6602c458883530b1a0f3ca4182d515fe2324584807303222a5a1dec1d3161e2b941a9858d0a922c1c2da82d5037a0ef431c8b090cf62324039881322862a5c176c7850451074e1e881d316360bb43df8b2485db03ec1e68ae70c1a0bb418cc71506310f460e98b2306a616341bc83d11635101e2c6858f1751074e20381d2884f16dc3a64407884e1efc1b584070b12111439b8f9501f5101e1bc839f080e09cca0d81f915e111165b18af3079a2dca203c1bd0b6e101a213d48f01f60fa635380991b96480435743bb806a4a0a0e9d48f03a6011c00485b306f20ef402380090b6603ec667870d037a))))) (q (q (q (ReplayFast.packedGroup 6 0x2260448b60834b15842b193548317111459f416b85362c020b4c2f30d090536917948082770a7441581d2824b160c22c411787ca056a03ec5cd017e1b3437e867100f9041e27692d30cb61102079c147047103262e880be804b00942ea818301920a7c079809c81db17541a340e58b6a039416b8bea8193045c2a480c9024a0a7c04e80ed020e0a4418591b7050a0c2c2c685b90bba231c95b87c71192450c57d87c706ba3f445b94107824a1634076829f013a041c3e38240820f1634a488285071a2ba42c685b90bba231c49087f90e9223248a194910f1e0d74a4080490e421a2c08340ed819203b4148830b236e04ec0128ab082771f1c092802506ba12a2076c7c701da009456440ed824a163401280ec820f248489f813f0712208491a93970ff20784083864903160a3c42f4125824a032409d830b052246dc092813b0b721f3414f809d029a137c5b8414d86160a143e387cd118e4adc5bf413b8f8e1f3418841258f9a009456341178baa00940c140e58b66181206fc4ed25a6199429240d1887a1444221407d87361eec3b1807c819f1d4461940c9804a485a052d28d08e501f61798dbe808300e46fd4025804a03ea018c1f104d1009614f809d0baa01f40208285004a01cc0c240258baa01f414f809d00820a1408b85d1006200942778313030a0da471591b728a2033c10c404180fa029403985d5030a01f4052830700e60a4414f809d006200942778399028617541b083c123221eac06f80d102ce064c06480f924e2000402040df8f9a0d84148829f013a037c001824303de003c07c80e524e241f2068c559094a0344007844d27761b5c70540d18522069c92f8731002a070c068411786d61f4a06fc4a527624a3443d907c814b01f414f809d0732175405281731abe49cc189808f042e0532052c5d5030a01f42d1829f013a00c401284ef07320d843e387cd07821dd4a2887d9014a064c07c81a701ca037c83e91a9006a15ec9d8846f0a921ba409240df89de17542ac80df0dd2045a06fc4ef0baa1564295829f013a06041e087cd0b661bf4343805901be468c21e881b0e2a04eca1085dc8277232446591430fce48ac3408b7e81bf14ac27787750b6619a42168433076e1774463892101bd03962ea8493094a1bd42a4855907e6019c85585e11172510c464871518863b7c5c540a58eea1f641e0829f013a175405280e50ab2019c09d8549024904ee1b086dd111e099c19e81f10cb6509c00a4125a15606348f140e58b4603448d180e5087a1ba433881178cde1362072d2b51d4e4c3c0e540d184ce098c36b818103de07e495140a58f9a0d8414f809d0baa124c25286f50dc615242ac8067111e1784855833d034a232203ec29f013a0e642ea807d016a0294142824d24e605340c240a5853e027403e80b5004a13bc2a485d50aae0e640a18167014a0da42d58e2b037605cc0c9848d01a649cc8c8857b0906045c12c80d10852424407281250fa60abc350940c824b1efc3528f95225e1bf2072c493094a1bd42f083f32886232446591430fce03947ce8c3518860f6461e40e586d208347ca40d1853e027403e80b5014a38ac0b98369091a06ec01884d0814b01f40b3829f013a009427781430baa06141e080a50522032493f94e11771029614f809d00fa17540c283c10f9a1f1c1b08167004a00c41cc85b309de15245e485dd1192450c2ea8557053e027406880a5079e05a450487f70d0e0cf43c68eb30df9029624984a50dea0292068c4ef0eea15242ea85570dc61b749569215043e04ec0ea8da708f101f603e8025053e02742ea80d10de21bec8ed8e2b06d213bc1cc80e5106205c2072c6e5050a00c41cc816b033a0c4c07287bf017e09546c9826d23320cf46ed40e586261f4c7ca8735035a39dc09240d1853e027401284ef0baa476c715836900620e640b980d105c21f4c7ca87350e5e06041348267067a088c18981bb232503460b9927323b638ac2d583690732050c0b5819d019e4644072811704ce06ec007815b01a2161429386fd0d764b6416341178d9a1b2c36b85150fa503968ed8e2b0b560da40dd8117001d01f62ea829f013a01f4142818480fb0a7c04e8031004a0e6403e81710ad215d407284ef0b6617540c287cd0a922f242ee88c92286204c1e783af00fe11d43438a0902d1039614f809d00fa17540c283c10f9a1f1c1b0802509de15242ab80310926129437a86e3111e099c19e80a51772070c3b893170c06376a052c0e500ce42aa03ec5d5030a1f341e0829f013a00c401285b309de15245e485dd1192450c2ea818506c201f414880a524be1c541e7850b02d305a457c414d9c56120a08dc35b0b1e053208bc15b01a2455206fcad10fc62b8a03ec805019e0292012c009004a01f414f809d022e02d408d84c70b461f340b987c700ce037c0b391b50782064c07c84b3233a14ac38a8f01084e508423185dd1192450c285819b870a2da20c6c5d50335037e012829f013a045c05a807d0236131c03381430b9e000c88980df0b461f341b081730f8e0e64249846702ce46d41e0819301f212cc8ce804105660d2412c84cb034a063208bc02500fa168c26387cd053e0274023836102e6173c14287c70732050c7b083c1022e000c889844d08960fc407c84b3233a14ac28987150e721cc40c0801504ce) (q (ReplayFast.packedGroup 6 0x42c40e881f1c9e213c42d86b303c211ec16c409d810a00641b287cd00da011c035839115f203f47ba800901ca2b8442988c70a9217840cd91cd013a45fa07ec7cd0b6e00945b880e709be232442a8ae1249e4e5207dc1a50109039689f85ab1af6029c8ed801d01a71c1408b4019808e00641e9405185ca01440ce80d3043100660728371008e01ac7ca806d0d561cb40c0869500321c5431180850a92192c59383930386499459e80ed00121dbc7a8811f0b9e02d4028830881db15243a88787120a243449088af115a22eca4185e108fa0f82072c0470baa1f4c023806b06e23e5438a806d072202142db8aeb167e039c26f88c910aa4e5456940c5804a011c0928134810b03140728173008e1634a36808481cb011c5a340c5808e043c5a3409d8e2a0cda040c6a706de07a4141929080db03142db808100da0642040c09d02e60314072809d010201b40d28b0e81cb03142db80ed00da0274040800901ca0d341be930110e622b426f804700d62c1c58483350182126458140ed818a027404085d701cb01b458040c5808e2c44036c0ed013a020403687cd018a011c03585b72842039407e94830bba177c004852b0a8e124c0a48e57124a204c8a193c701f62aaa0a4caa308922da207ec8c7119224844098e57278e2a8a072c5b703664f1c40888131242232472b84df16c5031607e806d80da03b404e808128420314492892d10261fb49e39301153903161c38e5702d60af4551406d81da16dc04e8081037a031430680e5075a16340368b45079a2be2072c09d010203b40c580c50012173c30681bd008e01ac0a1879706e23e5406091130e2a15242f080e51cae126449681491671039604e808101da06f42db85490bba158c2f0804700d62cf4578864b030e03940d340c5837a011c0358535290617842c68207168a066c5b484f5079a0312103c04700d60dc418c8f94831703b404e80810b6e011c0ae860d037a137c0c541bd918e234449087ed1cae4c0459e41b395560be4552411982321c34227415d853e011c147813481db027404080ed036605742c6804700d6109c5568213278e002440982e711920fa45aa415d813a057404041b3813a05cc076809d0102011c5a3837904d5057617c804716e50496073812481db03b4023810e81fb05cc04e40ed813a0204076942101f903b6076804700d602740408b7f168e0b1443988ad02ba002406081f082bb027404082c510e622b4435885910da0de41b8804700d6520c88e85610ac62dac24c86a516aa13d401d82bf15f62cdc9aa80e5872a039207ec047155a0d5c5a340ed808e02740408427008e2d1c5b9837901f9027604e815d008e2f840768bdf056206962c685b7010902760ae80471592027455a81a50c1a2ac455f8e57079a249455c91430f9a18ca0d2c15d008e2b241c3853501da2b1c2c682db2671057607681a50562057458741a581da02740d2849f16d2057458d41a5808e13320c8c2b1100e2a5a09acb1d16e6175c59f40fb86b20a92043c047178d01b62c68b68808f009402387d70102021c00482d7026a06cc58d806d1625021e0d981350b1a520c46491430e3e1c541148687119647f446388af0b660d4c16a8533034a03ec02387d70102174405f87470f322c74573808703222a620d2c0fb008e1f5c04087c7034906ce02387bf164506962ea8391030904ee15c8b22826b1f1c0238b14824b162431884af0a5a188208ccb4505f22cfa023c7bf008d0396145812481b31d1c0d940878b56050409a827f0b0a12b425d8503020a086404a8476808f011c17c858d0a921ab417f93990e8e247445685dd0b6a021c064800901b209ac1bc856d0242330206cc7c71679021e023858d0a924e6448e88ad0bba16d4392815d0f8e2fbc135875506f203945ee4047853e0cb42a480870fae0d1c02380c905ae1d1c59a828d06ee1d14435886f10b21f9c16e8787020a1c5417080b5249e12dc2354047808e03645b485b515f22c3c3868273037903660238121166a0a341bb874510da2da41a685b507d62be40d28b0e810f00241478b710fae03ec19680d9068e0e4457c80870a9203ec00485b30f3217440648747023217742af831b10d621bc45791fd0fce071409a8787166a1c543b2876b04fe016470541198b66152407d85ab0282175446388cb115e47f43f381350f0e1c5413f8585095a12ec281810509d208642ac84a50ba503663eb8347065a002458785d1069a152407d8379041a521419a85610ac621ac4368493108221640cd82bf09ea2cd457c827303c64d54145813b0366036408c83e5254504ee1398747040e118403f82a102750d1e3e38b44865b1f1c9f74051852e014212ec1e90502097218dc49329290c469ab880884c34a2c130815a85b71afc55f42b5877a2c3a159c28322f90abe1e3858485370cb4a3d428f8b66137c2c4872723be14ba106c379041909c63dd852284d752148a59398838b14e40e242598b760c6a06dc39301b509562c982da849b170c3044241869a4e2a11cc52b077d027614f809c83130dfc0c441f583ea03fa0c3c273030d088e13580b2843f087c7f382051091087e84283ab2189077620d81dd25e108362d9827083f319dc361886111f507c65b58545078a2d520ead13f124213220e9c9150d6645d2062c0c515f1069e59684991651) (ReplayFast.packedGroup 6 0x43c10987150f7e04641bb80190f7e028c1049379108a24b429c85430fda00240768587290a0372109c7bf014616b4087836f0032034c1a7820da6c208262e080b080f701ec1a442078f9a00fa0fec33d231107e614191aa83e702147f040fb88ba23fc83980fa83e33fbc7e9812f1ef50786187888083bb2a7c5a685f51671075e54e8b3f1eaa2d120e8d069206204bc7c541bda1a2436c2018fb0836f0db49a74129869e04a41d241b3821e045c13a80c0835f06bc86890d3083a43520d7c1af21ca104c87741af882e104487341a786f2078c0db829c834b0d9c8ae86270e2a06ba0cfd03d1f6204bc872419da1ee074484d419b8852130a0c8c367048d06361678291062505b616f90e2811705b4207808b1019062e61b8b8d0c3a3122067c757019d061e86b90e908ba3fc20b6c40f02da10541fe8fc482db3efc204910482d716fc32f41638ea24d82084c7250269009e2a180e70e4e0dec1a685c52602491c309886d10de082409c874f021221543f3802705520c7431781dc826b0d4c26d84f1026a21b20aec4571111053e7ba8008829b1c8c2c984d282933e1481f8131202d04ee1a08001058d014e3e3817301ca046406e80a30b8a006402941358aba4ba2092c03f01da3b2c063404f882a049200cc019009d049600c8c92823700644c0411980322cca08bc0191619043e00c8b4281fb00645ae40fb80321282076c01916dd039600c8ac481bb006459040d380322bda063c0191551030600c8ade816300645b340a380322df204ec01916a1025e1c485c5086a249440e87f902c61d1c0f9405d86fa0172048c18105e609a2043c79b0f3a0052042c26f0c5a080c1028fd680df16f41be8791027a166c022819f227e248491a8d7b0ff24e5c3ae84f9112201bc24381f88107164c0a64071866208e4038822d082a443a038c421289901b600c8b4315ee09cc586406b8b9a09c2030c06118aa1c9461440618e461c9c61540518dd21ca2023c019008e2dea017c019164200bc5bd404986b20e8c8ae856303f9011e3aa8b32807f00645bd402f91862dba012c75101b900660128018803b21b4248401980c200fc1af879f0b1e00742db802f00a200640238ae700d6020c58e806d00120b9c58b854700921772036c05100c200742db803f01062c74023806b005e2b9c1af879f0b1e006429a86470093012446486871026450c1d7811b092e01fc06a8454807f00fc02887cd164500be01f8087010a024400c8051007e01b43e684070c1a00bc0a780a30d522f9c0388cca8123021c01f87cd00a2011c0428cda810f0064028803f00da1f34203860d008e2eac035814f01461aa45c08ba500e31d6403840858c1a14d4043406180a2006454c401d803a01462a4805100c20212043c06d0c1a0a041b1822f0f250186074858f010e16dc0304087808e2dfa042c0850b1a014404385b7064102160288084810f00640238bcb0032031c2da8086810b0064555407182860e4c0f4836309120d2404b8091052e003a030c6890bb901463e6803fa7de0066030803f00a2006401280b116450186023806b00e200fc028837d00da0e4400c80250c1e01840048335018210fa038c03f00a20df42db806d008e01ac1c88019004a183c1e88b1c80c30dc4023806b1f2a1c5401f8019004a03b458d405180a20064012846480a3011c00c80250baa51b455a8183004a011c00c8b25071201b4035839115ce0e341b287cd050a2c8c09d858d06ba00240288b1d00c2231c48a85df0bba124c29582a480c303947888b1280a30064012806d008e01ac1c88ae70f9a1c2c591403f8032009400ec04716490066023806b00da00640288117023201842db837d260221b44399143115a00fc2c680711ce6520c2958715001212dc00e83f4807f0064030930110d62484036804700d6045c08c8051007e0d341be8401066a00241e4819a80c3011c0308427018d0186023803f16fd014600c803f00a216dc1be839f021d014602380fc807f01b4023806b072200641a6839f004a175401f80510b6e4c048e3886b10e61acc49088ad0d2a4de43a380850c46027406980090182045c08c85cf02da03149bb93bf061e018429591af239e4fd40c685e081a700642eb8050818b0e640ce81c32066139c18440858a920064028930110e622b42f08493018a011c035806d010a16dc435892126f21d1c26f886f0fce0d348e386b30d4a0e7c012848f03ae2cbc37e8f51023e094c26140c580320e7c0ae8008810b01442db8019260221cc45684df010a2b02028c04700d6014406980c1018a07c2069c0c5008e2dcc21384de818b011c035805106e23e5438a8019069a16ac46488d110aa1fb41d280fb063e4dd406a80d280a30dc4023806b1f2a1c5403683910d4a00641cf85d50012031431186ab0e5a060434a809d03060464092831b026a0ea443787e7008e01ac0368535004a07c43c3803b25460374418857b00a104d6023868e824b01b41cc834d1192234442a87ed074a0ea407d831f04de06740e1937504ce099406a8193067a4cd2062c39f0189046605a91da822f1ae400c410f8a92046207ecb7305f22dfa07dce87008e2cda04ec371064502163fa801981f600643e6808502e62b1a042c0190f9a01b4023806b07222be41aa8285071a02143c8813f0712027459a828d0e56))) (q (ReplayFast.packedGroup 6 0x1a60178049007e014c02685d1073a1e6400880470b2e03f46e580d50096043c04c80dd0e4a1fec2d3836d069a05041bc82c510d621b442088552286197415382a9245a0464193828b032e1a1c090834904560024287826f0a720364230404d802200bc024803f008e165c07e8dcb01de012c087855d00a61fec06e834d0146083409291c7001202c42e7811f0d7e086408b40478092014c00885a7007e0374392804b021e39cc48f87ed002200bc1b681412602189402382c50146035408b85d102b601a40ab40498f2e1e7c00885a7005e012c08787bf06de084c051871506fa00cc00480b1009a0044017836d0092020408b404d896e1fec2d381410b9e024c1ca8f510b0a1ccc007c079001d00ce2de87510a722112017c04b021e03741a6802f0012013409280a2805f012c087804d014600bc06e8011069a0504037879f0f2e16b404e84b700a608242e791c726c2161435987470426047c7a88529039202d48e180330c46031204ec0ed01ba012c08780e7069a0134051837d074a21b442a80d30e4e4e54060406f809601343e940538096060a026c04b0306034c025810f009a09dc060404d8182174401780d301ba06643df80bf007e1d1c392804b021e037423082290a72046416b8008805f034c02580dd022e01b4058802f03320a2418a81fa805f0124025810f053a21ac4908e57005e028a024c04b021e0de406e834d14060392017c04b021e037414e886d22860de43df803f005e0134004812102321c94024404d8f7e00fc06e804b021e069c345868d053a21bc3f3886b10b221041bc811b03c61c9429c82bf0f161e1c32187470e9617ac6b192cf0d660914942804d037d012e3e380a30096045c0088173018e0392025c053071600440b980e501ba1f1c3e680a3007e0d64392804b01a60e4407e859704ba074c3d2404b83ee03743e6803f0e4a1f1c051805300220a140b980e506ca3dd400480c103320f0495b8853122a4e54017888d01aa169c07e91cd04c2012a02ec7c3007d012e0018067079501161b481448007000c59c87d10139000e00187c50139000e5aa800315da0df40228b4b0b821edc49687ed192e09dc56a404580ba1d1c0da800306fa1e4404e8aed16962aec2e0823d027e2c0c06b8a9f0b360114037804b227e24840048b291af648d43dc85c7014e121c08286b3206622448d7931481af06d455d87b101ae2c5c0c2814e81af000c0da81e51922027419f81631699017604e8b4b02ea000c57681b5079a2c0c2e0895d03ca32441be8791153e04f42cd804512421ee413d86190c921ad458b8ad504ee05f4313941f10da01742aa868d0e0207fc06b85990fba213a0dac1e516a5061627781b48007079404e8b5306a6000c30c8279153e2d340dc816386fa521443589210b8a1fcc3fc818509e1000e0f28b5306a607dc1cf816303862aec2e2865f1652000c581849f1695070e0f28b5306fa02741cf81c3153e15dc0ee416383ca058a0f3c125001107963e5809c838705d404e41b982ea2aea0dac09d06fa0d4c1d2886b27c2168400481b517e203dc2a68702836b06245a6400385a62bb458b8003167106262e28389227e248491a87b7290e06160828747077200220bec003074e09dc57640039652000c8a88141153e07a41749324829f053c5aa416380121d442de936106a62d4a092c5bd02c5040e223824c81f3150c59f40f1955a2a545558251153900c6228867f0061014e029801081c3173c2a781c922fe139412740c7893e02c2008c01102f9006610880a2802306140638011040e03a406e40118f8e03c41b0838f0286031c00c828500220a441858531252e408c8c8813b0f9a03cc01f8f5501da0c1c398800f002a00e40e180c11e2a195c8f340118032028c104879101e20d84063813d0232084c1c185090f3e166c1af8925125a204c8a187a514121c5407080110596034c14583af03fe219a070c0c70426028c10481190a1224948a18a090d0e0d7c2cd87a50e2a3db407689270fce216c1c18019050a03c41b080e1043a40b400480d3096e4e0c98c80fc81c3031c504868706be166c3d287151eda03b4078838f0286000415b822f03de034c9c180fd0206480a00cc0a3071e045c1c38211124e24a442d884301c20c2c08c8019018206d4303912d1cf6041419380091ec2029c05886bf0491038608b80a30422249c42d89252286204c49683870f220d84063813d040e166c1af8f090fee1e9407080d705160a44390871710ce046400c81e503ce0622078c2390f8e028c10480d506c20e3c0a180c70f9a00fc0928f091c5203e407888110e2a2484284811905220b2416182110372045a11cc7c70146082406a80c70616046400c821307065272117c7f10556004210ec6cf062e20ea108ce570161023e2e284f08077043c1a9811906ee0e8443787e710da450c41e886b115e21640c18ed3030a083430d80ed0b4e357c6f9807f043a034c9c180fd1c56023c11684b700760024343883b064e0842116c5d10f324c642c287150e721cc422586cf002a00243b487da807715ec25b803b00120274088875704b202c210ec10f02320ddc30d80ed1be606146af83530306083404c829301fa045c469859722ba1c540608313043a37aa114c24122b21d12109c207007e084c0c2420d821e028c00c820c8427) (q (ReplayFast.packedGroup 6 0x394073847f08fa015480290612096097c8eb40e18be2008a064c12920ba038482c80c920be030c37a80b281c3470c094905d0cb2417c0709056825704a429c905c825317bc011411b82ea10d454a4119831221aa08bc237022e437427e90f4822f13cc0b64115855a3a9a087c179004504363e88022820f017c00f40fd9eaa2a5207dd0cb04163fa207bca9304ea2a5a076c3fb07ad039e1fd83ec81cb0fec1f340038832000a070c4170005037624a800281b3152c00140d7882a000a069c41f0005034620680028193102c00140c78812000a061c405000503062018002817f0ffc00140bb87fa000a058c4230005028e2108002813b107400140518dee014204dd1c12349026620980fa81271f2c011408b8f82008a040c59b052901e603c848a80fb021c0e74077856a2b1a03ac411000501ce3688d7a80e31a0c2c2406f85321d9c38493a9089a12d2034c59f004501862ce8022809f199c1da404b833a41ba024c1490ffa04b40978f80806b04ac01a812d02623e1a021c6670cb600ba01ad02b203204bc7c1401f80e2110c001401b88be38e200cc73f038201848144011807600442e585d10031004600f80110d52012c00184a50732006c01a817500d24ec41dd8170806b012c00184a50022007c00d8049017e1ba42b8401b803e00ec008846908da1aa435086a50096000c25281430036016404385850972155c1cc817500d246940b880430776369c01786ed0daa0c4c6df81cb1101006e2f7866f0d96050c37887d324e602fc00d85850cca00bc1338035032612ec2ab401f80760044234846d0d421a9434b804b000612940a185cf0462007c9d685510fa5007e350806f00b100460258003094a00440278073050a007a039c011009e468c0258003094a0e6403985cb00ea01dc0b89215056617bc1dd93b080ef0e6403491bf242a07e203ac17500e70044027801b0031013e02580030022013c252928d00e601d4024c049003101d62a8844280e701cc0258003002213b42e784a5085615ac29186f7237e0132039c04b0006004494684ed009e0fbc2528399016e14749508f6101c2110c37b802302ee05d43e586dd22fa09940218da727e20782027c3ef0b9e129405f807d251a1bdc068401fa42a3cc48d2401b8ba2469c05f401180e600440258003094a0e6401187c50b9605dc0ba877500120c4c946806902e24a0c00f8025003643b47db804f21b100461c880110096000c2528399251a0a0c2f7803f020e1b748be40738096000c94684a500da10ea037c08726b901b62a8802280d335cc402809a80b70f7402d8fd904063fda02dc201040a41d2025c023009605dc189404b8046012c02d83fb260e11cc374806880b7012c01183fb00b6473c034c5ef035d01760ba802280b706f49d28fad0812433a029c6d704d1013636e8266807705dc01d404b894e008a024c1730021011e02d8002807f110408a80028067061c7f5845b1fd900be21e808b0005008e01d810f004600bc008804901460df4023807301da00cc9f0803e80670044011802f008e01cc0768543072a00ec087804901460df4104829106d205043cb8d3700961c54019884500121d1c7a8811f00ee4d7c18482150175012e0238023002200bc1b487971a6e16b41ca80490146082401d810f052219e4a3280d30cfa0d3c9b081250e8e00247a8811f053235ac06183088093008c0178011008e01cc24e83250f7e0044011802f00e603b401d810f007e0d4c1ec814d123e1d1c3f680c9022e06cc9184047830600ee10380110076002402380a302e60394017802306160e2c148823f122a0124025821701d9012e00880490f3e00bc011830b07160a441b481410982400c069828703da3aec0f584b526be1dbc3b38707002a054436240498f3e00bc011830b052200441b481410486211c000813b0592054407b873b0bf6012c0764047802200bc011830b06d2050490d876d1016173412d8304807700440b980e51eea028c02e801102e603947ba80a3007603b43cc8539005e008c185838b05220da40a0879f008e229c48a825501aa4dc438393e723ce0124025d00301a501268a881c6808f164c3c784af021a16fc09f913f115e22440b08501090a02c201dc02f004600440a0836924360c2c10b4023808e00fc08c802f009a043c1bb8353074a21ac43788af23fa1f9c024803b009600243ab81110a7237bc09b87890046502c28385650a09012e0268047007e00bc02980ed007600440c1810f02320ddc1a983a510de1f9c4369143009601a407e938301a60a4c0d940699abe169c0a084b705fa01d407b8e2b04590126026810f02320ddc023803f06a60044017805301da0e94436914310d622bc6af807f26c615742af859701fa333c06987a9022e00bc00881c50092060a029c047007e01340878579023101363e3804b81460064008817301ca086c08c40198032034c0518047007e043c1a9820902320e0c01780110076060c036936102521d7c07e80498962002200cc0a3008e00fc08783530412046432f80e509f600bc0088293022e21ac4908018808f1e7c109402f8096004408780dd005e011c076805304f200fc10987bf0126028c08b93010fd60842023c011005e1fec1b68049007e014c023859701fa372c077804d0f320e742e88069022e07a40c990210191) (ReplayFast.packedGroup 6 0x3a60498b6900d62dac1a9837d074a21b4074805d02320394551411986fa4f845b140e98126043408c837d27c204cc0828353074a21b48a1886b124201440948093021a038456080e525562e0c3a393790aba0a94074413386a60df41d2886f23fa21b40948093021a03840478ac1096e03945c180e9235203540a881330291052e22e9038828f12f40324135818e03d41d24131845607cc0844121a1de04b4820411b8456087c00e40c181822aba07fcac1158e03fc55c411987122cf45b4835327c24fa45b180f581ea21aa074cbef17e62ff41be83530b2e4f841d28ac110da450c43b8e7317ca1c54074410f818605c2084c01b15dd016e115805b00390376100801c81af0c542148312818f2acc5808b0f084a2c2205dc0dd002d00be0338003800600bc00180c71f7a02ec7e140c78006031c06b910280cb00540c0816880ab01543bc80651f21040e034814722d103fe2bc8ab6809f18dc8cc4023809e008a07ac189004503be8cb802281d3150401140e5886a008a066d19f0045032e2e380228187172c01140a98946008a03dc5e9004501462f3802280871684011402787ee008a006c0230b8e4a1c8d787108003008c2d0814102ea07a41b6810f00a200348488001291206540138393052e0d242be82e3004638046aa81310bde3b72013c02325a60c3409380e50bda010a000c023001a0144087836d02ea050493e83150252000427680268003008c1b681e90002050402882fb0252043c18a8175001a49f400491a3022d0006011810f02ea0db40a0834106764be400040278012034c0548116801b008c028836d0b420034a4481b700be008c06181950eb612fc969807b0cb6009a061c75b09d90036006819505060db40f480c301ea07d2000c1e90692000433a400d80a20db40a0800d097e033407780cb01d24b4c07f800110ca19d2074c0230b8e19943338528811b4be40244025804a0022028c023011a043c18780e906da07a40ba87c50506014407ecf15155e2b8c10d8ad081d7008c2e385a1028247142c240a98152055a074c02306da168484840e7a38a099a069c009024e1dd408b409d824e1dd4012c02502fe4112046c02307260db40f48175013a522404682830172098a068c0e70045030e0f492d722d502c62a98022801f008c2e3800e813b008c087814103d20e4c1b6849b02ea4be415981810d462062047c353011d025e13a813a80fb19c437486dd036201f2045c0b1013a3e9203acfa9217e034c861406581a601d47c681cd1f3100be06980c300ea3ee2013c5ed005d005e01180651676005c3e48b60802f03f455e808b16be005c10d8b2a802f009c58c80651676043c55080fd002e2af2045c1a300cb040c0458aa101fa2af41a8802327d221ac436818910260192045c02301162d8404b87cb16bd025e07e8abd06f6008c9f084db02322d62045c0271632008c1b485a1028203f455e837b0f32172404b8b2b05220e5c3e08b5f0bf24f840048b59096e00ca013c0e9167603f455e802301d62a840138b5901a22d8404b8b2b0f822d7c2fc8109041e0022013c0e9167603f455e837b27c22d7c045802716c103ae07e8abd01d22cec1bd80230c2a2d7c08d8b5901d61f045b0411b804603f455e80e916760dec30a8b5f029621ac0c4808b16c103a60118179154203a43e78b5e81fb03f4081c06b16c103f6049802302ee2cec0ba8aa116be166c1be8351004615542fa85db01aa2d6438a914503cd025e0458b5f06a6025c0b58008812f022c5af837700464f845ac810b026a042438a8541163101ae3e28022803b025c575814f0012008c07e8afb0f82040c25b80230a9a1f049ea8af9003a2ac426d886b227e2bc470785c315d213c4405810500d5007601181750242046c54a801d15d1040e9ea8af915e63f4448f87ed0af209e49f48ae915ce127455840fd812e2bac1be802301fa2ac40498af927c2136c08c8af281fb008c07e87cb15f103f604b8aeb06fa008c0a7800906a64f841d28af3023621b2068c1192601025e0118103012e2bcc011817901f9025e011814f00120344011814d004605e404b8a94829f053c57580230f922bec0b08f75156105860a7803b15d5053e01187c515f64dec4958823029e1b04558414f804605d43158a94829b1f2457d41038f9e2be2068c1771561030656b8ad915c62b341d88102816b02d46dd4071895a13fa019c03300e102fe34c8b468007000c8838fbb01a24402001c0bf0006030488a40bf9f8202fc7e3414989aa007a0a2c18d062904ee1a98380825739ac360410187f2468c180407b8b8e13b441783e2806701ec2c2401b830e006c019405580aa42d485e80d71f4d03fe0f4839322a20402076c32b2611039e2f8801e803303fc00c40e582a20122064d1bf009102ce3878770801f167425b800f0b09015602a80d300ea3e8a02acfa5000642ca016c02d1f1204a482e813120364154059805520c902ce094905d005a3e24097902f265e415202ac77f267e418a016c12920ba0324016842f20be1e0c831878120ca41541ed902f025a4cfc80d402da0b200b4327865320ca412c96f9054805b04a406480e120b2415c059905d251a3f54016845d00aa40bc07288f880ab415c07080b31faa117401680c90252417402a80e5910a46542a180ec80ab04ac07080b30192)))) (q (q (ReplayFast.packedGroup 6 0x27a02ad27d0f45011e004805d00d60272013c0e1004e04a40014027825201741568027008600a4023839300a61bdc36e8269065e4242029c0e10871011e0358068804f0384036843900da032c02e8043028200a437b866f0ce21ba436e8087007e161429080270766039a01dc01d023603e41a780ad0a862dca006c0530019008603383ef251a0164951400d808e0384010806d003e011c070805d004201b406580290076010c0a0866f0ce21ba436e8087007e16140068002807f15ec0a34021825200a41c8803b00aa017401091cf01310086014806b01c201d401f9401235e0074569802115c5015602380cb00520e4401d805d0086050407080070c06182c3cd84bd00c2161402980550ce6049418983151c5604a40374055800e1e6c06584bd0206180c01480e100da049c36e800d0a42009c05c9408801b01b40658029238a099c27684310019014e01d805d008600a403384cf055a0f9484892a306560cbc029404780520e44049805d01c2002402a80070c16011c06991a500c6133c1f284d480c70154058806300d6053c00e85390256020a031c06b003a14e40a6404781c2011c0934061a71e38ac0d64047801200a41c8809300ba011c02ac055155e04ac5694055a8022b4c2fc8ae0808f001c305806701c204a46b7403b82520384378847301c21bdc04a8106806b41a47f7806321e100a6014803b025200d4014806b00ba024c0238a9d168e2c045a2838703ae166c3c8813d01c2018401b800904fa14e42de92db002e4a3449283d51ff2450c0408a09095a0572023c02900ba01ac04980350a3e011c5568a97152603dc555861b06a62a9415180370011011e014806b0a3e038402e8093006a015c0a18351074a21b4437881323fa011c0308037001214e43158d5302722b8c05f8b7f020a044406a80e30bb60ce413e8081166e2c9438a8089002e12e41ca819107aa02a43be8118806f018425b8036808f0d44035851f074a21ac49085f500a900d6014806b00ba04a404980710a3e00d45498ae3159a2b842fa804715b501c60498a9d168e2c045a281d7008f0e1c0708061008e002429c85bd105a4b6c3a8866b124a249c01f808123160f7c038404781ca24940234035805201740358093006a2ab454b80f7155604ec074403580d6147c2fa8351074a21ac490803500ab2dcc0238b08806b01ac28f8351074a21ac490886d012600d400480e516fe2c3c023ce5701d100d6014806b0a3e0d441d2886d1026038402e81290126050c29c862b017e2dfc2f9859b06723c2413e8b2500fe022406a8017034a0f5485e90e5006a0bac3be402981d204340358093008e2b8c5bf8b1115922d1c05f8028808f02ac086809300d603a4023811d0116023c03b85c107620d4c8e34047821a05ec02a8047017a038427a807280ab01ac02a8ae300aa01ac05580c080ab025c02a80ab821a03a40558ab9093e2c02055c10d01d202ac9f18ab30b2a0ea2055c49f03aa21ac26d8093161d025e035810d01d202fc0498ac9018e2d1a039cc090512402a02ac10d00d602f407480e10126015435986e500e6022c08e4073a0164f8c87d80be80ab043403591ed02f602f4070805500e60474807831506d24242039c093021a01ac07480e1017a022c80986bf16022c3c559835300e5022e03b808f0b5e025c1a9808a811f02ac55c40558252024c086806b017a03a4070808f00aa127c35f93e3202601dc09d8ab880ab02f408e8f7f202204bc02a8b46811f01ac58881290126043405e80e101763dfc808812f16022c3c0478ab28177024c086806b00ee2c041a985af011704d4559404781d20384033808b017603d402380d902523f1a045c0f5000e182c0698129011503d60358878815702ac58040c78b8606ac1d4811d01ea02ac063409d862602720a7cac1158e2b241608ab882670c5439f924f216104b60948d5f062a08cc090c1f30039044e1c991a5234e026c19e859081df05bc00140d78666089a011d1a30046148a069c0070c0619ca066c51b234d02a61ca82ed1771015602a835316fd015656493e906f6057a006c65b010e0e4c13493bb1ea2024419e84bd0ece0c0c25a826906860cbc19e86e9021a01ec019800d012a05ea003c12900aa001c04cc0e1000501a618980d280ab04a4033800700aa10e402a80158cde005202ac0a900cd012e090812d009640d481881131fa5001e09980550152135402a810d026603bc05492a30d42001c02c9433024e0fbc33192a30d4a1aa4066844d01d202a4034842d0de208d44258313062a0a44022930f020e05ec83e839527ce035c02091f301da302442684811fd242dc04c90c882674a340948132829b09dc041cb47167e2d143918751010504ce09993c500a904ce02a8659015200560348671002a1a5c2f140ef80aa03bc0548129256a007a077c0a900d2196431a80150896178c16880ee80ab04a402a808b80ce034202ac6590ce618d407086f725d646bc094805480eb022c03a41278252007a092c1251f1600b40ef906a824b04947da81db1f4104960ec92cc8147144c09340038876000a045c08b1f4e028c85e411981c242f2074c10d167a03a4086809300d60464004805d16d60494315835317890466004811919fa3dd45f741198232349c2fc8bfe82333dd4092835317f903a6074810d1679) (q (ReplayFast.packedGroup 5 0x34338866f010e03a401480e102861bdc36e86e900460c4c18a9151025203bc001801d00b6088c23e802500563ffc1018fde805708141009086804b03ec016402382521ba437b80250006026495a822b0045000e0708002804f4a349538048804b1ba4070847300074a3400140238dd21bdc00080a10241004e000817a801f1bdc02640018002003603380e10252007c8e7802e8003003402e80430052009c000828300260c4c18a83690522003c03691a5234e164402a8122801f004c18a8369001e010c84840138002003407086f100264a3400d8016802701740138013004601b4007402380520e4c8d1802323e2485411d81008047468c014839300d6066c93f86630165004e013805d00d6004c03680b701460092009c02709da0004009800f00ba010c01482ad21220cbc39e401380860cac848800f8002038437b801e8003009c006805d00860504074802901c2004c049800109da011c065806d00460cac19d83752122005c223802b04ce029c8b291ef24c647148df800f0b0a067c0f880ff095a052c09f85c302ca042c40e8b2f0d362cd2015c05d00d61b7407e402380860004023802707de01b42768029002601740708023212200ac0f780b904ce1b7400f402b80ba00a40708ea71b7e459436e810680470174014832f01da054c08a80c8800300a402180270026003402e814101d201ac1c98023019601b4000851900560cbc199836906da05542c291c5006209a400586b30dae06a4096803a805700f400082f50052009c00980230a32010c1f7806d01960e4c006814101c2424401980870ce2007a000c02b0052009c009802300da032c1c980430126017414d81c926be4244000808d04c207c409980dd03a100ae01e80270052004c01183ef008601b40658393001a05041fc85170ece0bdc022802b006603340a980310092002c02f402b80ba010c0148333068a4244134808d0dae16c4015404580da032c02e8043028203848b280b9238a01f4083403d8052009c00980230726017401e83f90a2e49fc19e834101d6098a01ec029004e004c01180cb0726003402181410602066c06d83410a320abc3f44023a346469c90a80da80270c4c18a83690052009c006805d0086038400983ef00da008c022800b01e6021c3388106805700ac00e402380520174006802706260c541b4801300da0e4c931803d03de03cc131857d05de0bc4011403d80ba498c0138029001a0c4c18a836900260fbc021839302820a448c880e10376114409480510eb6027c01e822100b20512009c3930026044a02cc6710e120242009c04323e2159c091927d05de098c009815b03d2) (ReplayFast.packedGroup 4 0x4a3401b80af00260c4c00a81590036037c21c80a507de1b5c3788dbf046a072c00c401b8252000c006802901c2059c21c84ed25461b5c3788266802b00340098313001e4a3403d8129000600a4070801502ce4ad421c84ed0a32005c36b86e50261005e1cc80c3028609b411d832f068a00ca00ac3130002133c0618037015e4a34014839900060384087821901be00e400b8109003604c4042825703161c7480e804b212d004e0078001099e04a401b80af251a01ec0a180930006003401480e11ea2047c95a843907de005400981fd002e007439f82bb04a6097c37e401d8006000401480e1053218f4166808700ca0dcc9d4801900360bec0d0901c802f024c0008573059a220200ac0e108e2029401093a9009e0a62009c3150522003c02f8129006e024c03580130a86005c000928d00ae01ac07084c50ae601041a5832901e1004e00b801d167e2dc41288b72801f04a4002c0d10007003401480e10cde19c40438003085610bc00793af2302032c37b86dd0dd200fc0098399000a36fc19e832f00f600cc0088148800b00a41c98003001e4ebc00686710cde1ba401f86f701964604217842b010e038408f807b0a4616143b3801500f210c40248027000a04c2007c00d000610bc215802901c2004c9d88f5109da003a001c00102f6))) (q (ReplayFast.packedGroup 3 0x63a002c1290126000c006800100d603840078009000e028400883130eea001402f80391ade1b7c29c803523c5004600380e9001e00242dd807b025200a400680e1002204140b3801307be468c90a91a5002e12b411280570a720c4409b401180520e6400a4007801e04a40148399000e004400ac0132346469c0cd40118252000c006802902ce004c8d180108027000c029800c80230e6407083f9242a469413380b5018a1bc41108472800f000c07080070dfe007a003c029002201ac3ba83130012000c0708117234a18fc3058007019e43e47f990ed136a4362007c12900520e640498003001a0004070800f099e) (q (ReplayFast.packedGroup 1 0xc0708129000a001c354824b020d001e002807b0252000c070801f005207a414183990186050c9468013256a017c04d91c10456035c00593a326ba) (ReplayFast.packedGroup 0 0x86800102f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39236 : (runProg 6 (evenMask 217) (s39236,get4 s39236 0) p39236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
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
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h60 h64 h67 h72 h76 h80 h84 h98 h103 h120 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s39236 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,Z7029,(R u1 Z3 1)⟩,⟨Z1107,Z4336,Z1107,Z1107⟩,⟨Z1821,Z5312,Z1821,Z1821⟩,⟨(R u113 Z2507 113),(R Z6192 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z255,Z3641,Z7544,Z255⟩,⟨Z1229,(R Z4648 u103 103),Z1229,Z1229⟩,⟨Z1987,Z5447,Z1987,Z1987⟩,⟨(R u113 Z2720 113),(R Z6408 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3852,(R Z7733 u98 98),(R Z509 u76 76)⟩,⟨Z1408,(R (R Z4815 u8 8) u72 72),Z1408,Z1408⟩,⟨Z2211,Z5742,Z2211,Z2211⟩,⟨(R u49 Z2895 49),(R Z6546 u98 98),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4029 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1565 29),Z5060,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2325 109),Z6036,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3060 60),(R Z6753 u28 28),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,(R Z7216 u28 28),(R u1 Z36 1)⟩,⟨Z1135,Z4418,Z1135,Z1135⟩,⟨Z1837,(R Z5334 u84 84),Z1837,Z1837⟩,⟨(R u49 Z2525 49),Z6224,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3697,(R Z7589 u98 98),(R Z297 u72 72)⟩,⟨Z1316,(R (R Z4759 u8 8) u72 72),Z1316,Z1316⟩,⟨(R (R Z2056 u8 8) u56 56),Z5492,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u120 Z2772 120),Z6440,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R (R Z559 u67 67) u76 76),Z3880,Z7798,(R (R Z559 u67 67) u76 76)⟩,⟨(R u29 Z1474 29),(R (R Z4833 u8 8) u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2237,Z5806,Z2237,Z2237⟩,⟨(R u60 Z2957 60),Z6582,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z926,Z4146,Z926,Z926⟩,⟨(R (R Z1627 u16 16) u28 28),Z5108,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u109 Z2359 109),Z6072,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3179 u64 64),(R Z6818 u28 28),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3536,(R Z7347 u28 28),(R Z87 u98 98)⟩,⟨Z1167,Z4510,Z1167,Z1167⟩,⟨Z1869,(R Z5377 u84 84),Z1869,Z1869⟩,⟨(R u49 Z2576 49),Z6274,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z406,Z3739,Z7662,Z406⟩,⟨Z1349,(R (R Z4777 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2136,(R Z5559 u103 103),Z2136,Z2136⟩,⟨(R Z2809 u56 56),Z6476,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z4853 u8 8) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u12 Z2257 12),Z5964,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2996 u124 124),Z6630,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z962,Z4208,Z962,Z962⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5164,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2396 45),Z6116,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 Z3293 128),Z6848,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z3591,Z7508,(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1194,(R Z4592 u103 103),Z1194,Z1194⟩,⟨Z1943,Z5418,Z1943,Z1943⟩,⟨(R u113 Z2614 113),Z6372,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z470 12),Z3794,(R Z7702 u28 28),(R u12 Z470 12)⟩,⟨(R Z1385 u28 28),(R (R (R Z4797 u8 8) u72 72) u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2178,Z5661,Z2178,Z2178⟩,⟨(R u120 Z2873 120),(R Z6512 u28 28),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4011 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z4875 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2300 45),Z6000,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3025,Z6674,Z3025,Z3025⟩⟩,⟨⟨Z1042,(R Z4280 u84 84),Z1042,Z1042⟩,⟨Z1770,Z5234,Z1770,Z1770⟩,⟨(R (R Z2460 u16 16) u64 64),Z6150,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3327,(R Z6971 u28 28),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3432,Z7095,(R u1 Z18 1)⟩,⟨Z1113,Z4352,Z1113,Z1113⟩,⟨Z1825,(R Z5316 u84 84),Z1825,Z1825⟩,⟨(R u113 Z2511 113),Z6200,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z267,Z3647,Z7559,Z267⟩,⟨(R (R Z1248 u72 72) u84 84),Z4670,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1994,Z5463,Z1994,Z1994⟩,⟨Z2742,Z6416,Z2742,Z2742⟩⟩,⟨⟨(R u12 Z517 12),Z3860,(R Z7742 u98 98),(R u12 Z517 12)⟩,⟨Z1412,(R (R Z4819 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2217,Z5760,Z2217,Z2217⟩,⟨(R u113 Z2927 113),(R Z6554 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4042 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1569 29),(R Z5076 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2330 45),Z6048,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z6794,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R Z7245 u28 28),(R u1 Z40 1)⟩,⟨Z1143,Z4436,Z1143,Z1143⟩,⟨Z1851,(R Z5345 u84 84),Z1851,Z1851⟩,⟨(R u49 Z2529 49),Z6242,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z316,Z3708,(R Z7635 u28 28),Z316⟩,⟨(R Z1333 u28 28),(R (R Z4763 u8 8) u72 72),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u120 Z2073 120),Z5530,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2776 120),(R Z6452 u28 28),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z564 u67 67),Z3884,Z7835,(R Z564 u67 67)⟩,⟨(R u29 Z1483 29),(R (R Z4839 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2241,Z5838,Z2241,Z2241⟩,⟨Z2964,Z6592,Z2964,Z2964⟩⟩,⟨⟨(R Z930 u84 84),Z4164,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5125,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2363 109),Z6080,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3183,Z6823,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3546,Z7390,(R u1 Z92 1)⟩,⟨Z1174,Z4547,Z1174,Z1174⟩,⟨Z1894,(R Z5383 u84 84),Z1894,Z1894⟩,⟨(R u49 Z2586 49),Z6284,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3759,Z7674,(R u1 Z420 1)⟩,⟨Z1355,(R (R Z4783 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2150,Z5586,Z2150,Z2150⟩,⟨(R u120 Z2818 120),Z6484,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z671,(R (R Z3994 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1499 93),(R (R Z4859 u8 8) u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z5976,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3000 60),Z6638,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R (R Z986 u67 67) u84 84),Z4228,(R (R Z986 u67 67) u84 84),(R (R Z986 u67 67) u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5176,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2411 109),Z6124,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u128 Z3300 128),Z6857,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨Z194,Z3613,(R Z7515 u28 28),Z194⟩,⟨Z1198,Z4600,Z1198,Z1198⟩,⟨Z1960,(R Z5423 u103 103),Z1960,Z1960⟩,⟨Z2626,Z6380,Z2626,Z2626⟩⟩,⟨⟨Z476,Z3810,(R Z7707 u28 28),Z476⟩,⟨Z1391,(R (R Z4801 u8 8) u72 72),Z1391,Z1391⟩,⟨(R Z2186 u98 98),(R Z5680 u103 103),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u128 (R u120 Z2877 120) 128),(R Z6520 u28 28),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4016 u8 8) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1532 93),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2313 109),Z6008,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3042,Z6681,Z3042,Z3042⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4296 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1787,Z5249,Z1787,Z1787⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6160,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3335,Z6978,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,Z7145,(R u65 Z23 65)⟩,⟨Z1119,Z4384,Z1119,Z1119⟩,⟨Z1829,(R Z5320 u84 84),Z1829,Z1829⟩,⟨(R u113 Z2515 113),Z6208,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z283,Z3668,Z7572,Z283⟩,⟨(R u93 Z1281 93),Z4732,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2001,Z5471,Z2001,Z2001⟩,⟨(R Z2755 u56 56),Z6424,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u12 Z522 12),Z3866,(R Z7749 u98 98),(R u12 Z522 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z4825 u8 8) u72 72),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2223,Z5772,Z2223,Z2223⟩,⟨(R u113 Z2939 113),(R Z6562 u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4047 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),(R Z5086 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2334 45),Z6056,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6799,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,(R Z7309 u28 28),(R u1 Z44 1)⟩,⟨Z1147,Z4444,Z1147,Z1147⟩,⟨Z1861,(R Z5356 u84 84),Z1861,Z1861⟩,⟨(R u113 Z2549 113),(R Z6254 u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3718,(R Z7640 u28 28),(R Z323 u8 8)⟩,⟨Z1341,(R (R Z4769 u8 8) u72 72),Z1341,Z1341⟩,⟨(R u45 Z2095 45),Z5542,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2785,Z6460,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z580 12),Z3938,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1487 93),(R (R Z4843 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u12 Z2246 12),(R Z5910 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2982,Z6606,Z2982,Z2982⟩⟩,⟨⟨Z934,Z4187,Z934,Z934⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5130 u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨Z2382,Z6088,Z2382,Z2382⟩,⟨Z3211,(R Z6831 u28 28),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3561,Z7494,(R u1 Z102 1)⟩,⟨Z1179,Z4556,Z1179,Z1179⟩,⟨(R Z1920 u103 103),(R (R Z5391 u84 84) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2590 49),Z6356,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3764,(R (R Z7689 u28 28) u98 98),(R u65 Z447 65)⟩,⟨Z1359,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1359,Z1359⟩,⟨Z2156,Z5610,Z2156,Z2156⟩,⟨Z2831,(R (R Z6496 u28 28) u98 98),Z2831,Z2831⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4000 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1503 29),(R (R Z4863 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2273,Z5984,Z2273,Z2273⟩,⟨(R u60 Z3005 60),Z6654,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z993,Z4252,Z993,Z993⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5213,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2424 109),(R Z6132 u98 98),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 (R u120 Z3310 120) 128),Z6876,(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3617,(R Z7523 u98 98),(R u65 Z221 65)⟩,⟨Z1202,Z4620,Z1202,Z1202⟩,⟨(R Z1972 u98 98),Z5430,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u120 Z2666 120),Z6388,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z495,Z3817,(R Z7713 u28 28),Z495⟩,⟨Z1395,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1395,Z1395⟩,⟨Z2197,Z5718,Z2197,Z2197⟩,⟨(R u128 (R u120 Z2881 120) 128),(R Z6534 u98 98),(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩,⟨⟨Z776,(R (R (R Z4020 u8 8) u72 72) u103 103),Z776,Z776⟩,⟨(R u93 Z1536 93),(R (R Z4887 u8 8) u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2317 109),Z6016,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3046 u124 124),Z6690,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4312 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1812 u103 103),Z5270,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6172,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3351,(R Z6987 u28 28),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3458,Z7180,(R u65 Z31 65)⟩,⟨Z1131,Z4395,Z1131,Z1131⟩,⟨Z1833,(R Z5328 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2521 113),Z6216,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z293,Z3684,(R Z7582 u28 28),Z293⟩,⟨(R u93 Z1293 93),(R (R Z4755 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2035,Z5479,Z2035,Z2035⟩,⟨(R u120 Z2764 120),Z6432,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z550,Z3875,Z7771,Z550⟩,⟨(R u29 Z1469 29),(R (R Z4829 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2230,(R Z5795 u103 103),Z2230,Z2230⟩,⟨(R u60 Z2950 60),Z6574,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z894,Z4136,Z894,Z894⟩,⟨(R u93 Z1593 93),Z5093,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2338 45),(R Z6064 u98 98),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6808 u98 98),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R (R Z7343 u28 28) u98 98),(R u65 Z64 65)⟩,⟨Z1158,Z4464,Z1158,Z1158⟩,⟨(R Z1865 u98 98),(R Z5373 u84 84),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2555 113),Z6266,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u72 72) u103 103),Z3733,Z7653,(R (R (R Z348 u67 67) u72 72) u103 103)⟩,⟨Z1345,(R (R Z4773 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u109 Z2115 109),Z5552,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2803,Z6468,Z2803,Z2803⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z3980 u8 8) u72 72),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1491 93),(R (R Z4849 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5956,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z2992,Z6614,Z2992,Z2992⟩⟩,⟨⟨Z954,Z4200,Z954,Z954⟩,⟨(R u80 Z1646 80),Z5148,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2386 45),Z6096,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3235 u64 64),(R Z6839 u98 98),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3572,Z7503,(R u12 Z149 12)⟩,⟨Z1186,Z4584,Z1186,Z1186⟩,⟨Z1935,(R Z5403 u84 84),Z1935,Z1935⟩,⟨(R u113 Z2604 113),(R Z6364 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u12 Z462 12),Z3771,(R (R Z7695 u28 28) u98 98),(R u12 Z462 12)⟩,⟨(R Z1381 u28 28),(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2160,Z5624,Z2160,Z2160⟩,⟨(R u120 Z2869 120),(R Z6504 u28 28),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z715,(R (R Z4007 u8 8) u72 72),Z715,Z715⟩,⟨(R u29 Z1507 29),(R (R Z4869 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5992 u98 98),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3011,Z6662,Z3011,Z3011⟩⟩,⟨⟨Z1001,(R Z4260 u84 84),Z1001,Z1001⟩,⟨Z1735,Z5220,Z1735,Z1735⟩,⟨(R Z2456 u64 64),Z6140,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3319,Z6950,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3632,Z7540,(R u65 Z233 65)⟩,⟨(R Z1223 u56 56),(R Z4625 u103 103),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z1976 u98 98),Z5441,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2708 113),Z6396,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z505,Z3823,(R Z7721 u28 28),Z505⟩,⟨Z1402,(R (R Z4811 u8 8) u72 72),Z1402,Z1402⟩,⟨Z2205,(R Z5725 u103 103),Z2205,Z2205⟩,⟨(R u120 Z2885 120),(R Z6540 u98 98),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4025 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1555 29),(R (R Z4893 u8 8) u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2321 109),Z6024,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3050 u124 124),Z6704,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z1099,Z4319,Z1099,Z1099⟩,⟨(R (R Z1817 u67 67) u103 103),Z5284,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u49 Z2497 49),Z6184,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3359,Z7009,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,Z7082,(R u1 Z4 1)⟩,⟨Z1108,(R Z4338 u103 103),Z1108,Z1108⟩,⟨Z1822,(R Z5313 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2508 113),(R Z6194 u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z256,Z3642,Z7546,Z256⟩,⟨(R u120 Z1231 120),Z4656,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1989,Z5452,Z1989,Z1989⟩,⟨(R u113 Z2726 113),(R Z6410 u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3854,(R Z7734 u98 98),(R Z511 u76 76)⟩,⟨Z1409,(R (R Z4816 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2212,(R Z5753 u103 103),Z2212,Z2212⟩,⟨(R u49 Z2902 49),(R Z6548 u98 98),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4030 u8 8) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1566 29),(R Z5065 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2326 109),Z6038,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 Z3066 60),Z6756,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,(R Z7240 u28 28),(R u1 Z37 1)⟩,⟨Z1138,Z4422,Z1138,Z1138⟩,⟨Z1838,(R Z5338 u84 84),Z1838,Z1838⟩,⟨(R u49 Z2526 49),Z6226,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z298,Z3699,Z7606,Z298⟩,⟨Z1327,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1327,Z1327⟩,⟨Z2067,Z5497,Z2067,Z2067⟩,⟨(R u120 Z2773 120),Z6442,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z560 u67 67) u76 76),Z3881,Z7803,(R (R Z560 u67 67) u76 76)⟩,⟨(R u29 Z1475 29),(R (R Z4836 u8 8) u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2238,Z5816,Z2238,Z2238⟩,⟨(R u60 Z2958 60),Z6584,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z927,Z4147,Z927,Z927⟩,⟨(R (R Z1628 u28 28) u64 64),Z5114,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u109 Z2360 109),Z6074,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3180 u64 64),(R Z6819 u98 98),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,(R Z7350 u28 28),(R u1 Z89 1)⟩,⟨Z1169,Z4519,Z1169,Z1169⟩,⟨(R Z1870 u98 98),(R Z5380 u84 84),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u49 Z2577 49),Z6276,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3741,Z7667,(R u1 Z408 1)⟩,⟨Z1350,(R (R Z4778 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2144,(R Z5564 u103 103),Z2144,Z2144⟩,⟨(R Z2810 u56 56),Z6478,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z3988 u8 8) u72 72) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z4854 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z5966,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z2997,Z6632,Z2997,Z2997⟩⟩,⟨⟨Z980,Z4218,Z980,Z980⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z5165 u103 103),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u45 Z2397 45),Z6118,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 Z3294 128),Z6849,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z3594,Z7509,(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1195,Z4593,Z1195,Z1195⟩,⟨Z1945,Z5419,Z1945,Z1945⟩,⟨(R u113 Z2615 113),Z6374,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3795,(R Z7703 u28 28),(R u12 Z471 12)⟩,⟨Z1388,(R (R (R Z4798 u8 8) u72 72) u84 84),Z1388,Z1388⟩,⟨(R Z2183 u98 98),Z5674,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u128 (R u120 Z2874 120) 128),(R Z6514 u28 28),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4012 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1528 93),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2301 45),Z6002,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3037,Z6676,Z3037,Z3037⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4284 u84 84) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1782,Z5238,Z1782,Z1782⟩,⟨(R (R Z2461 u16 16) u64 64),Z6152,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3328,Z6973,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3433,Z7110,(R u65 Z20 65)⟩,⟨Z1114,Z4362,Z1114,Z1114⟩,⟨Z1826,(R Z5317 u84 84),Z1826,Z1826⟩,⟨(R u113 Z2512 113),Z6202,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3649,(R Z7567 u28 28),(R Z270 u8 8)⟩,⟨Z1254,Z4676,Z1254,Z1254⟩,⟨Z1995,Z5464,Z1995,Z1995⟩,⟨Z2743,Z6418,Z2743,Z2743⟩⟩,⟨⟨(R u12 Z518 12),Z3861,(R Z7743 u98 98),(R u12 Z518 12)⟩,⟨Z1440,(R (R Z4820 u8 8) u72 72),Z1440,Z1440⟩,⟨Z2219,(R Z5762 u103 103),Z2219,Z2219⟩,⟨(R u113 Z2928 113),(R Z6556 u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4043 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5078 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2331 45),Z6050,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z6795 u28 28),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,Z7265,(R u1 Z41 1)⟩,⟨Z1144,(R Z4438 u103 103),Z1144,Z1144⟩,⟨Z1852,(R Z5350 u84 84),Z1852,Z1852⟩,⟨(R u49 Z2530 49),Z6246,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z320,Z3710,(R Z7636 u28 28),Z320⟩,⟨Z1335,(R (R Z4766 u8 8) u72 72),Z1335,Z1335⟩,⟨(R (R Z2078 u72 72) u103 103),Z5533,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2777,(R Z6454 u98 98),Z2777,Z2777⟩⟩,⟨⟨(R u12 Z567 12),Z3885,Z7844,(R u12 Z567 12)⟩,⟨(R u93 Z1484 93),(R (R Z4840 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2242,Z5841,Z2242,Z2242⟩,⟨Z2965,Z6596,Z2965,Z2965⟩⟩,⟨⟨(R Z931 u84 84),Z4167,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5126,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2364 109),Z6082,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u128 Z3195 128),Z6826,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3547,Z7489,(R u1 Z99 1)⟩,⟨Z1175,Z4551,Z1175,Z1175⟩,⟨(R u109 Z1905 109),(R Z5384 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),Z6350,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3760,Z7678,(R u65 Z434 65)⟩,⟨Z1356,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1356,Z1356⟩,⟨Z2151,Z5596,Z2151,Z2151⟩,⟨(R u120 Z2820 120),Z6486,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z3996 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1500,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1500,Z1500⟩,⟨(R u60 (R u12 Z2262 12) 60),Z5978,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 Z3002 60),Z6640,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R Z988 u67 67),Z4246,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5192,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2412 109),(R Z6126 u28 28),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u128 (R u120 Z3304 120) 128),Z6858,(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3614,(R Z7516 u28 28),(R u1 Z195 1)⟩,⟨Z1199,Z4604,Z1199,Z1199⟩,⟨Z1966,Z5424,Z1966,Z1966⟩,⟨Z2628,Z6382,Z2628,Z2628⟩⟩,⟨⟨Z478,Z3811,(R Z7709 u28 28),Z478⟩,⟨Z1392,(R (R Z4802 u8 8) u72 72),Z1392,Z1392⟩,⟨(R Z2187 u98 98),Z5707,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u120 Z2878 120),(R Z6524 u28 28),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4017 u8 8) u72 72) u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1533 93),(R (R (R Z4882 u8 8) u72 72) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2314 109),Z6010,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,Z6682,Z3043,Z3043⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4306 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1788,(R Z5250 u103 103),Z1788,Z1788⟩,⟨(R u128 Z2478 128),Z6162,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3337,(R (R Z6982 u28 28) u98 98),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,Z7148,(R u65 Z28 65)⟩,⟨Z1122,Z4388,Z1122,Z1122⟩,⟨Z1830,(R Z5321 u84 84),Z1830,Z1830⟩,⟨(R u113 Z2516 113),Z6210,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z290,Z3672,Z7575,Z290⟩,⟨(R u93 Z1286 93),(R (R (R Z4752 u8 8) u72 72) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2030,(R Z5473 u103 103),Z2030,Z2030⟩,⟨(R Z2757 u56 56),Z6426,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z524,Z3868,(R Z7761 u98 98),Z524⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z4826 u8 8) u72 72),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2224,Z5788,Z2224,Z2224⟩,⟨Z2942,(R Z6564 u98 98),Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4048 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5087 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2335 45),(R Z6058 u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6803,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,Z7312,(R u1 Z45 1)⟩,⟨Z1148,Z4446,Z1148,Z1148⟩,⟨Z1862,(R Z5362 u84 84),Z1862,Z1862⟩,⟨(R u113 Z2550 113),Z6258,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3719,(R Z7644 u98 98),(R Z325 u8 8)⟩,⟨Z1342,(R (R Z4770 u8 8) u72 72),Z1342,Z1342⟩,⟨(R u45 Z2096 45),(R Z5543 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2787,Z6462,Z2787,Z2787⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3946,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1488 93),(R (R Z4844 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2248 60),Z5935,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2989,Z6608,Z2989,Z2989⟩⟩,⟨⟨Z936,Z4188,Z936,Z936⟩,⟨Z1643,Z5136,Z1643,Z1643⟩,⟨(R u45 Z2383 45),Z6090,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3229,(R Z6832 u28 28),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3563,Z7498,(R u1 Z103 1)⟩,⟨Z1180,(R Z4558 u103 103),Z1180,Z1180⟩,⟨Z1924,(R (R Z5396 u84 84) u103 103),Z1924,Z1924⟩,⟨(R u49 Z2591 49),(R Z6358 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z455,Z3765,(R (R Z7690 u28 28) u98 98),Z455⟩,⟨Z1360,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1360,Z1360⟩,⟨Z2157,Z5618,Z2157,Z2157⟩,⟨(R Z2839 u103 103),(R Z6498 u28 28),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4002 u8 8) u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1504 29),(R (R Z4866 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2279,(R Z5986 u28 28),Z2279,Z2279⟩,⟨(R u60 Z3006 60),Z6656,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z995,(R Z4254 u84 84),Z995,Z995⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5214 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2433 u103 103),Z6134,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u128 (R Z3313 u124 124) 128),(R Z6921 u28 28),(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3618,Z7531,(R u65 Z226 65)⟩,⟨Z1203,(R Z4622 u103 103),Z1203,Z1203⟩,⟨(R Z1973 u98 98),Z5431,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6390,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z502,Z3818,(R Z7715 u28 28),Z502⟩,⟨Z1396,(R (R Z4806 u8 8) u72 72),Z1396,Z1396⟩,⟨Z2198,Z5719,Z2198,Z2198⟩,⟨(R u120 Z2882 120),(R Z6536 u98 98),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4022 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1552,(R (R Z4888 u8 8) u72 72),Z1552,Z1552⟩,⟨(R u109 Z2318 109),Z6018,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3047 u124 124),Z6692,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u93 Z1088 93),Z4314,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5277 u103 103),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u49 Z2490 49),Z6178,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3352,(R Z6990 u28 28),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3460,Z7203,(R u65 Z32 65)⟩,⟨Z1132,Z4396,Z1132,Z1132⟩,⟨Z1834,(R Z5330 u84 84),Z1834,Z1834⟩,⟨Z2522,Z6218,Z2522,Z2522⟩⟩,⟨⟨(R Z294 u72 72),Z3689,(R Z7584 u28 28),(R Z294 u72 72)⟩,⟨(R u93 Z1299 93),(R (R Z4756 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2041,Z5480,Z2041,Z2041⟩,⟨Z2768,Z6434,Z2768,Z2768⟩⟩,⟨⟨Z551,Z3876,Z7776,Z551⟩,⟨(R u29 Z1471 29),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2232,Z5800,Z2232,Z2232⟩,⟨Z2952,Z6576,Z2952,Z2952⟩⟩,⟨⟨Z906,Z4138,Z906,Z906⟩,⟨(R u93 Z1594 93),Z5103,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2339 45),Z6066,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6810,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3527,(R Z7344 u28 28),(R u65 Z66 65)⟩,⟨Z1160,Z4466,Z1160,Z1160⟩,⟨(R Z1866 u98 98),(R (R Z5374 u84 84) u103 103),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2557 113),Z6268,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u72 72) u103 103),Z3735,Z7655,(R (R (R Z349 u67 67) u72 72) u103 103)⟩,⟨Z1346,(R (R Z4774 u8 8) u72 72),Z1346,Z1346⟩,⟨(R u109 Z2116 109),Z5553,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2804,Z6470,Z2804,Z2804⟩⟩,⟨⟨Z618,(R (R Z3982 u8 8) u72 72),Z618,Z618⟩,⟨(R u93 Z1492 93),(R (R Z4850 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2253,Z5958,Z2253,Z2253⟩,⟨(R Z2993 u124 124),Z6616,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z957,Z4202,Z957,Z957⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5158,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2393 45),Z6102,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 Z3242 128),(R Z6840 u98 98),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3575,Z7504,(R u12 Z161 12)⟩,⟨Z1187,Z4588,Z1187,Z1187⟩,⟨Z1936,(R Z5407 u84 84),Z1936,Z1936⟩,⟨(R u113 Z2605 113),Z6366,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u12 Z463 12),Z3773,(R Z7697 u28 28),(R u12 Z463 12)⟩,⟨(R Z1382 u28 28),(R (R (R Z4792 u8 8) u72 72) u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2162,Z5652,Z2162,Z2162⟩,⟨(R u120 Z2870 120),(R Z6506 u28 28),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z722,(R (R Z4008 u8 8) u72 72),Z722,Z722⟩,⟨(R u29 Z1508 29),(R (R Z4870 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5994,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3015,Z6664,Z3015,Z3015⟩⟩,⟨⟨Z1002,(R Z4266 u84 84),Z1002,Z1002⟩,⟨Z1736,Z5221,Z1736,Z1736⟩,⟨(R Z2457 u16 16),Z6142,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3320,Z6951,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3633,Z7541,(R u65 Z239 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4628 u103 103),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z1978,Z5443,Z1978,Z1978⟩,⟨(R u113 Z2713 113),Z6402,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3824,(R Z7725 u28 28),(R Z506 u76 76)⟩,⟨Z1404,(R (R Z4812 u8 8) u72 72),Z1404,Z1404⟩,⟨Z2206,(R Z5730 u103 103),Z2206,Z2206⟩,⟨(R u128 (R u120 Z2886 120) 128),(R Z6541 u98 98),(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4026 u8 8) u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1556 29),(R (R Z4896 u8 8) u72 72),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2322 109),Z6030,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3051,(R Z6720 u28 28),Z3051,Z3051⟩⟩,⟨⟨Z1101,Z4328,Z1101,Z1101⟩,⟨Z1818,(R Z5286 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2498 49),Z6186,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3373,Z7011,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3422,Z7083,(R u1 Z8 1)⟩,⟨Z1111,(R Z4340 u103 103),Z1111,Z1111⟩,⟨Z1823,(R Z5314 u84 84),Z1823,Z1823⟩,⟨(R u113 Z2509 113),(R Z6196 u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z257,Z3644,Z7547,Z257⟩,⟨(R u120 Z1236 120),Z4666,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1990,Z5455,Z1990,Z1990⟩,⟨Z2731,(R Z6412 u98 98),Z2731,Z2731⟩⟩,⟨⟨Z512,Z3858,(R Z7735 u98 98),Z512⟩,⟨Z1410,(R (R Z4817 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2213,Z5754,Z2213,Z2213⟩,⟨(R u49 Z2907 49),(R Z6550 u98 98),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4031 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1567 29),(R Z5073 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2328 109),Z6040,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z6768 u28 28),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,(R Z7241 u28 28),(R u1 Z38 1)⟩,⟨Z1140,Z4426,Z1140,Z1140⟩,⟨Z1849,(R Z5342 u84 84),Z1849,Z1849⟩,⟨(R u49 Z2527 49),Z6238,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3703,Z7612,(R Z299 u72 72)⟩,⟨(R Z1329 u28 28),(R (R Z4761 u8 8) u72 72),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u120 Z2068 120),Z5523,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2774 120),Z6444,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R (R Z562 u67 67) u76 76),Z3882,Z7810,(R (R Z562 u67 67) u76 76)⟩,⟨(R u29 Z1476 29),(R (R Z4837 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2239,(R Z5822 u103 103),Z2239,Z2239⟩,⟨(R u60 Z2959 60),Z6586,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z928,Z4156,Z928,Z928⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5115,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2361 109),Z6076,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3181 u64 64),Z6821,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3542,(R Z7351 u28 28),(R u1 Z90 1)⟩,⟨Z1170,Z4520,Z1170,Z1170⟩,⟨Z1871,(R Z5381 u84 84),Z1871,Z1871⟩,⟨(R u49 Z2578 49),Z6280,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3756,Z7668,(R u1 Z414 1)⟩,⟨Z1353,(R (R Z4779 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2145,(R Z5565 u103 103),Z2145,Z2145⟩,⟨(R u120 Z2815 120),Z6480,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z3990 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),(R (R Z4857 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u60 Z2259 60),Z5968,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z2998 u124 124),Z6634,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z983 u67 67) u84 84),Z4219,(R (R Z983 u67 67) u84 84),(R (R Z983 u67 67) u84 84)⟩,⟨Z1659,(R Z5170 u103 103),Z1659,Z1659⟩,⟨(R u45 Z2398 45),Z6120,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 (R u120 Z3298 120) 128),Z6850,(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3595,Z7510,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1196,Z4595,Z1196,Z1196⟩,⟨Z1948,Z5420,Z1948,Z1948⟩,⟨(R u113 Z2616 113),Z6376,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3799,(R Z7705 u28 28),(R u12 Z472 12)⟩,⟨Z1389,(R (R Z4799 u8 8) u72 72),Z1389,Z1389⟩,⟨(R Z2184 u98 98),Z5678,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u128 (R u120 Z2875 120) 128),(R Z6516 u28 28),(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4014 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1529 93),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2302 45),Z6004,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3038,Z6678,Z3038,Z3038⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4288 u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1783,(R Z5239 u103 103),Z1783,Z1783⟩,⟨(R u128 Z2469 128),Z6154,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3331,Z6974,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,Z7112,(R u65 Z21 65)⟩,⟨Z1116,Z4364,Z1116,Z1116⟩,⟨Z1827,(R Z5318 u84 84),Z1827,Z1827⟩,⟨(R u113 Z2513 113),Z6204,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z281,Z3651,Z7570,Z281⟩,⟨(R u29 Z1255 29),Z4692,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1996,(R Z5465 u103 103),Z1996,Z1996⟩,⟨Z2752,Z6420,Z2752,Z2752⟩⟩,⟨⟨(R u12 Z519 12),Z3863,(R Z7745 u98 98),(R u12 Z519 12)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z4821 u8 8) u72 72),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2220,(R Z5766 u103 103),Z2220,Z2220⟩,⟨(R u113 Z2933 113),(R Z6558 u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4044 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5079 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2332 45),Z6052,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3105,(R Z6796 u98 98),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,Z7285,(R u1 Z42 1)⟩,⟨Z1145,Z4442,Z1145,Z1145⟩,⟨Z1853,(R Z5353 u84 84),Z1853,Z1853⟩,⟨(R u49 Z2531 49),(R Z6250 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3713,(R Z7637 u28 28),(R Z321 u8 8)⟩,⟨Z1336,(R (R Z4767 u8 8) u72 72),Z1336,Z1336⟩,⟨Z2083,(R Z5534 u103 103),Z2083,Z2083⟩,⟨Z2779,(R Z6456 u98 98),Z2779,Z2779⟩⟩,⟨⟨(R u12 Z569 12),Z3886,Z7846,(R u12 Z569 12)⟩,⟨(R u93 Z1485 93),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2243,Z5852,Z2243,Z2243⟩,⟨Z2978,Z6602,Z2978,Z2978⟩⟩,⟨⟨(R Z932 u84 84),Z4183,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1637,Z5127,Z1637,Z1637⟩,⟨(R u109 Z2365 109),Z6084,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u128 Z3196 128),(R (R Z6829 u28 28) u98 98),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3550,(R Z7490 u28 28),(R u1 Z100 1)⟩,⟨Z1177,Z4553,Z1177,Z1177⟩,⟨(R u109 Z1906 109),(R Z5388 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2588 49),Z6352,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3762,Z7680,(R u65 Z440 65)⟩,⟨Z1357,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1357,Z1357⟩,⟨Z2152,Z5599,Z2152,Z2152⟩,⟨(R u120 Z2822 120),Z6488,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z3998 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z4861 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2269,Z5980,Z2269,Z2269⟩,⟨(R u60 Z3003 60),Z6644,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z990,Z4247,Z990,Z990⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5198 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2420 109),(R Z6128 u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 (R u120 Z3305 120) 128),Z6859,(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3615,(R Z7517 u28 28),(R u1 Z201 1)⟩,⟨Z1200,Z4616,Z1200,Z1200⟩,⟨Z1970,Z5425,Z1970,Z1970⟩,⟨(R Z2651 u56 56),Z6384,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z491,Z3813,(R Z7710 u28 28),Z491⟩,⟨Z1393,(R (R Z4803 u8 8) u72 72),Z1393,Z1393⟩,⟨(R Z2188 u98 98),(R Z5709 u103 103),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u120 Z2879 120),(R Z6528 u28 28),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u80 Z759 80),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1534 93),(R (R Z4883 u8 8) u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2315 109),Z6012,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3044,Z6683,Z3044,Z3044⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4308 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,Z5259,Z1789,Z1789⟩,⟨(R u80 Z2479 80),Z6164,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3339,(R Z6984 u28 28),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3454,Z7165,(R u65 Z29 65)⟩,⟨Z1124,(R Z4391 u103 103),Z1124,Z1124⟩,⟨Z1831,(R Z5325 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2518 113),Z6212,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z291,Z3675,(R Z7580 u28 28),Z291⟩,⟨(R u93 Z1287 93),(R (R Z4753 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2031,Z5474,Z2031,Z2031⟩,⟨(R u120 Z2762 120),Z6428,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z531,Z3873,Z7769,Z531⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z4827 u8 8) u72 72),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2225,(R Z5789 u103 103),Z2225,Z2225⟩,⟨Z2946,Z6570,Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4126 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z5088,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2336 45),(R Z6060 u28 28),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6806,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,(R Z7321 u28 28),(R u65 Z62 65)⟩,⟨Z1154,Z4450,Z1154,Z1154⟩,⟨Z1863,(R Z5363 u84 84),Z1863,Z1863⟩,⟨(R u113 Z2552 113),Z6260,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z340,Z3722,(R Z7645 u98 98),Z340⟩,⟨Z1343,(R (R Z4771 u8 8) u72 72),Z1343,Z1343⟩,⟨Z2107,Z5545,Z2107,Z2107⟩,⟨Z2801,Z6464,Z2801,Z2801⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z3978 u8 8) u72 72),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1489 93),(R (R Z4847 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u12 Z2249 12),Z5939,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2990,Z6610,Z2990,Z2990⟩⟩,⟨⟨Z941,Z4194,Z941,Z941⟩,⟨(R u80 Z1644 80),Z5139,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2384 45),Z6092,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3232 u64 64),(R Z6833 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3564,(R Z7501 u28 28),(R u1 Z104 1)⟩,⟨Z1181,(R Z4560 u103 103),Z1181,Z1181⟩,⟨Z1930,(R Z5401 u84 84),Z1930,Z1930⟩,⟨(R u113 Z2602 113),(R Z6360 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z459,Z3767,(R (R Z7691 u28 28) u98 98),Z459⟩,⟨Z1376,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1376,Z1376⟩,⟨Z2158,Z5619,Z2158,Z2158⟩,⟨(R u120 Z2867 120),(R Z6500 u28 28),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4003 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1505 29),(R (R Z4867 u8 8) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2290 u76 76),(R Z5988 u28 28),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u60 Z3007 60),Z6658,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z996,(R Z4256 u84 84),Z996,Z996⟩,⟨Z1733,Z5215,Z1733,Z1733⟩,⟨Z2435,Z6136,Z2435,Z2435⟩,⟨Z3317,Z6947,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3619,Z7534,(R u65 Z227 65)⟩,⟨Z1206,(R Z4623 u103 103),Z1206,Z1206⟩,⟨Z1974,Z5434,Z1974,Z1974⟩,⟨(R u49 Z2682 49),Z6392,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z503,Z3820,(R Z7716 u28 28),Z503⟩,⟨Z1400,(R (R Z4807 u8 8) u72 72),Z1400,Z1400⟩,⟨Z2199,Z5723,Z2199,Z2199⟩,⟨(R u128 (R u120 Z2883 120) 128),(R Z6537 u98 98),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4023 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1553,(R (R Z4889 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u109 Z2319 109),Z6020,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3048 u124 124),Z6694,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z1091,Z4316,Z1091,Z1091⟩,⟨(R (R Z1814 u67 67) u103 103),Z5278,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u49 Z2491 49),Z6180,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3353,(R Z6994 u98 98),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3462,(R Z7204 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨Z1133,Z4414,Z1133,Z1133⟩,⟨Z1835,(R Z5331 u84 84),Z1835,Z1835⟩,⟨(R u49 Z2523 49),Z6220,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3690,(R Z7585 u28 28),(R Z295 u72 72)⟩,⟨Z1304,(R (R Z4757 u8 8) u72 72),Z1304,Z1304⟩,⟨(R Z2051 u56 56),(R Z5486 u103 103),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2770,Z6436,Z2770,Z2770⟩⟩,⟨⟨Z554,Z3878,Z7789,Z554⟩,⟨(R u29 Z1472 29),(R (R Z4831 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2235,Z5801,Z2235,Z2235⟩,⟨Z2953,Z6578,Z2953,Z2953⟩⟩,⟨⟨Z907,Z4139,Z907,Z907⟩,⟨(R u93 Z1595 93),Z5106,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2356 109),Z6068,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6811,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3528,(R Z7345 u28 28),(R u65 Z67 65)⟩,⟨Z1164,Z4488,Z1164,Z1164⟩,⟨(R Z1867 u98 98),(R Z5375 u84 84),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2574 u98 98),Z6270,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R (R (R Z351 u67 67) u72 72) u103 103),Z3737,Z7660,(R (R (R Z351 u67 67) u72 72) u103 103)⟩,⟨Z1347,(R (R Z4775 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u109 Z2121 109),Z5557,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2805,Z6472,Z2805,Z2805⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z3983 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2254 60),Z5960,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z2994 u124 124),Z6620,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z959,Z4204,Z959,Z959⟩,⟨(R u80 Z1649 80),Z5159,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2394 45),Z6106,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3263,(R Z6841 u98 98),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3578,Z7505,(R Z164 u8 8)⟩,⟨Z1190,(R Z4589 u103 103),Z1190,Z1190⟩,⟨Z1937,(R Z5411 u84 84),Z1937,Z1937⟩,⟨(R u113 Z2612 113),Z6368,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z465,Z3774,(R Z7698 u28 28),Z465⟩,⟨(R Z1383 u28 28),(R (R (R Z4793 u8 8) u72 72) u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2165,Z5654,Z2165,Z2165⟩,⟨(R u128 (R u120 Z2871 120) 128),(R Z6508 u28 28),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z724,(R (R Z4009 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1509 29),(R (R Z4871 u8 8) u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2297 45),Z5996,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3016,Z6666,Z3016,Z3016⟩⟩,⟨⟨Z1005,(R Z4273 u84 84),Z1005,Z1005⟩,⟨Z1737,(R Z5227 u103 103),Z1737,Z1737⟩,⟨(R (R Z2458 u16 16) u64 64),Z6146,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3321,Z6952,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z244,Z3635,Z7542,Z244⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4644 u103 103),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z1983,Z5445,Z1983,Z1983⟩,⟨(R u113 Z2714 113),Z6404,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3825,(R Z7727 u28 28),(R Z507 u76 76)⟩,⟨Z1406,(R (R Z4813 u8 8) u72 72),Z1406,Z1406⟩,⟨Z2209,(R Z5731 u103 103),Z2209,Z2209⟩,⟨(R u120 Z2889 120),(R Z6542 u98 98),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4027 u8 8) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1557 29),(R (R Z4897 u8 8) u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2323 109),Z6032,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3054 60),Z6723,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z1102,Z4332,Z1102,Z1102⟩,⟨Z1819,(R Z5290 u103 103),Z1819,Z1819⟩,⟨(R u49 Z2505 49),Z6188,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3375,Z7017,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3427,Z7087,(R u1 Z11 1)⟩,⟨Z1112,Z4344,Z1112,Z1112⟩,⟨Z1824,(R Z5315 u84 84),Z1824,Z1824⟩,⟨(R u113 Z2510 113),Z6198,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z265,Z3645,Z7557,Z265⟩,⟨(R u120 Z1242 120),Z4668,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1993,(R Z5456 u103 103),Z1993,Z1993⟩,⟨Z2734,Z6414,Z2734,Z2734⟩⟩,⟨⟨(R u12 Z513 12),Z3859,(R Z7741 u98 98),(R u12 Z513 12)⟩,⟨Z1411,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1411,Z1411⟩,⟨Z2214,Z5759,Z2214,Z2214⟩,⟨(R u113 Z2921 113),(R Z6552 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4032 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),(R Z5075 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2329,Z6046,Z2329,Z2329⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),Z6771,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R Z7242 u28 28),(R u1 Z39 1)⟩,⟨Z1142,Z4435,Z1142,Z1142⟩,⟨Z1850,(R Z5343 u84 84),Z1850,Z1850⟩,⟨(R u49 Z2528 49),Z6240,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z3707,Z7625,Z300⟩,⟨(R Z1330 u28 28),(R (R Z4762 u8 8) u72 72),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u120 Z2070 120),(R Z5524 u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2775 120),(R Z6450 u28 28),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R (R Z563 u67 67) u76 76),Z3883,Z7825,(R (R Z563 u67 67) u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z4838 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2240,(R Z5837 u103 103),Z2240,Z2240⟩,⟨(R u60 Z2962 60),Z6588,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z929,Z4162,Z929,Z929⟩,⟨(R (R Z1630 u16 16) u64 64),Z5118,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2362 109),Z6078,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3182 u64 64),Z6822,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,Z7370,(R u1 Z91 1)⟩,⟨Z1172,Z4546,Z1172,Z1172⟩,⟨(R u45 Z1873 45),(R (R Z5382 u84 84) u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2579 49),Z6282,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3758,Z7671,(R u1 Z415 1)⟩,⟨Z1354,(R (R Z4782 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2147,Z5571,Z2147,Z2147⟩,⟨(R u120 Z2817 120),Z6482,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z3992 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),(R (R Z4858 u8 8) u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u12 Z2260 12),Z5974,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2999,Z6636,Z2999,Z2999⟩⟩,⟨⟨(R (R Z985 u67 67) u84 84),Z4220,(R (R Z985 u67 67) u84 84),(R (R Z985 u67 67) u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5171 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2409 109),Z6122,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 (R u120 Z3299 120) 128),Z6856,(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z3596,(R Z7514 u28 28),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1197,Z4596,Z1197,Z1197⟩,⟨Z1954,Z5422,Z1954,Z1954⟩,⟨(R u113 Z2617 113),Z6378,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3800,(R Z7706 u28 28),(R u12 Z475 12)⟩,⟨Z1390,(R (R Z4800 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2185,Z5679,Z2185,Z2185⟩,⟨(R u120 Z2876 120),(R Z6518 u28 28),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4015 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1531 93),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2312 45),Z6006,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3041,Z6680,Z3041,Z3041⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4293 u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1786,Z5245,Z1786,Z1786⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6156,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3333,Z6975,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,(R Z7120 u28 28),(R u65 Z22 65)⟩,⟨Z1117,Z4368,Z1117,Z1117⟩,⟨Z1828,(R (R Z5319 u84 84) u103 103),Z1828,Z1828⟩,⟨(R u113 Z2514 113),Z6206,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z282,Z3665,Z7571,Z282⟩,⟨Z1278,Z4730,Z1278,Z1278⟩,⟨Z1999,Z5466,Z1999,Z1999⟩,⟨Z2754,Z6422,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z521 12),Z3864,(R Z7748 u98 98),(R u12 Z521 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z4824 u8 8) u72 72),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2222,(R Z5767 u103 103),Z2222,Z2222⟩,⟨(R u113 Z2934 113),(R Z6560 u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4046 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5081 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2333 45),Z6054,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6798,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,Z7308,(R u1 Z43 1)⟩,⟨Z1146,Z4443,Z1146,Z1146⟩,⟨Z1854,(R Z5354 u84 84),Z1854,Z1854⟩,⟨(R u49 Z2532 49),(R Z6252 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z322 u8 8),Z3716,(R Z7638 u28 28),(R Z322 u8 8)⟩,⟨Z1337,(R (R (R Z4768 u8 8) u72 72) u84 84),Z1337,Z1337⟩,⟨(R u45 Z2084 45),Z5540,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2780,Z6458,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z574 12),(R Z3910 u84 84),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1486 93),(R (R Z4842 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2245 60),Z5899,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2979,Z6604,Z2979,Z2979⟩⟩,⟨⟨(R Z933 u84 84),Z4184,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u128 Z1639 128),Z5129,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨Z2381,Z6086,Z2381,Z2381⟩,⟨Z3209,(R Z6830 u28 28),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3559,Z7493,(R u1 Z101 1)⟩,⟨Z1178,Z4555,Z1178,Z1178⟩,⟨(R u109 Z1917 109),(R Z5389 u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2589 49),Z6354,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3763,(R (R Z7688 u28 28) u98 98),(R u65 Z446 65)⟩,⟨Z1358,(R (R (R Z4786 u8 8) u72 72) u84 84),Z1358,Z1358⟩,⟨Z2154,Z5608,Z2154,Z2154⟩,⟨Z2828,(R (R Z6494 u28 28) u98 98),Z2828,Z2828⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z3999 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z4862 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2270,Z5982,Z2270,Z2270⟩,⟨(R u60 Z3004 60),Z6648,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z992,Z4248,Z992,Z992⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5209,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2421 109),(R Z6130 u98 98),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3306 128),Z6863,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3616,(R Z7518 u28 28),(R u1 Z207 1)⟩,⟨Z1201,Z4618,Z1201,Z1201⟩,⟨(R Z1971 u98 98),Z5429,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u120 Z2660 120),Z6386,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z492,Z3816,(R Z7712 u28 28),Z492⟩,⟨Z1394,(R (R Z4804 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2189,(R Z5717 u103 103),Z2189,Z2189⟩,⟨(R u128 (R u120 Z2880 120) 128),(R Z6533 u98 98),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z767,(R (R (R Z4019 u8 8) u72 72) u103 103),Z767,Z767⟩,⟨(R u93 Z1535 93),(R (R Z4884 u8 8) u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2316 109),Z6014,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3045,Z6684,Z3045,Z3045⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4310 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1799,(R Z5260 u103 103),Z1799,Z1799⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6170,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3341,(R Z6985 u28 28),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3456,(R Z7177 u28 28),(R u65 Z30 65)⟩,⟨Z1127,(R Z4392 u103 103),Z1127,Z1127⟩,⟨Z1832,(R Z5326 u84 84),Z1832,Z1832⟩,⟨(R u113 Z2519 113),Z6214,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z292,Z3680,(R Z7581 u28 28),Z292⟩,⟨(R u93 Z1292 93),(R (R Z4754 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2032,Z5475,Z2032,Z2032⟩,⟨(R u120 Z2763 120),Z6430,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z538,Z3874,Z7770,Z538⟩,⟨(R u29 Z1468 29),(R (R Z4828 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2229,(R Z5794 u103 103),Z2229,Z2229⟩,⟨(R u60 Z2947 60),Z6572,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z883,Z4132,Z883,Z883⟩,⟨(R u93 Z1592 93),Z5089,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2337 45),(R Z6062 u98 98),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6807 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,Z7336,(R u65 Z63 65)⟩,⟨Z1155,Z4462,Z1155,Z1155⟩,⟨Z1864,(R Z5364 u84 84),Z1864,Z1864⟩,⟨(R u113 Z2553 113),Z6262,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z347 u67 67) u72 72),Z3724,(R Z7648 u98 98),(R (R Z347 u67 67) u72 72)⟩,⟨Z1344,(R (R Z4772 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u109 Z2110 109),(R Z5551 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2802,Z6466,Z2802,Z2802⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z3979 u8 8) u72 72),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1490 93),(R (R Z4848 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2250 60),Z5954,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2991,Z6612,Z2991,Z2991⟩⟩,⟨⟨Z953,Z4196,Z953,Z953⟩,⟨(R u128 Z1645 128),Z5147,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u45 Z2385 45),Z6094,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3234 u64 64),(R Z6837 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3566,(R Z7502 u98 98),Z141⟩,⟨Z1184,Z4564,Z1184,Z1184⟩,⟨Z1934,(R Z5402 u84 84),Z1934,Z1934⟩,⟨(R u113 Z2603 113),(R Z6362 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3769,(R (R Z7692 u28 28) u98 98),(R u12 Z460 12)⟩,⟨Z1380,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1380,Z1380⟩,⟨Z2159,Z5623,Z2159,Z2159⟩,⟨(R u128 (R u120 Z2868 120) 128),(R Z6502 u28 28),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4006 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1506 29),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5990 u98 98),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z3009 60),Z6660,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z999,(R Z4258 u84 84),Z999,Z999⟩,⟨Z1734,Z5216,Z1734,Z1734⟩,⟨Z2440,Z6138,Z2440,Z2440⟩,⟨Z3318,(R Z6948 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3620,Z7539,(R u65 Z232 65)⟩,⟨Z1212,(R Z4624 u103 103),Z1212,Z1212⟩,⟨(R Z1975 u98 98),Z5436,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u49 Z2693 49),Z6394,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z504,Z3821,(R Z7719 u28 28),Z504⟩,⟨Z1401,(R (R Z4808 u8 8) u72 72),Z1401,Z1401⟩,⟨Z2203,Z5724,Z2203,Z2203⟩,⟨(R u128 (R u120 Z2884 120) 128),(R Z6538 u98 98),(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4024 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1554 29),(R (R Z4892 u8 8) u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2320 109),Z6022,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3049 u124 124),Z6696,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z1095,Z4318,Z1095,Z1095⟩,⟨(R Z1815 u67 67),Z5283,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u49 Z2495 49),Z6182,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3357,Z7004,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3463,Z7207,Z35⟩,⟨Z1134,Z4416,Z1134,Z1134⟩,⟨Z1836,(R (R Z5332 u84 84) u103 103),Z1836,Z1836⟩,⟨(R u49 Z2524 49),Z6222,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3691,(R Z7586 u28 28),(R Z296 u72 72)⟩,⟨Z1307,(R (R Z4758 u8 8) u72 72),Z1307,Z1307⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5487 u103 103),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u120 Z2771 120),Z6438,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z557,Z3879,Z7797,Z557⟩,⟨(R u29 Z1473 29),(R (R Z4832 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2236,Z5805,Z2236,Z2236⟩,⟨Z2956,Z6580,Z2956,Z2956⟩⟩,⟨⟨Z908,Z4143,Z908,Z908⟩,⟨Z1606,(R Z5107 u103 103),Z1606,Z1606⟩,⟨(R u109 Z2357 109),Z6070,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3158,Z6815,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3531,(R Z7346 u28 28),(R u65 Z69 65)⟩,⟨Z1165,Z4506,Z1165,Z1165⟩,⟨(R Z1868 u98 98),(R Z5376 u84 84),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2575,Z6272,Z2575,Z2575⟩⟩,⟨⟨(R (R Z352 u67 67) u103 103),Z3738,Z7661,(R (R Z352 u67 67) u103 103)⟩,⟨Z1348,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1348,Z1348⟩,⟨(R u109 Z2122 109),Z5558,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2807,Z6474,Z2807,Z2807⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z3984 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),(R (R Z4852 u8 8) u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u12 Z2255 12),Z5962,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2995 u124 124),Z6624,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z960,Z4206,Z960,Z960⟩,⟨(R u128 Z1650 128),Z5163,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u45 Z2395 45),Z6114,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 (R u120 Z3292 120) 128),(R Z6842 u98 98),(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z3589,Z7506,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1193,(R Z4591 u103 103),Z1193,Z1193⟩,⟨Z1940,(R Z5417 u84 84),Z1940,Z1940⟩,⟨(R u113 Z2613 113),Z6370,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z466,Z3793,(R Z7699 u28 28),Z466⟩,⟨(R Z1384 u28 28),(R (R (R Z4794 u8 8) u72 72) u84 84),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2174,(R Z5655 u103 103),Z2174,Z2174⟩,⟨(R u120 Z2872 120),(R Z6510 u28 28),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4010 u8 8) u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z4874 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2298 45),Z5998,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3018,Z6668,Z3018,Z3018⟩⟩,⟨⟨Z1008,(R Z4276 u84 84),Z1008,Z1008⟩,⟨Z1765,Z5233,Z1765,Z1765⟩,⟨(R (R Z2459 u16 16) u64 64),Z6148,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3325,Z6955,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z247,Z3639,Z7543,Z247⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4647 u103 103),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z1984,(R Z5446 u103 103),Z1984,Z1984⟩,⟨(R u113 Z2719 113),(R Z6406 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3830,(R Z7730 u28 28),(R Z508 u76 76)⟩,⟨Z1407,(R (R Z4814 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2210,Z5736,Z2210,Z2210⟩,⟨Z2893,(R Z6544 u98 98),Z2893,Z2893⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4028 u8 8) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1564 29),(R (R Z4903 u8 8) u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2324 109),Z6034,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3055 60),Z6740,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z1105,Z4334,Z1105,Z1105⟩,⟨Z1820,(R Z5291 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2506 113),(R Z6190 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3382,Z7027,Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39236 ok39236)
