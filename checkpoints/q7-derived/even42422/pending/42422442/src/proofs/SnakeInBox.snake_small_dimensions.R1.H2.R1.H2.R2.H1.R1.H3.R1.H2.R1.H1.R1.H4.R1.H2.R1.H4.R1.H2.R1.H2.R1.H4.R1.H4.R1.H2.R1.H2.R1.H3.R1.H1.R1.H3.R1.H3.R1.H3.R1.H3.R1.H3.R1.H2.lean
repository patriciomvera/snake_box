import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s35051 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 57349) (lf 57349)) (node (lf 3020251147) (lf 7527136360068471586846) (lf 3020251147) (lf 3020251147)) (node (lf 8412670172896167502018) (lf 138002669273124) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101272273) (lf 1071971071664439334) (lf 15101272273) (lf 15101272273))) (node (node (lf 598025) (lf 3539279) (lf 598025) (lf 598025)) (node (lf 8781505959783715651750) (lf 138550008840236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679437) (lf 1108015258960576620) (lf 1679437) (lf 1679437)) (node (lf 7584161893) (lf 1107999870696734788) (lf 7584161893) (lf 7584161893))) (node (node (lf 12147925139) (lf 963859941058854942) (lf 12147925139) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 12214452278) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771155) (lf 936845488911941644) (lf 134704738771155) (lf 134704738771155)) (lf 1080995317913796782)) (node (node (lf 319523) (lf 13422362659) (lf 319523) (lf 319523)) (node (lf 8389107765) (lf 138553498501216) (lf 8389107765) (lf 8389107765)) (node (lf 123709622493385) (lf 936838892378947604) (lf 123709622493385) (lf 123709622493385)) (lf 7986896983))) (node (node (node (lf 1597587) (lf 3211559) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 116558836432926) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486466154191170060422) (lf 101166881923120) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925283) (lf 936857585955946544) (lf 1925283) (lf 1925283))) (node (node (lf 3020005381) (lf 3473761) (lf 3020005381) (lf 3020005381)) (node (lf 11879702701) (lf 105564793733166) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323533) (lf 936831194992132104) (lf 130306155323533) (lf 130306155323533)) (node (lf 15772246187) (lf 1108004269548552280) (lf 15772246187) (lf 15772246187))) (node (node (lf 47832447049751) (lf 1080958479508570156) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 12885540928) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 9076861010750892507148) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507192107217)) (node (node (lf 15369281669) (lf 1335374) (lf 15369281669) (lf 15369281669)) (node (lf 4228309039) (lf 1130493675819008012) (lf 4228309039) (lf 4228309039)) (node (lf 1827027) (lf 936845489583030294) (lf 1827027) (lf 1827027)) (lf 7986815065))) (node (node (node (lf 10000375941) (lf 3408183) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 7084360466799689891884) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125765) (lf 138004548485228) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241477) (lf 891820490707484740) (lf 15638241477) (lf 15638241477))) (node (node (lf 5301854223) (lf 3211631) (lf 5301854223) (lf 5301854223)) (node (lf 16308936883) (lf 9298122879135705120814) (lf 16308936883) (lf 16308936883)) (node (lf 132505178579145) (lf 7305793433487435923464) (lf 132505178579145) (lf 132505178579145)) (lf 139104396091627)) (node (node (lf 5972877333) (lf 1135002774548742190) (lf 5972877333) (lf 5972877333)) (node (lf 106115288719541) (lf 138551887888456) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415255) (lf 7969741115451901263886) (lf 135804250415255) (lf 135804250415255)) (lf 7986896947)) (node (node (lf 100617059360903) (lf 16107462768) (lf 100617059360903) (lf 100617059360903)) (node (lf 175926223011888) (lf 101164599435278) (lf 175926223011888) (lf 175926223011888)) (node (lf 16980386013) (lf 828759099465662500) (lf 16980386013) (lf 16980386013)) (lf 16980549869))) (node (node (node (lf 4765048839) (lf 3195205) (lf 4765048839) (lf 4765048839)) (node (lf 91277957880799342247591950) (lf 112161729380396) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 119311039013001) (lf 1130534361642156102) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798663) (lf 1062968271664152664) (lf 7986798663) (lf 7986798663))) (node (node (lf 149536802717708) (lf 3391869) (lf 149536802717708) (lf 149536802717708)) (node (lf 99517816152213) (lf 1008905279020580916) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 9076770936559321677832) (lf 14430134419) (lf 14430134419)) (lf 9298240007368016167116)) (node (node (lf 10551816850382935736334) (lf 12214255651) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564861) (lf 1135024762163740750) (lf 1564861) (lf 1564861)) (node (lf 5973401685) (lf 7969885230639977381902) (lf 5973401685) (lf 5973401685)) (lf 7852433461)) (node (node (lf 15637815461) (lf 7527055295275178770462) (lf 15637815461) (lf 15637815461)) (node (lf 1728707) (lf 1130531059751780372) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 1071971071530221604) (lf 14967038111) (lf 14967038111)) (lf 3227907)))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 109961766567966) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 1130538757407031332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 882806693846089776) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3539285) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 9297969756748374245422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124496039062568972) (lf 828739306377019400) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175145191) (lf 1044949476047650886) (lf 16175145191) (lf 16175145191))) (node (node (lf 14295408773) (lf 10940039198) (lf 14295408773) (lf 14295408773)) (node (lf 65425170161703) (lf 117659958689846) (lf 65425170161703) (lf 65425170161703)) (node (lf 134705007239381) (lf 114361558466572) (lf 134705007239381) (lf 134705007239381)) (lf 131407344877742)) (node (node (lf 1466531) (lf 112163272900684) (lf 1466531) (lf 1466531)) (node (lf 1581245) (lf 1130485978969063432) (lf 1581245) (lf 1581245)) (node (lf 123159866671304) (lf 7969786154746709934100) (lf 123159866671304) (lf 123159866671304)) (lf 7986667575))) (node (node (node (lf 1409359877) (lf 3391789) (lf 1409359877) (lf 1409359877)) (node (lf 90673421184014633310388236) (lf 8855446048566051340318) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259987013) (lf 138002669371440) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 972891880533196848) (lf 1876069) (lf 1876069))) (node (node (lf 13758472331) (lf 3162467) (lf 13758472331) (lf 13758472331)) (node (lf 16174686383) (lf 9298077843139431333934) (lf 16174686383) (lf 16174686383)) (node (lf 8707854109071898132676) (lf 936839991085285384) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478765) (lf 1108013065641574504) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118209782145171) (lf 11543085091) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968418983) (lf 117660629778496) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106488855) (lf 8781316789903305113614) (lf 48934106488855) (lf 48934106488855)) (lf 16175194289)) (node (node (lf 1368103) (lf 1135023665269669972) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 1130512367516958732) (lf 12953575599) (lf 12953575599)) (node (lf 2056403) (lf 114361558548502) (lf 2056403) (lf 2056403)) (lf 206715971502168))) (node (node (node (lf 13221666949) (lf 3391803) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 9297969755648862617644) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035271) (lf 1130512371275055172) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 114362498351174) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911367) (lf 3408241) (lf 96217938911367) (lf 96217938911367)) (node (lf 8929043885775664726162) (lf 131953073193006) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131955422757064) (lf 936857583271591944) (lf 131955422757064) (lf 131955422757064)) (lf 139104127639725)) (node (node (lf 153937533648916) (lf 13087653934) (lf 153937533648916) (lf 153937533648916)) (node (lf 105565532897460) (lf 8855392030659290234956) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804653068487) (lf 8560081961807954444302) (lf 135804653068487) (lf 135804653068487)) (lf 16577880275)) (node (node (lf 8486322024707295297670) (lf 16912449603) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581245) (lf 1130512367651176462) (lf 1581245) (lf 1581245)) (node (lf 1810645) (lf 7969786163542802956324) (lf 1810645) (lf 1810645)) (lf 16980517057))) (node (node (node (lf 13355786375) (lf 3162439) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221931) (lf 1135001672419491884) (lf 131403519221931) (lf 131403519221931)) (node (lf 7969930299079227113608) (lf 138004280246376) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 1062977067757174888) (lf 16577798375) (lf 16577798375))) (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 117659824472116) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135158341) (lf 7969633027961332547596) (lf 64327135158341) (lf 64327135158341)) (lf 9298226494919463764140)) (node (node (lf 86441664369572064459407374) (lf 1080969474624847936) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564851) (lf 16912449614) (lf 1564851) (lf 1564851)) (node (lf 729175) (lf 1071971070053826574) (lf 729175) (lf 729175)) (lf 134706483601589)) (node (node (lf 12416589961) (lf 8855220868584682405918) (lf 12416589961) (lf 12416589961)) (node (lf 97926090784102505085681668) (lf 101165137092630) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457348696) (lf 9076770951952484466724) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 1138823) (lf 1138823)) (node (lf 15771984011) (lf 112160789856286) (lf 15771984011) (lf 15771984011)) (node (lf 98531217821732469624815622) (lf 1130512369261789222) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 1044936280431722544) (lf 1876163) (lf 1876163))) (node (node (lf 13624254603) (lf 3359067) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 8264961095818015064110) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306155323595) (lf 936826796945555464) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145161) (lf 1107999870830952518) (lf 16175145161) (lf 16175145161))) (node (node (lf 1237015) (lf 878297596391964716) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 131953610063926) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 134704738771093) (lf 7969885229540465754124) (lf 134704738771093) (lf 134704738771093)) (lf 62129856913457)) (node (node (lf 10773348923200854310916) (lf 13690830915) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16980091061) (lf 1130511267736879112) (lf 16980091061) (lf 16980091061)) (node (lf 761883) (lf 936856484565254164) (lf 761883) (lf 761883)) (lf 135805928259798))) (node (node (node (lf 4630618117) (lf 3506479) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 138549069316126) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259986953) (lf 1130534360165761072) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 1098992670099800112) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835717) (lf 3178857) (lf 112711552835717) (lf 112711552835717)) (node (lf 132504104607917) (lf 1008901980485697582) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854107422429315212) (lf 7969786148149640167432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930605) (lf 9076843038133824847960) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118209782145159) (lf 864786796906020910) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802505322647) (lf 112163608428616) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215151126) (lf 936831195394785294) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16175177937)) (node (node (lf 10847144912192639614982) (lf 14228676692) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819226783) (lf 1130533258238197772) (lf 12819226783) (lf 12819226783)) (node (lf 6510321749) (lf 936856484699471894) (lf 6510321749) (lf 6510321749)) (lf 2056435))) (node (node (node (lf 1543577607) (lf 3375425) (lf 1543577607) (lf 1543577607)) (node (lf 26941189349415) (lf 864785691690139692) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595147913) (lf 1130533261996294212) (lf 128106595147913) (lf 128106595147913)) (node (lf 9003074085041038983332) (lf 1107994372333289542) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95668115988618) (lf 3277175) (lf 95668115988618) (lf 95668115988618)) (node (lf 11363464594523139899412) (lf 7822284277342989189172) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1728595) (lf 1044949471886901256) (lf 1728595) (lf 1728595)) (lf 132507057823917)) (node (node (lf 221195) (lf 954862087988478004) (lf 221195) (lf 221195)) (node (lf 499739) (lf 8855446073854818779212) (lf 499739) (lf 499739)) (node (lf 8191327264458147414166) (lf 114361558482958) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2007157)) (node (node (lf 15637733541) (lf 7084324430306089467934) (lf 15637733541) (lf 15637733541)) (node (lf 1581233) (lf 1130533258372415502) (lf 1581233) (lf 1581233)) (node (lf 1826911) (lf 9002803831672416895012) (lf 1826911) (lf 1826911)) (lf 16913400000))) (node (node (node (lf 11208417415) (lf 3457353) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 9298113870836938735660) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443753096) (lf 138005219770486) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 1108019661100728436) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013723795) (lf 878296495940796446) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 138550545711156) (lf 134702591025301) (lf 134702591025301)) (node (lf 51132995510293) (lf 936831195260567564) (lf 51132995510293) (lf 51132995510293)) (lf 62129856929839)) (node (node (lf 12819095695) (lf 12885450816) (lf 12819095695) (lf 12819095695)) (node (lf 2056371) (lf 123159530176596) (lf 2056371) (lf 2056371)) (node (lf 729173) (lf 9003056021156922195982) (lf 729173) (lf 729173)) (lf 134705544077493)) (node (node (lf 828759099600830600) (lf 7896017198347805163550) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 117111747322053) (lf 1130531059885998102) (lf 117111747322053) (lf 117111747322053)) (node (lf 193520556802136) (lf 7969786164642314584102) (lf 193520556802136) (lf 193520556802136)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 1080950779504345118) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023044231) (lf 1130534359494672422) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892547) (lf 1107986675215024176) (lf 1892547) (lf 1892547))) (node (node (lf 909820592747806859) (lf 3318163) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 4362477613) (lf 864786791201767470) (lf 4362477613) (lf 4362477613)) (node (lf 130305886871693) (lf 828743704423596040) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 1044953874765250648) (lf 15906726091) (lf 15906726091))) (node (node (lf 3691241495) (lf 918841537910636588) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669491) (lf 8265060184905422045248) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406084) (lf 1062963870664851468) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1657386792662138928)) (node (node (lf 11611185285) (lf 123158389325902) (lf 11611185285) (lf 11611185285)) (node (lf 1564735) (lf 1130531058946473992) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 9076861015148939018260) (lf 1827037) (lf 1827037)) (lf 135805122822326))) (node (node (node (lf 9463472261) (lf 3391797) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 8264925065921484406828) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333745161) (lf 138001998348358) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564517) (lf 8781623053369664536624) (lf 7852564517) (lf 7852564517))) (node (node (lf 2080497675) (lf 3178861) (lf 2080497675) (lf 2080497675)) (node (lf 3691421747) (lf 8855392014166615818286) (lf 3691421747) (lf 3691421747)) (node (lf 12322920488879339945998) (lf 972878683709308936) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68726792233005) (lf 9076897092324469669996) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963870385950048390) (lf 107214061289518) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 8265105225299742343240) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653084887) (lf 936838891976294414) (lf 135804653084887) (lf 135804653084887)) (lf 16175145137)) (node (node (lf 15503581351) (lf 15033172035) (lf 15503581351) (lf 15503581351)) (node (lf 1441187619047702576) (lf 1130493675953225742) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8389369941) (lf 9076770944255903072278) (lf 8389369941) (lf 8389369941)) (lf 14020088513050675347516))) (node (node (node (lf 2617368583) (lf 3506497) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060943) (lf 7896107278036934131756) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668906181) (lf 138002669551686) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 130855843856494) (lf 7047274567) (lf 7047274567))) (node (node (lf 3288457225) (lf 3539321) (lf 3288457225) (lf 3288457225)) (node (lf 11363716799950764670996) (lf 8265042163909842763828) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 14430150867) (lf 1107999866670202888) (lf 14430150867) (lf 14430150867)) (lf 139104127590605)) (node (node (lf 1548429) (lf 12080144436) (lf 1548429) (lf 1548429)) (node (lf 516123) (lf 138552156323916) (lf 516123) (lf 516123)) (node (lf 9076798001593970114710) (lf 1098979473678565390) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 64329148440629)) (node (node (lf 15637880999) (lf 9297933719155262193694) (lf 15637880999) (lf 15637880999)) (node (lf 680003) (lf 1130494775867523092) (lf 680003) (lf 680003)) (node (lf 6376054863) (lf 936857585150640164) (lf 6376054863) (lf 6376054863)) (lf 138554573062336))) (node (node (node (lf 1122313) (lf 3359055) (lf 1122313) (lf 1122313)) (node (lf 131404458746023) (lf 8855446056262632734764) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772262603) (lf 1130533264412213352) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 972891881875374148) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 864780749256523806) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 109963377180726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 9002749775282748817420) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13503521126143666995246)) (node (node (lf 1843359) (lf 954873085252239432) (lf 1843359) (lf 1843359)) (node (lf 4362575925) (lf 131955757547606) (lf 4362575925) (lf 4362575925)) (node (lf 729161) (lf 6493929535256949604372) (lf 729161) (lf 729161)) (lf 1103514964915290292)) (node (node (lf 1044936280432230536) (lf 7084369466302363254814) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 117111478853765) (lf 1130500274499485732) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843423) (lf 936856485773213734) (lf 1843423) (lf 1843423)) (lf 3408145))))) (node (node (node (node (node (lf 90119) (lf 3408153) (lf 90119) (lf 90119)) (node (lf 7181017131) (lf 864777995108745246) (lf 7181017131) (lf 7181017131)) (node (lf 7822338331541218279556) (lf 1130533259848810532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101272273) (lf 1098992669428711462) (lf 15101272273) (lf 15101272273))) (node (node (lf 13490004103) (lf 3162451) (lf 13490004103) (lf 13490004103)) (node (lf 8781442908838841073806) (lf 6715425586424339398702) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551661581) (lf 1130538762238869612) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584161865) (lf 8560262135479863541828) (lf 7584161865) (lf 7584161865))) (node (node (lf 14295408787) (lf 1008913529518686238) (lf 14295408787) (lf 14295408787)) (node (lf 9002857885867424645268) (lf 116560447045686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 7969786150348663422988) (lf 134704470319301) (lf 134704470319301)) (lf 1080995317913796782)) (node (node (lf 1351843) (lf 13423108168) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 138554572243056) (lf 8389107757) (lf 8389107757)) (node (lf 1008925627905638600) (lf 8560027921910960783380) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 7986896951))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 8265105202209998159902) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575395639430) (lf 138001058758704) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 7969885249331675054128) (lf 1990851) (lf 1990851))) (node (node (lf 5167751181) (lf 3490145) (lf 5167751181) (lf 5167751181)) (node (lf 106114751783085) (lf 109962840309806) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306960629957) (lf 7969669054559328321544) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 1062977069367787624) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84023517546408279781031942) (lf 1080971124496269356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 8265096213702441074752) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834291348) (lf 6493920524759159963662) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16175194345)) (node (node (lf 99517413499013) (lf 639043) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309023) (lf 1130494775330652172) (lf 4228309023) (lf 4228309023)) (node (lf 1827019) (lf 7969786155846221561878) (lf 1827019) (lf 1827019)) (lf 7852597337))) (node (node (node (lf 11074117765) (lf 3424567) (lf 11074117765) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 810742496161595436) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147973) (lf 138004682702958) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 114362364133444) (lf 15638241445) (lf 15638241445))) (node (node (lf 5301985295) (lf 3244399) (lf 5301985295) (lf 5301985295)) (node (lf 12282388627) (lf 117659421818926) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353741) (lf 936856483759947784) (lf 132506252353741) (lf 132506252353741)) (lf 132507057873101)) (node (node (lf 5972877321) (lf 11677319203) (lf 5972877321) (lf 5972877321)) (node (lf 12416639157) (lf 1008918473160114252) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 828759097989267470) (lf 135804116164807) (lf 135804116164807)) (lf 16577896691)) (node (node (lf 127005875364007) (lf 16107044931) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575601) (lf 101164600221710) (lf 12953575601) (lf 12953575601)) (node (lf 1843421) (lf 7231916400593078714404) (lf 1843421) (lf 1843421)) (lf 16980484317))) (node (node (node (lf 9597689991) (lf 3260741) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 954857684640317484) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035209) (lf 1130537660177088582) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798631) (lf 1071975470918910040) (lf 7986798631) (lf 7986798631))) (node (node (lf 149536802717704) (lf 3416479) (lf 149536802717704) (lf 149536802717704)) (node (lf 134702322573477) (lf 12080234548) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309182611) (lf 9076861008551869251592) (lf 16309182611) (lf 16309182611)) (lf 9298240007368016167084)) (node (node (lf 10551960965571011592206) (lf 12215148598) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548467) (lf 14362001486) (lf 1548467) (lf 1548467)) (node (lf 6510288983) (lf 8781541969884674048014) (lf 6510288983) (lf 6510288983)) (lf 68727329169461)) (node (node (lf 12416491657) (lf 7822203200455068467230) (lf 12416491657) (lf 12416491657)) (node (lf 1613893) (lf 1130538756333289492) (lf 1613893) (lf 1613893)) (node (lf 123160269340830) (lf 1098992669294493732) (lf 123160269340830) (lf 123160269340830)) (lf 3293443)))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 918821190637289502) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 1130500274633703462) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 891813893100847152) (lf 1892581) (lf 1892581))) (node (node (lf 80396297311661228071944203) (lf 3359063) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1450033) (lf 98967723868206) (lf 1450033) (lf 1450033)) (node (lf 12249124504285601153036) (lf 936825697433911304) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15638257865) (lf 1062963874557165638) (lf 15638257865) (lf 15638257865))) (node (node (lf 14295670933) (lf 10603749406) (lf 14295670933) (lf 14295670933)) (node (lf 65424633159703) (lf 8855446061760190873654) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510599237781) (lf 972878683977744396) (lf 121510599237781) (lf 121510599237781)) (lf 1974385)) (node (node (lf 1351717) (lf 1080976073842098252) (lf 1351717) (lf 1351717)) (node (lf 16980123837) (lf 1130494775062216712) (lf 16980123837) (lf 16980123837)) (node (lf 778333) (lf 114361558532116) (lf 778333) (lf 778333)) (lf 13798700558169410289718))) (node (node (node (lf 2483101701) (lf 3457325) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307651596) (lf 9298167906335885885470) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 40136939708425) (lf 1130522265537675312) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 1044949474571255856) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552835723) (lf 3195235) (lf 112711552835723) (lf 112711552835723)) (node (lf 132504104607919) (lf 112161863598126) (lf 132504104607919) (lf 132504104607919)) (node (lf 8117504253868195217548) (lf 7969741112153366380552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 59930564993069) (lf 1071986467645800556) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 100615985488007) (lf 11544059948) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418967) (lf 123158187999296) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254295) (lf 9002677718788222386190) (lf 65426915254295) (lf 65426915254295)) (lf 132507191877809)) (node (node (lf 10846928735012479320070) (lf 1135023667417153620) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575583) (lf 138002669076492) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 972878684648833046) (lf 2056395) (lf 2056395)) (lf 2056315))) (node (node (node (lf 13221798021) (lf 3440955) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 98967589650476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 138002669535300) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 972886383511928902) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206178758790) (lf 3457393) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482805) (lf 138550143057966) (lf 1482805) (lf 1482805)) (node (lf 131956429430988) (lf 7969885227341442498568) (lf 131956429430988) (lf 131956429430988)) (lf 130307900154029)) (node (node (lf 153937533648904) (lf 864790095440904244) (lf 153937533648904) (lf 153937533648904)) (node (lf 516157) (lf 9298113888429124780108) (lf 516157) (lf 516157)) (node (lf 122609976533143) (lf 8781442890692871716878) (lf 122609976533143) (lf 122609976533143)) (lf 16577880243)) (node (node (lf 11879637157) (lf 16913031292) (lf 11879637157) (lf 11879637157)) (node (lf 12953526449) (lf 138002669092878) (lf 12953526449) (lf 12953526449)) (node (lf 16980353229) (lf 8560081973902582349860) (lf 16980353229) (lf 16980353229)) (lf 16980385985))) (node (node (node (lf 10134610055) (lf 3211591) (lf 10134610055) (lf 10134610055)) (node (lf 105015240155279) (lf 11543363628) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560226109437932765320) (lf 138004548681836) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 1099005864776204392) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 134702859493557) (lf 9298167918430513791028) (lf 134702859493557) (lf 134702859493557)) (node (lf 46734814781461) (lf 9002650696090946486284) (lf 46734814781461) (lf 46734814781461)) (lf 9298240007367613317292)) (node (node (lf 10671546511) (lf 1135012670153392192) (lf 10671546511) (lf 10671546511)) (node (lf 1564843) (lf 8265105231896812109908) (lf 1564843) (lf 1564843)) (node (lf 6510288981) (lf 1098992667818098702) (lf 6510288981) (lf 6510288981)) (lf 139104664461525)) (node (node (lf 15637881009) (lf 9297942726354516951070) (lf 15637881009) (lf 15637881009)) (node (lf 97926681079912863791333380) (lf 138001058545686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 9076861023945032040484) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 954849988058923038) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127008023060679) (lf 138002669289510) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876131) (lf 1062950678941237296) (lf 1876131) (lf 1876131))) (node (node (lf 11476787339) (lf 3391835) (lf 11476787339) (lf 11476787339)) (node (lf 4362477615) (lf 9297978763947629002798) (lf 4362477615) (lf 4362477615)) (node (lf 114912724082829) (lf 7969633025762309292040) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080992019110461640) (lf 8560262136579375169606) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2080563219) (lf 819749701120606252) (lf 2080563219) (lf 2080563219)) (node (lf 11437512784544503480342) (lf 138550679928886) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 134705007206597) (lf 8781541968785162420236) (lf 134705007206597) (lf 134705007206597)) (lf 62129722695729)) (node (node (lf 10773348927598900822020) (lf 13691805772) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1548461) (lf 1130512367248523272) (lf 1548461) (lf 1548461)) (node (lf 778323) (lf 936857584076898324) (lf 778323) (lf 778323)) (lf 135805928259766))) (node (node (node (lf 2483200005) (lf 3522863) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 7084333445201925619756) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745221) (lf 1130537658700693552) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 1107999869354557488) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758734477) (lf 3211625) (lf 13758734477) (lf 13758734477)) (node (lf 16174817457) (lf 1080959575597367342) (lf 16174817457) (lf 16174817457)) (node (lf 8707854109071898083468) (lf 882806691161735176) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722466349) (lf 9076861052532334362712) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 819742003734659206) (lf 900827139535339566) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135801968320663) (lf 13422411848) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748167) (lf 7969669057857863204878) (lf 119311441748167) (lf 119311441748167)) (lf 16175177905)) (node (node (lf 88859811120685952352403462) (lf 1135024766928781398) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 864796144030826654) (lf 1130534357749841932) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321741) (lf 936857584211116054) (lf 6510321741) (lf 6510321741)) (lf 2056427))) (node (node (node (lf 2617319431) (lf 3408193) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349391) (lf 8265006130714777223212) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311039013061) (lf 1130534361507938372) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892455) (lf 118761215950936) (lf 1892455) (lf 1892455))) (node (node (lf 95668115988614) (lf 3309943) (lf 95668115988614) (lf 95668115988614)) (node (lf 11363716799950764785700) (lf 8265006135112823734324) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 5839167571) (lf 1062963870396416008) (lf 5839167571) (lf 5839167571)) (lf 139104396091597)) (node (node (lf 1220749) (lf 954870335466537012) (lf 1220749) (lf 1220749)) (node (lf 1007677) (lf 9298167931624653324364) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061571222) (lf 972878684111962126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8389566579)) (node (node (lf 12416589991) (lf 774706002561171486) (lf 12416589991) (lf 12416589991)) (node (lf 565315) (lf 1130534357884059662) (lf 565315) (lf 565315)) (node (lf 6510338135) (lf 9076590807967389319204) (lf 6510338135) (lf 6510338135)) (lf 16913268928))) (node (node (node (lf 13355901063) (lf 3391821) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 116559775957036) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663051) (lf 1130533263338471512) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 936857587298123844) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161207443) (lf 783715955963707422) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 8265006136212335362102) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 6493992581253686394892) (lf 64327135043605) (lf 64327135043605)) (lf 62129856897103)) (node (node (lf 14966579343) (lf 13087801408) (lf 14966579343) (lf 14966579343)) (node (lf 2056363) (lf 131955623329876) (lf 2056363) (lf 2056363)) (node (lf 6510288969) (lf 9003074035555431710734) (lf 6510288969) (lf 6510288969)) (lf 1135041812513980628)) (node (node (lf 1044936280432230564) (lf 8264952079822667284510) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125907840344261) (lf 1130534358420930582) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321433) (lf 114361558679590) (lf 15101321433) (lf 15101321433)) (lf 3391755)))) (node (node (node (node (lf 1335435) (lf 3309861) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 1134993975838097438) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575462789314) (lf 1130537658029604902) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892515) (lf 936856486444302384) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 7583703085) (lf 7822284274044454305838) (lf 7583703085) (lf 7583703085)) (node (lf 121510062301381) (lf 936830095480487944) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726059) (lf 1062968273274765400) (lf 15906726059) (lf 15906726059))) (node (node (lf 5838725143) (lf 94568939372588) (lf 5838725143) (lf 5838725143)) (node (lf 105015777091751) (lf 112163071557696) (lf 105015777091751) (lf 105015777091751)) (node (lf 8117540287063797563540) (lf 1071971069919608844) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1657386792527921200)) (node (node (lf 15369347237) (lf 138549404860494) (lf 15369347237) (lf 15369347237)) (node (lf 4362592311) (lf 1130534357481406472) (lf 4362592311) (lf 4362592311)) (node (lf 1810643) (lf 6493992586751244533782) (lf 1810643) (lf 1810643)) (lf 1112522164304265398))) (node (node (node (lf 10000343173) (lf 3424565) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 8855220876281263800364) (lf 130304007577765) (lf 130304007577765)) (node (lf 12101532535098123534344) (lf 16846028984) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 6778560549) (lf 9002983982254581809200) (lf 6778560549) (lf 6778560549))) (node (node (lf 2080497671) (lf 3195245) (lf 2080497671) (lf 2080497671)) (node (lf 7717953587) (lf 9298113871936450363438) (lf 7717953587) (lf 7717953587)) (node (lf 12322920488879339913230) (lf 1044936277747367944) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 110016824881924623630630988)) (node (node (lf 963870386419851398) (lf 954870335063883822) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076626847213796245654) (lf 117661166649416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881943) (lf 8781388847497343172622) (lf 122610110881943) (lf 122610110881943)) (lf 16174948529)) (node (node (lf 12282290311) (lf 15033983072) (lf 12282290311) (lf 12282290311)) (node (lf 175926223028284) (lf 1130494775464869902) (lf 175926223028284) (lf 175926223028284)) (node (lf 8389369933) (lf 9076861016248450646038) (lf 8389369933) (lf 8389369933)) (lf 14020088513050675216444))) (node (node (node (lf 4764852231) (lf 3522881) (lf 4764852231) (lf 4764852231)) (node (lf 25841409253391) (lf 109962706092076) (lf 25841409253391) (lf 25841409253391)) (node (lf 119310502109321) (lf 1130522267014070342) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 134154378739828) (lf 7047274535) (lf 7047274535))) (node (node (lf 3288440841) (lf 3187075) (lf 3288440841) (lf 3288440841)) (node (lf 101716973740197) (lf 109963242962996) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309199059) (lf 8560262102494514708488) (lf 16309199059) (lf 16309199059)) (lf 139104127590573)) (node (node (lf 1810573) (lf 13087703092) (lf 1810573) (lf 1810573)) (node (lf 1007679) (lf 1080980466318344270) (lf 1007679) (lf 1007679)) (node (lf 1777753) (lf 1107986672933322766) (lf 1777753) (lf 1777753)) (lf 8389566549)) (node (node (lf 15637733513) (lf 94568603549726) (lf 15637733513) (lf 15637733513)) (node (lf 1614019) (lf 1130500273425743892) (lf 1614019) (lf 1614019)) (node (lf 6376054815) (lf 972891879727890468) (lf 6376054815) (lf 6376054815)) (lf 3162371))) (node (node (node (lf 73735) (lf 3408207) (lf 73735) (lf 73735)) (node (lf 131403384938639) (lf 9298167914032467279916) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 1130534364192292972) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 1044949475913433156) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3556941843) (lf 900827138461597726) (lf 3556941843) (lf 3556941843)) (node (lf 9002857885867424759972) (lf 8265060179407863906358) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974708232082422267924) (lf 6494001588452941152268) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 132507192090799)) (node (node (lf 1843393) (lf 963880282359513160) (lf 1843393) (lf 1843393)) (node (lf 4362575917) (lf 138552827412566) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509781) (lf 828744804740546580) (lf 123709622509781) (lf 123709622509781)) (lf 9298262528114529304756)) (node (node (lf 1044936280432214152) (lf 8264961087021922041886) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 125907571875973) (lf 138001058660388) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101305049) (lf 936857585284857894) (lf 15101305049) (lf 15101305049)) (lf 3457297))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7181033515) (lf 9298023791147809767454) (lf 7181033515) (lf 7181033515)) (node (lf 8412634141899923931268) (lf 1130534359360454692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843417) (lf 8781623047872106397734) (lf 1843417) (lf 1843417))) (node (node (lf 13490004101) (lf 3391829) (lf 13490004101) (lf 13490004101)) (node (lf 8781505959783715651726) (lf 7896017207143898185774) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12249124504285601153092) (lf 1130537662861443182) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13282160193960349040712) (lf 9076861041537218084932) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117110136283283) (lf 1134996726899245086) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 8265105215404137693238) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 9002803818478277361676) (lf 117112149942421) (lf 117112149942421)) (lf 131957436268718)) (node (node (lf 1368227) (lf 13422362691) (lf 1368227) (lf 1368227)) (node (lf 12953559221) (lf 16845832219) (lf 12953559221) (lf 12953559221)) (node (lf 123159866687700) (lf 828759098391920660) (lf 123159866687700) (lf 123159866687700)) (lf 7986798679))) (node (node (node (lf 1089541) (lf 3309863) (lf 1089541) (lf 1089541)) (node (lf 90671650296583557193433100) (lf 9298122870339612098590) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1646665) (lf 1130511270421233712) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 8707755012281399296048) (lf 1990819) (lf 1990819))) (node (node (lf 9887797121270128132100) (lf 3514795) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 132503030849709) (lf 918829986730311726) (lf 132503030849709) (lf 132503030849709)) (node (lf 121509793800333) (lf 6493992579054663139336) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 1071984268622545000) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488019) (lf 1135001675037114412) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 9298113881832055013440) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 828743704826249230) (lf 1761367) (lf 1761367)) (lf 132507192074449)) (node (node (lf 125906229502117) (lf 1597518) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228243487) (lf 1130500272888872972) (lf 4228243487) (lf 4228243487)) (node (lf 2056415) (lf 9076590800270807924758) (lf 2056415) (lf 2056415)) (lf 206716105818200))) (node (node (node (lf 13221601413) (lf 3522871) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 7822230229749414133804) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 110514274869385) (lf 138005085356148) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 1044942878038360132) (lf 16443613413) (lf 16443613413))) (node (node (lf 43433863667727) (lf 3285391) (lf 43433863667727) (lf 43433863667727)) (node (lf 16308953267) (lf 123156980039726) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353737) (lf 7969876220142187741192) (lf 132506252353737) (lf 132506252353737)) (lf 132507057873069)) (node (node (lf 5972860937) (lf 11678277678) (lf 5972860937) (lf 5972860937)) (node (lf 12953526455) (lf 13690847308) (lf 12953526455) (lf 12953526455)) (node (lf 118211661586583) (lf 936845489046159374) (lf 118211661586583) (lf 118211661586583)) (lf 16443662547)) (node (node (lf 127005338427527) (lf 16107724912) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581247) (lf 138001058480142) (lf 1581247) (lf 1581247)) (node (lf 14832804045) (lf 7305703376888051138596) (lf 14832804045) (lf 14832804045)) (lf 9335178535360133824700))) (node (node (node (lf 10134560903) (lf 3293509) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 963864884029276204) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107668906121) (lf 1130538759688732742) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 1098997068683182168) (lf 6912794663) (lf 6912794663))) (node (node (lf 149536802701320) (lf 3441021) (lf 149536802701320) (lf 149536802701320)) (node (lf 134702322573461) (lf 8265096207105371308084) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 828740406157099020) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 8855504637150434525356)) (node (node (lf 10551960982613777399830) (lf 12214362166) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548459) (lf 15033172046) (lf 1548459) (lf 1548459)) (node (lf 6510288983) (lf 972891878251495438) (lf 6510288983) (lf 6510288983)) (lf 139104664576213)) (node (node (lf 15637880997) (lf 7895990176750040891422) (lf 15637880997) (lf 15637880997)) (node (lf 46734412161093) (lf 1130500273559961622) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 1107999868549251108) (lf 1843297) (lf 1843297)) (lf 3326211)))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 8265060166213724373022) (lf 11745452171) (lf 11745452171)) (node (lf 47834058006599) (lf 138001058676774) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 114361558761520) (lf 1925349) (lf 1925349))) (node (node (lf 9597722763) (lf 3424599) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622125) (lf 7822239238048180518958) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249124504285601103884) (lf 7969624018563054534664) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175145189) (lf 1071971073811923014) (lf 16175145189) (lf 16175145189))) (node (node (lf 117110136283269) (lf 13087522846) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437260579116744491030) (lf 9298167919530025418806) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 134704738771141) (lf 1062950676525318156) (lf 134704738771141) (lf 134704738771141)) (lf 62129856946281)) (node (node (lf 55528894341157) (lf 1135019269370642508) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 1130500272620437512) (lf 12685058221) (lf 12685058221)) (node (lf 761939) (lf 972878684514615316) (lf 761939) (lf 761939)) (lf 135805995245751))) (node (node (node (lf 4630585349) (lf 3359023) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238057828838834188) (lf 123155906297886) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745223) (lf 1130531061630828592) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852597349) (lf 1062963873080770608) (lf 7852597349) (lf 7852597349))) (node (node (lf 11610988677) (lf 3309923) (lf 11610988677) (lf 11610988677)) (node (lf 12953460909) (lf 954858784151945262) (lf 12953460909) (lf 12953460909)) (node (lf 8707800064226900869260) (lf 828759097586614280) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722662989) (lf 1108015264664830060) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 118208171532423) (lf 11543273516) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015642742935) (lf 131954281152576) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426780905495) (lf 6493929531958414721038) (lf 65426780905495) (lf 65426780905495)) (lf 16175177961)) (node (node (lf 10847144912193109418018) (lf 14228414548) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12819292335) (lf 1130522263121756172) (lf 12819292335) (lf 12819292335)) (node (lf 1126021967398977738) (lf 1062950677196406806) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 1024123))) (node (node (node (lf 1105927) (lf 3473723) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 8264961094718503436332) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107668906183) (lf 1130522266879852612) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547813) (lf 1044943977549987910) (lf 16443547813) (lf 16443547813))) (node (node (lf 86871016292486) (lf 3482023) (lf 86871016292486) (lf 86871016292486)) (node (lf 64324987412517) (lf 8264961099116549947444) (lf 64324987412517) (lf 64324987412517)) (node (lf 131956429430984) (lf 8560181037701221892104) (lf 131956429430984) (lf 131956429430984)) (lf 139104396091621)) (node (node (lf 153937533632520) (lf 918833290969448500) (lf 153937533632520) (lf 153937533632520)) (node (lf 499763) (lf 116561923440716) (lf 499763) (lf 499763)) (node (lf 135804116066455) (lf 9002803819577788989454) (lf 135804116066455) (lf 135804116066455)) (lf 16309182643)) (node (node (lf 12416508069) (lf 6420241643651337650206) (lf 12416508069) (lf 12416508069)) (node (lf 12953526449) (lf 1130522263255973902) (lf 12953526449) (lf 12953526449)) (node (lf 1810637) (lf 8707655926492527198244) (lf 1810637) (lf 1810637)) (lf 16175079617))) (node (node (node (lf 11208351879) (lf 3293511) (lf 11208351879) (lf 11208351879)) (node (lf 131404458762415) (lf 8265096202707324796972) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262138234951729288) (lf 138004682899566) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 1108013064030961768) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 123157382692916) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610181) (lf 6493929530858903093260) (lf 64327403610181) (lf 64327403610181)) (lf 1957999)) (node (node (lf 12819095703) (lf 12885426211) (lf 12819095703) (lf 12819095703)) (node (lf 2056383) (lf 117661971955796) (lf 2056383) (lf 2056383)) (node (lf 6510288981) (lf 8781623034677966864398) (lf 6510288981) (lf 6510288981)) (lf 139104664461493)) (node (node (lf 15637815433) (lf 95668115193886) (lf 15637815433) (lf 15637815433)) (node (lf 97926681115941660810297348) (lf 1130512368188047382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 193520556818524) (lf 828759099599880230) (lf 193520556818524) (lf 193520556818524)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 963857187447881758) (lf 1417261) (lf 1417261)) (node (lf 118210990497927) (lf 1130522264866586662) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925351) (lf 1071957878195994672) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 3440987) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446959) (lf 100067235512366) (lf 62126769446959) (lf 62126769446959)) (node (lf 130305886871749) (lf 9002650693891923230728) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 8707836089169320017990) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838659603) (lf 864785697394393132) (lf 5838659603) (lf 5838659603)) (node (lf 101717107957927) (lf 8265042170506912530496) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 972891878117277708) (lf 121510330671253) (lf 121510330671253)) (lf 13577312605488510992432)) (node (node (lf 88255274414894044026257412) (lf 116553870327875) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091053) (lf 138002669043720) (lf 16980091053) (lf 16980091053)) (node (lf 778315) (lf 972891878654148628) (lf 778315) (lf 778315)) (lf 135805928128694))) (node (node (node (lf 4630683653) (lf 3178801) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 783720898397323308) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933166948361) (lf 1130538758212337712) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 8560262124484747264048) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828891447050372) (lf 3309929) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080969475564880044) (lf 1135002771931119662) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 61028197523471) (lf 891813890416492552) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792429645) (lf 9076861061328427384936) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 963857191810515078) (lf 918829992434565166) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 7010591510958326464662) (lf 8265096218100487585864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 8781325797102559870990) (lf 119311441748119) (lf 119311441748119)) (lf 132507057660081)) (node (node (lf 12282355879) (lf 15033172003) (lf 12282355879) (lf 12282355879)) (node (lf 1581121) (lf 1130537656284774412) (lf 1581121) (lf 1581121)) (node (lf 8389402717) (lf 972891878788366358) (lf 8389402717) (lf 8389402717)) (lf 2072701))) (node (node (node (lf 4764803079) (lf 3440961) (lf 4764803079) (lf 4764803079)) (node (lf 26941189316623) (lf 8855301941074556616748) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035269) (lf 1130537660042870852) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 127557308973160) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739465) (lf 3424633) (lf 1006739465) (lf 1006739465)) (node (lf 11363716799950764785684) (lf 9298023803242437673012) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 7718215763) (lf 1071971069651173384) (lf 7718215763) (lf 7718215763)) (lf 139104396091565)) (node (node (lf 1548437) (lf 1135006073083625524) (lf 1548437) (lf 1548437)) (node (lf 516147) (lf 123158993305676) (lf 516147) (lf 516147)) (node (lf 9076770979996205891734) (lf 1044936278150021134) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7852679253)) (node (node (lf 11879637129) (lf 8264916051025648255006) (lf 11879637129) (lf 11879637129)) (node (lf 581699) (lf 1130537656418992142) (lf 581699) (lf 581699)) (node (lf 6510338127) (lf 114361558663204) (lf 6510338127) (lf 6510338127)) (lf 138554573062336))) (node (node (node (lf 13356032135) (lf 3457357) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971407) (lf 8855401020266358947884) (lf 131403384971407) (lf 131403384971407)) (node (lf 5302231115) (lf 1130534362850115672) (lf 5302231115) (lf 5302231115)) (node (lf 16577781959) (lf 7969885260326791331908) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161436819) (lf 810737553727979550) (lf 14161436819) (lf 14161436819)) (node (lf 134702859460773) (lf 105565330604086) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632900) (lf 936838891842076684) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 62129856897071)) (node (node (lf 999903581552427150) (lf 918844288233209928) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1126004373065187498) (lf 138552693194836) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510288969) (lf 9076861011850404134926) (lf 6510288969) (lf 6510288969)) (lf 1135041812513980596)) (node (node (lf 1044931881714614408) (lf 9297969747952281223198) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 112713432342661) (lf 1130537656955863062) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101321433) (lf 972878685722574886) (lf 15101321433) (lf 15101321433)) (lf 3244301)))) (node (node (node (node (lf 1597579) (lf 3326245) (lf 1597579) (lf 1597579)) (node (lf 59926672416805) (lf 10603839518) (lf 59926672416805) (lf 59926672416805)) (node (lf 963880284776317062) (lf 1130538757541249062) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990891) (lf 7969876242132420296752) (lf 1990891) (lf 1990891))) (node (node (lf 3020005387) (lf 3408225) (lf 3020005387) (lf 3020005387)) (node (lf 7583834161) (lf 8265006131814288850990) (lf 7583834161) (lf 7583834161)) (node (lf 130306155323589) (lf 6493929528659879837704) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 1071975472529522776) (lf 16040943819) (lf 16040943819))) (node (node (lf 5838921751) (lf 107213927071788) (lf 5838921751) (lf 5838921751)) (node (lf 105015777091735) (lf 1008911876090347584) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406036) (lf 1098992667683880972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507192107241)) (node (node (lf 12148056197) (lf 138551552344142) (lf 12148056197) (lf 12148056197)) (node (lf 4362592303) (lf 1130537656016338952) (lf 4362592303) (lf 4362592303)) (node (lf 1810635) (lf 936838892513165334) (lf 1810635) (lf 1810635)) (lf 7986913385))) (node (node (node (lf 11074084997) (lf 3522869) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511117) (lf 9297942734051098345516) (lf 103915728511117) (lf 103915728511117)) (node (lf 12101532535098123517960) (lf 138003206307928) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906709733) (lf 9076770958549554233392) (lf 15906709733) (lf 15906709733))) (node (node (lf 3154239495) (lf 3244397) (lf 3154239495) (lf 3154239495)) (node (lf 12282405043) (lf 116559910174766) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644899552838074382) (lf 1062950676256882696) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 110016382146554406048989228)) (node (node (lf 7896026205551422750854) (lf 1008913530592428078) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 123158724870216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 6494001589552452780046) (lf 135804250415303) (lf 135804250415303)) (lf 8892402629997261095088)) (node (node (lf 15503646887) (lf 1135039060579942512) (lf 15503646887) (lf 15503646887)) (node (lf 1441187619047702576) (lf 792711607997562894) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305045) (lf 6494001601647080685604) (lf 15101305045) (lf 15101305045)) (lf 14020088513050138345532))) (node (node (node (lf 2617434119) (lf 3547567) (lf 2617434119) (lf 2617434119)) (node (lf 61026049777679) (lf 7822338316140471222316) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 1130531063107223622) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927751) (lf 135253890367606) (lf 7449927751) (lf 7449927751))) (node (node (lf 1225005487863463944) (lf 3219847) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 101716973740181) (lf 112162266251316) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916691) (lf 8707836055084459556872) (lf 14295916691) (lf 14295916691)) (lf 130307497500845)) (node (node (lf 120958896734348) (lf 900827140072210486) (lf 120958896734348) (lf 120958896734348)) (node (lf 417835) (lf 1135023662652096590) (lf 417835) (lf 417835)) (node (lf 53332287348821) (lf 936856484162600974) (lf 53332287348821) (lf 53332287348821)) (lf 8389566517)) (node (node (lf 12416589989) (lf 6641611579735509680158) (lf 12416589989) (lf 12416589989)) (node (lf 1630403) (lf 138001058529300) (lf 1630403) (lf 1630403)) (node (lf 6375989279) (lf 1044949473765949476) (lf 6375989279) (lf 6375989279)) (lf 3195139))) (node (node (node (lf 4899020807) (lf 3440975) (lf 4899020807) (lf 4899020807)) (node (lf 131404458745999) (lf 123156845821996) (lf 131404458745999) (lf 131404458745999)) (node (lf 15772246155) (lf 1130537662727225452) (lf 15772246155) (lf 15772246155)) (node (lf 1908841) (lf 1062963874422947908) (lf 1908841) (lf 1908841))) (node (node (lf 5704425491) (lf 107212987547678) (lf 5704425491) (lf 5704425491)) (node (lf 9002857885867424759956) (lf 112162400469046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400518164) (lf 828759097855049740) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 132507192058031)) (node (node (lf 15033958558) (lf 1080973874818842696) (lf 15033958558) (lf 15033958558)) (node (lf 8389140541) (lf 9298240000213807661152) (lf 8389140541) (lf 8389140541)) (node (lf 119311441764553) (lf 936831195797438484) (lf 119311441764553) (lf 119311441764553)) (lf 1135041811574325428)) (node (node (lf 1400875) (lf 8855256897381701435422) (lf 1400875) (lf 1400875)) (node (lf 125908377247941) (lf 1130511269615927332) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305041) (lf 972891879862108198) (lf 15101305041) (lf 15101305041)) (lf 3490065))))) (node (node (node (node (node (lf 1106053) (lf 3522841) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 105563719991326) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 1130537657895387172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843409) (lf 9076861025044543668262) (lf 1843409) (lf 1843409))) (node (node (lf 109960357789828) (lf 3424597) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781505959783715618958) (lf 8264952088618760306734) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249052438445024641036) (lf 1130538762373087342) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132506789404873) (lf 972891882009591878) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12147925125) (lf 1135014319085289502) (lf 12147925125) (lf 12147925125)) (node (lf 65424633258023) (lf 8855401025763917086774) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319253) (lf 9076590794773249785868) (lf 134704470319253) (lf 134704470319253)) (lf 131957436235950)) (node (node (lf 1400995) (lf 13423370312) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 138004682096667) (lf 12953559213) (lf 12953559213)) (node (lf 123159866687688) (lf 936845489448812564) (lf 123159866687688) (lf 123159866687688)) (lf 7986798647))) (node (node (node (lf 872488965) (lf 3326247) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651620) (lf 117658348077086) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166964805) (lf 1130512369932877872) (lf 48933166964805) (lf 48933166964805)) (node (lf 8929278100447367282850) (lf 8781541988576371720240) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11610988683) (lf 3539297) (lf 11610988683) (lf 11610988683)) (node (lf 12953460911) (lf 8265060175009817395246) (lf 12953460911) (lf 12953460911)) (node (lf 130305886822541) (lf 936838891573641224) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 1099005866386817128) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118208171532435) (lf 1135014320024813612) (lf 118208171532435) (lf 118208171532435)) (node (lf 100617327796375) (lf 116561118134336) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 936830095883141134) (lf 65426915254343) (lf 65426915254343)) (lf 16175194321)) (node (node (lf 8412526040113556504708) (lf 1008922877850550356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 138001058463756) (lf 12953575607) (lf 12953575607)) (node (lf 1728715) (lf 891813891356016662) (lf 1728715) (lf 1728715)) (lf 206716105719896))) (node (node (node (lf 11074183301) (lf 3359035) (lf 11074183301) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 8264952087519248678956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311039013063) (lf 138005219573878) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676933) (lf 1062957276547874884) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938911371) (lf 3309935) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308920467) (lf 9298239972726016966702) (lf 16308920467) (lf 16308920467)) (node (lf 123159329734856) (lf 8560172030501967134728) (lf 123159329734856) (lf 123159329734856)) (lf 139104127639757)) (node (node (lf 153933104447496) (lf 11677491246) (lf 153933104447496) (lf 153933104447496)) (node (lf 12953526453) (lf 8265096220299510841420) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164759) (lf 7969786151448175050766) (lf 135804116164759) (lf 135804116164759)) (lf 16443662515)) (node (node (lf 127005875298439) (lf 16912769148) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953559225) (lf 1130511268139532302) (lf 12953559225) (lf 12953559225)) (node (lf 16980353237) (lf 936845490522554404) (lf 16980353237) (lf 16980353237)) (lf 16980517089))) (node (node (node (lf 11208302727) (lf 3342661) (lf 11208302727) (lf 11208302727)) (node (lf 97318524510351) (lf 1080958476085739564) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560262142083443769540) (lf 138003206504536) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 1108004267937939544) (lf 16040927463) (lf 16040927463))) (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 116560312827956) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 936826797213990924) (lf 1744981) (lf 1744981)) (lf 9298240007368015970476)) (node (node (lf 10551960982613777399822) (lf 13087719478) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056381) (lf 16107044942) (lf 2056381) (lf 2056381)) (node (lf 5973401673) (lf 1062963870799069198) (lf 5973401673) (lf 5973401673)) (lf 139104664576181)) (node (node (lf 15637717129) (lf 8264925058224903012382) (lf 15637717129) (lf 15637717129)) (node (lf 97926681115943860034904130) (lf 101165136306198) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585320401457348696) (lf 8707836070477622345764) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 1597573) (lf 1597573)) (node (lf 15772016811) (lf 9298077834343338311710) (lf 15772016811) (lf 15772016811)) (node (lf 98531217785703672605851654) (lf 1130511269750145062) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990885) (lf 972878686393663536) (lf 1990885) (lf 1990885))) (node (node (lf 11476770955) (lf 3539287) (lf 11476770955) (lf 11476770955)) (node (lf 3288719405) (lf 7896026214343152943150) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082885) (lf 828740405888663560) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241481) (lf 1098992671576195142) (lf 15638241481) (lf 15638241481))) (node (node (lf 954862087049461892) (lf 783720904101576748) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503578646) (lf 123157516910646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311307415701) (lf 1107986672799105036) (lf 119311307415701) (lf 119311307415701)) (lf 62129856946225)) (node (node (lf 10773348927599370608674) (lf 13691543628) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1548469) (lf 138001058430984) (lf 1548469) (lf 1548469)) (node (lf 761931) (lf 1107986673335975956) (lf 761931) (lf 761931)) (lf 135805189939383))) (node (node (node (lf 2483134469) (lf 3457327) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307602444) (lf 131951999451166) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166964745) (lf 1130533260654116912) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258181) (lf 1071971072335527984) (lf 7047258181) (lf 7047258181))) (node (node (lf 13758472325) (lf 3342691) (lf 13758472325) (lf 13758472325)) (node (lf 16174686381) (lf 963865983540903982) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132620) (lf 936845488643506184) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930637) (lf 1108019662711341172) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118209782210711) (lf 13087637548) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322663) (lf 138551351017536) (lf 135802505322663) (lf 135802505322663)) (node (lf 103366625961301253300994070) (lf 828744804337893390) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 132507057856721)) (node (node (lf 10847144907794593103878) (lf 14227767363) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12819292319) (lf 1130531059214909452) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 1107986673470193686) (lf 1810525) (lf 1810525)) (lf 2072827))) (node (node (node (lf 1006706695) (lf 3350935) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 100067101294636) (lf 1433647) (lf 1433647)) (node (lf 119310502125705) (lf 1130531062973005892) (lf 119310502125705) (lf 119310502125705)) (node (lf 15369543845) (lf 1062958376059502662) (lf 15369543845) (lf 15369543845))) (node (node (lf 95667109314694) (lf 3252619) (lf 95667109314694) (lf 95667109314694)) (node (lf 64324987297813) (lf 100067638165556) (lf 64324987297813) (lf 64324987297813)) (node (lf 1080987069898653896) (lf 972891877848842248) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507057823949)) (node (node (lf 253979) (lf 98966985883700) (lf 253979) (lf 253979)) (node (lf 499755) (lf 117661435084876) (lf 499755) (lf 499755)) (node (lf 9076798002144061571270) (lf 9076590795872761413646) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9224480056519836713138)) (node (node (lf 11208532105) (lf 6715389548831227346974) (lf 11208532105) (lf 11208532105)) (node (lf 1581241) (lf 1130531059349127182) (lf 1581241) (lf 1581241)) (node (lf 2072797) (lf 8781442902787499622436) (lf 2072797) (lf 2072797)) (lf 16913400032))) (node (node (node (lf 13355835527) (lf 3342663) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221903) (lf 8855392013067104190508) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443769480) (lf 138005085552756) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 1108015263054217324) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161191059) (lf 774708756708950046) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 131953475846196) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 828744804203675660) (lf 48933972254741) (lf 48933972254741)) (lf 62129856929871)) (node (node (lf 14966579351) (lf 12886237248) (lf 14966579351) (lf 14966579351)) (node (lf 1466539) (lf 9298167936022699835476) (lf 1466539) (lf 1466539)) (node (lf 5973385289) (lf 9002983963562884136974) (lf 5973385289) (lf 5973385289)) (lf 139104664330421)) (node (node (lf 15637880969) (lf 7822230222052832739358) (lf 15637880969) (lf 15637880969)) (node (lf 97926681115943859833552900) (lf 1130522263792844822) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 193520556818520) (lf 936845490656772134) (lf 193520556818520) (lf 193520556818520)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 1008893184392675358) (lf 26941055131685) (lf 26941055131685)) (node (lf 127007083520135) (lf 1130533259983028262) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990887) (lf 1098979475960266800) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 3539291) (lf 13624500363) (lf 13624500363)) (node (lf 7583703087) (lf 7527136368864564609070) (lf 7583703087) (lf 7583703087)) (node (lf 112713566560397) (lf 6493920521460625080328) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 9076861042636729712710) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080563207) (lf 900827139401121836) (lf 2080563207) (lf 2080563207)) (node (lf 101717107957911) (lf 109964048269376) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 1044949472155336716) (lf 134704470204565) (lf 134704470204565)) (lf 1657386792662171696)) (node (node (lf 12148121765) (lf 117653516173379) (lf 12148121765) (lf 12148121765)) (node (lf 2072765) (lf 1130522262853320712) (lf 2072765) (lf 2072765)) (node (lf 104576584825608356753915930) (lf 1044949472692207636) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1112522164304265398))) (node (node (node (lf 4630814725) (lf 3211569) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 7895990184446622285868) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259970569) (lf 138001864130628) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 8707836077074692112432) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3342697) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 11677581358) (lf 1466419) (lf 1466419)) (node (lf 12322848423038629232654) (lf 114361558433800) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 59930162339885) (lf 9076870070726705397868) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 963870386419851410) (lf 95668451000366) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653869361651925158) (lf 9298113886230101524552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881991) (lf 6493992582353198022670) (lf 122610110881991) (lf 122610110881991)) (lf 16175145169)) (node (node (lf 11745419399) (lf 15033720928) (lf 11745419399) (lf 11745419399)) (node (lf 1441187619047702576) (lf 1130538755796418572) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820749) (lf 1107999867609726998) (lf 6241820749) (lf 6241820749)) (lf 14020088513050675347548))) (node (node (node (lf 1543626759) (lf 3473729) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060967) (lf 105564659515436) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455598217) (lf 1130538759554515012) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986815079) (lf 129756332228716) (lf 7986815079) (lf 7986815079))) (node (node (lf 3288457229) (lf 3449251) (lf 3288457229) (lf 3288457229)) (node (lf 11363716796102272647188) (lf 105565196386356) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 102158438002440724053245970) (lf 1098992667415445512) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 132507057627309)) (node (node (lf 1810581) (lf 12080930868) (lf 1810581) (lf 1810581)) (node (lf 516139) (lf 131955086458956) (lf 516139) (lf 516139)) (node (lf 9076798002144061472918) (lf 1071957875914293262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7852679221)) (node (node (lf 12416508041) (lf 8855211861385427648542) (lf 12416508041) (lf 12416508041)) (node (lf 614467) (lf 1130538755930636302) (lf 614467) (lf 614467)) (node (lf 6510338079) (lf 936856485638996004) (lf 6510338079) (lf 6510338079)) (lf 16107962560))) (node (node (node (lf 7305658333200028598407) (lf 3490125) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015105872015) (lf 117659287601196) (lf 105015105872015) (lf 105015105872015)) (node (lf 7181295691) (lf 1130538760896692312) (lf 7181295691) (lf 7181295691)) (node (lf 16577781927) (lf 8560181070686570725444) (lf 16577781927) (lf 16577781927))) (node (node (lf 945853788350218387) (lf 819744752982736926) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702322458773) (lf 8265042165009354391606) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 7969732107153134878732) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 62129856700463)) (node (node (lf 1581215) (lf 109964249645128) (lf 1581215) (lf 1581215)) (node (lf 1548349) (lf 123159664394326) (lf 1548349) (lf 1548349)) (node (lf 794713) (lf 9076870019049658892302) (lf 794713) (lf 794713)) (lf 1135041812513849524)) (node (node (lf 1044936279761125512) (lf 98966650126366) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 125908377215173) (lf 1130538756467507222) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321425) (lf 1062950678270148646) (lf 15101321425) (lf 15101321425)) (lf 3375377)))) (node (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 59926672416781) (lf 9298113863140357341214) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035937878814244998) (lf 101166881308699) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925315) (lf 8560172052492199690288) (lf 1925315) (lf 1925315))) (node (node (lf 5167489035) (lf 3440993) (lf 5167489035) (lf 5167489035)) (node (lf 11216124835161333678124) (lf 9298023799943902789678) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 114912724033677) (lf 828744803935240200) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 1098997070293794904) (lf 16040943787) (lf 16040943787))) (node (node (lf 47832446984211) (lf 963864889196724268) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802505339063) (lf 1080969471202017344) (lf 135802505339063) (lf 135802505339063)) (node (lf 9002984002601856041108) (lf 8707836057283482812428) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16175194349)) (node (node (lf 15369412773) (lf 639011) (lf 15369412773) (lf 15369412773)) (node (lf 4362592287) (lf 1130538755527983112) (lf 4362592287) (lf 4362592287)) (node (lf 2056413) (lf 828759098526138390) (lf 2056413) (lf 2056413)) (lf 7986913369))) (node (node (node (lf 13221568645) (lf 3359031) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 95669054717996) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614661) (lf 138004280049768) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 9076861030542101807152) (lf 16443580645) (lf 16443580645))) (node (node (lf 3154370575) (lf 3309933) (lf 3154370575) (lf 3154370575)) (node (lf 12148170899) (lf 8855401021365870575662) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556937) (lf 1107986672530669576) (lf 123709085556937) (lf 123709085556937)) (lf 110016824868412175078228012)) (node (node (lf 1543675913) (lf 1080959579020197934) (lf 1543675913) (lf 1543675913)) (node (lf 9076653868811560468630) (lf 131954818023496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 936839991487938574) (lf 119311441649815) (lf 119311441649815)) (lf 7986913395)) (node (node (lf 15503515783) (lf 16107044899) (lf 15503515783) (lf 15503515783)) (node (lf 175926223028272) (lf 1130500273023090702) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305037) (lf 936839992964333604) (lf 15101305037) (lf 15101305037)) (lf 114852565098911132447113276))) (node (node (node (lf 4764917767) (lf 3178821) (lf 4764917767) (lf 4764917767)) (node (lf 91276186993368266130636814) (lf 8265060173910305767468) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107668971721) (lf 1130533262130511942) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927719) (lf 1044953873154637912) (lf 7449927719) (lf 7449927719))) (node (node (lf 149534520999944) (lf 3375485) (lf 149534520999944) (lf 149534520999944)) (node (lf 134702591025331) (lf 954862082686828596) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309215443) (lf 8781623031379431981064) (lf 16309215443) (lf 16309215443)) (lf 139104127393965)) (node (node (lf 1302559) (lf 100066497511478) (lf 1302559) (lf 1302559)) (node (lf 94905178124558540946620442) (lf 14227767374) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5973401685) (lf 9002893891570336563214) (lf 5973401685) (lf 5973401685)) (lf 7852564533)) (node (node (lf 11879620745) (lf 7084333437505344225310) (lf 11879620745) (lf 11879620745)) (node (lf 1663171) (lf 1130512368053829652) (lf 1663171) (lf 1663171)) (node (lf 15101321431) (lf 1062963872275464228) (lf 15101321431) (lf 15101321431)) (lf 3219847))) (node (node (node (lf 73733) (lf 3457359) (lf 73733) (lf 73733)) (node (lf 7010555477762724118670) (lf 131952938975276) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1053954476615417994) (lf 1108015258624950299) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584161895) (lf 1071971073677705284) (lf 7584161895) (lf 7584161895))) (node (node (lf 5704687637) (lf 954870333990141982) (lf 5704687637) (lf 5704687637)) (node (lf 9002839869819446395028) (lf 1008906378532208694) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530437) (lf 7305703363693911605260) (lf 119311307530437) (lf 119311307530437)) (lf 131957436268774)) (node (node (lf 303139) (lf 1135017070347386952) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 131956428636256) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509769) (lf 6493992585651732906004) (lf 123709622509769) (lf 123709622509769)) (lf 2023543)) (node (node (lf 3154485291) (lf 100066161770526) (lf 3154485291) (lf 3154485291)) (node (lf 117111747289221) (lf 1130512369127571492) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843421) (lf 1044949473900167206) (lf 1843421) (lf 1843421)) (lf 3522833))))))
set_option maxRecDepth 524288 in
private def p35051 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ee30e87088a6b14ec29a85aca0a33eec458504f84ae06ba826c6e3209718743b944ed87a618dc27683ec8aaf05ac09b45558aaa16842ab4f3780ea3cda824c4d90aa5411e3a1864b0c4d411627783eca087192c2868fc89d9f0f6c7675041827e036c6c0903f82a633d281ec30b206140ee3d18dd505e2378a81cc02b004e33d281bc6610a5a104219ec67500d2108219dc33b06d20cf281ac0391fed40ce3b982c10dd540c60c0902aa05f14fc210502d8016001c099502b8cb601740d8502987ba106a181c06f083d0bfe181836305fd1df629e841a8eef1154320869282770df41bc837b149104de09d8013026d1bae3be860f0eed1b9e375860d0dcd409e25f85bf096540963d685bb01463e9435c822b2047239c415c8cd10552c963ae8761164940860ff8262a03f193c0d3501d86660c940f9501b8a0a16b280cc7430ee9405e3a1864b0ee9405609280f120270c041a45011863e0c641ba500f814634620e4c3af07620722806c3ad0669402e07581349ab3182c30687009aab354c6aa87a31ab140268008e54a00f395472c870d1cad401606186f71ad1400e74e8e990e1a3a6a800ce530f46396a7ffc7431ded3ff6075810e9ff7042c17e4ff9811a032a7fbc08d01691e663d787d28f2b1e5430b87989feb38b4717870d1c553fce0c28ff18cee0722246c3a909193fbe7188e2b0f4638a27f6c0cf04120234125484391ae210a7f5c3db0c1e138c20485c9020614727f4c7930f220ccc2a84fe789b61d3a7f2c08d01993f2e7e58e2a9f2f3e5c7084fe3830e08240114fe1802a189a7efc6651fbb0f542074e719ce21e8c7334fdb87aa01842084fd9857a0dd272fc79f1cbd3f5e0c286730c4d3f5634281af1fa71c144584fd191b620d27c3c0131f0d3f3e3ce8c709f9b081c13f44f589ea2394443c8d7110d3b1e3d68ec69f9738c43ce8e329f930f6c22d803f080d3f1e31387b10e9216b27e2c3d50302207c43481b10f1210427e1c17f1e2606527e0c39d0771238647087e98fd222742f548d591ca1e943f5c7eb11a93efe1be87b89f7b0f4c1f54fbb91b621a23f3c7e710cd06460bf81908f731eb43dc4fb980ca021a7dbc1f303f606dc0434fb58f5a0e043dc4fb38cce1a4a7d8c7b10e8a16b27d7c4750b66121a7d6c5c507e212aa7d5c14f074604640b24fa9829e0e9406281669ef30e747bc4fa78ed61d943134fa587061ae43de4fa386fa16d42e98fa18bda0ef47cfc8a3114a2162246c20705460a12244c4890b1e12327cec5db029e046c0b18f158a623c5440647df8092100a3eec0050fbe1f727cdc69d08fd3e6604884930169108e0398422900b235c4024f838c0614fc7c1442387ba153433a84229f2f383c3d08e189f2b19042004d778caa195c6bb4f938c6206427aac3dd1ea93e4628885849f1f1cac0694f8d8a7a1082289c5030a2616b27c5c09304e2032a7c4c16b026a3e1e00c80cc9f0b170c0be4f83888e161a7c0c2c506e93dfe2e284ae9efb0af419b4f7582d63dd40654f7b8092043a7bcc37d07793dde7298e550f4239727bac01902693dce302817c9ee303ac09c4d5b9ab6354c3d08d549edf0f44303817c9edb0f6c0c1804b00453dae26c85ac9ed317f424d84c69ecf2f4c2d64f65902e22ca7b1c64f009610127b0c89910c93d7e0b581330032032a40bc8dd102d3d760b580d09eb71d0c3cb4f5985960d227abc66b1e8d3d5629f844708413d4e07683749ea303ac7a7c04705ee043a79fc16b1e7d20763f3881c9e9b02540664f4b8b5a3c661b3815c90133c644044f4987ba10727a3c3dd083d3d16338867905013cde1ee8f369e8706640114f2f9e5e20227a0c7ed101d1ede3d687b69e7f033479ec01902653cee34b86fe9e730f3c6cf4f378cf2107a79ac18503913cce07881329e6303ac099487990f23cbe476889a9e5b042408180229e57081c1424f298b8a146a793c3dd08453c9678d85ec9e470f7433c84229e43061433c81c89e3f16fc25f84aa8feb233c3fa4f1d91da21e245ec8cf117920f62df84aa8fe31fc441e488b91ba218243fc8ed11151fb63f6887e9053238c4144f1b9d8a227278cc8ed11bd3c5e34884709e2b1fac4464f1390ca226440d4f118b9612c2787c3871de13c36352871a9e17218446e88b29e131d741c087ba9e0f1a5c3714f059076235c4724f03840e0a02780c6690d253bfe30587929dfb185c30e86fe9df7182c30686fe9df30adc1694ef78cde1e4a465c7ed11953bd619f836f05113bce0c3818906e93bc610382489ddf1ebc1ca86df0f893bb603580cc9da30e6c7684eeb9da60eea774c7ed0ff603823fec85901c21fbe3f787fc9dcf065c1c682429dcb214c41cc8e310713b8e1ef83e10b593b862af84d309f13b7e26985309dbb01cc20f4edb857a3b5a76cc8e111c6200a76bc207071a0dd276ac7ad0eba0ee43dc8ed39d8a214a768c2b9061d3b3e32584068e0f2054382c8db103d034e38286150e0d0346068801101a53b361dc885b8fe2216a419c7f1106520be466882e9d970ea43e8482d91da20b2764c4d90a393b1e38b87bd11923b1647188e09d87018c0664ec190a23afe4768808902322944084ebd871a0912454c6091162236c4544d1b9a3234043878d1a878317542f643bf87820d2c1df45f188f212a22f7c5f10b1617ba75dc39b077d) (ReplayFast.packedGroup 6 0xdd412e8ff10462378439482b4a187074c6df50c19b3a329c6ec80551baa107c32c83d51e461494208886d113222d441286bd1b8e42fc6df818103620c1409f8d8107960d241788de30c5a1a1438586050fad42fe35e81d31b8d42f61c883749e473c8c6f2841f0cfa1e746f186050b0e1614286846a9e47375479190a5864a1e52836c181214a09748364f239e4636727f8c0d519e90cce038818506663fc283fc64520fd42de20f81431b3a153484f50ab883e1e8c6f190a18e861e4a84fc7a11bc9413e2948410912b0604827488d911a235c44a5091812216b2833c51120cd42360378f26a0cb18bc32a87110d091fa63f48884a0831e746f2502f8e86192c8484f23994e107c33e813f1b02418c235850f20cd3b7620f870b0e261c446ef8f3b1bc1377634c85ac8d7b0a2c20f867d03f61af46ce81f5194e0c840388c0101b2036c69c8cf502d63d7c7998f8b04ee05641ba48cfa0ca3792455c0751e451af68208ca68a93191434b909e88b31c4c342441f9bba1af433583dd08b210942a4841f194d15266ee86bd0cd60f7422c84251dba22ac850830b211a37922a1c5490a851136039844c915737746ea81eb1b8e233c3208dd707a618f46ef863f1bc61a3431490a100a6060435e90ab00de34e412a81ab10422374455902f1bca198c39f86090d2a3bec6f0502f9bba233c3208dd708b210d485b8dda919f377435e866b07ba116421288cf1bb6050c76ecedd1b39233e850818100a642f46f286630362208446e88ab08b210946ee86bd0cd61a4c6ea90ab00e6367409f8d8120b640bc6f18dd70e7e18dc1e988cea17b11642128ddd0d7a19ac85d8d9d211b42dc84650bb87ba01cc2a68420a16f377435e866b07ba42dc22c50a19bba1af433583dd08b210948508dbea173171428e441f80d2107a85bc4250ef942ae35e8459084a3d5c6ee50a180ea107a35ecddd0d7a428465350a98e461a4a467c6090e461cb485446bd9bb211642158dd7085e376c35e8ddd205e36046ea88cf1b8e04fc8558d9c9177237445d46bd9bb211646ee8dd50d7a376c21781ef194d1af635e88cf83d63772461c8cf11851af66ee81ef0d7942d610f8633090617ea35ecca71b8e1af46ee84590856375c81790b39b0204fc6ce50b1884a021a817c641205d42be0b58134a0df428c6c0503f807e021a817c50f20dd3f263028588908f23b4423835e9f1b19ac7c644599bba37540f784588cc319847e48dd688b3377422c8ca71baa40fc855902ea15b0e3418050ab80d6036469c50a99bc21a546ef503f994e367409f8d811baa07ac6e380db207d429e3a18790a14b197425a8fdca14700ec043445988b2329c6ee90a183de375284fc7c10dc1148e28885888a3f147c2cd8522a12f0f6c2034fd18b4e168c2a7481f9fa2207a83ac36504fd17d601c808688b337746ea845919ea036c817445988b241d46ce844d0be941d683a8458a0e30f6c022907088b337646ea8459205f07ac6e346618a1e144484b8dd688b3036c67a84590beb376c0a281531b01116606d8cf501b234e42fa8629180237540ec8dbf0cc2379422c8dd70c6e378c3a1902f1b0204fc6ce816b20bb15041928136a05f0bc4288877885d30ba416e83748d7b036c67a80d9211234e22fdc6950d7917d62fa8cf501b641722fac5f51a72036482e444d8cd60f74226450b8bf6142c2c4444d889a40ba2fad0890be941de0b580cc8beb36742fa8dd920eb19ac1ee814320ee376a2fad0750bea36fa84ac3d5061640dc3f99055a0aa21b22fac5f51bca4174330c1810cc2015406c80db1a7233d484a886d113220943f981af060a0c2c1278f5f1b3942561ea90371b3a42260b58fe4a0e3129c20245f5a12a17d2252c4a5092e16b27c6c6412111150e2a185ac8beb371c06c8d390bea37647c68ddb1baa050c6ce854d064a155a2fad0750bea417684a8dc68beb36fc02980790516036406d81f11a7233d42fa8ddb20ba19941ea80530302423c12781af104e213c43784110a523cfc6ce505d8cca0f5418283250fe636744138529109e21bc20845f581b633d406c8d39011a199402981810cd2300483884591bae17d482e81af213b093c067505d81b633d41ea8821104e2374427886110de0fb4208852502a63d6c82e45f5864a41046ce445987b6190422c8045080a101c252849709fe16b429c85f50b0d3e361ee8669089a3e3284dc173019942660da8794a12f18dc6f1506b80aa41aa197c7c10fa10ca6194832f06e942560f58dd4a1272374455860891a719841ea90370a5a21b43c5889911a5424628b82f10ef1423e04680cea11b050c6ed508b8d2e1b92844c4430d25421e1e9802d07d91c0e3338702a10b0c1409c506f87b641ba841d04b0dc142062a08f70a0ff1d0c3e08772a0fb083c1ba507b805a13b283cc1810cc60c2c0d85077889a107a837c04920dd1fce0c086650361022e3f9808aa0eb07646ea5073a0ce139c28783ed1bad41c6012802d005236046eb850f07b61904837c459080d41b64369055035d41ae1ea86610a4e1042809c3af202541a615787d8a0cf18142c2423d847a08c41ba50658a82418e3028586a0c305146c0505f911621aa82ecde309e6360282dc00700264166288905785e2043a82ac8991049414e0c081b1207a06bc1828de5049e19bc77b861d0e01)) (q (ReplayFast.packedGroup 6 0x6ba0d6c181035921763d68f088f771eb43dd47bd8f5a1ef22a4c4330a91211642e884490272174409480790ba201a3ffc85d0ffd21de45288a2909f229443b47e5909e1f923f1c8990fc521b644c886c90eb233443a4871919a21c23fdc8cd0ff520ee46b883a9097238c42547e191c61f82045c8e3011521ce4718872909b23b4426483f91da20fa448c8c511a1135e46d84d68fb7236c3ed4609915e1822441c8ad0c11165e44b8596909b22442cb484b9126165a26bc88309ad0d7e425835e909321341af47e190920d7a002c7e100091f6e3ed80048fc71f8c00247e58fca00126edc7c10c8a41326ecc67120511fce03087f2867b0f7419e4dd7885e41aa181c3dd060507260c281c89bab060c80f4dc78f623f9a6dfc0611fbd36761ef8f9a9b0317747d447df87b61f7a69cc3db1f2933d60398f54994f01b47c5474f8f621d3a109c187042511fe1ef847e834f060c0d3440387b6100a204c3db08111a8e3d986a288430f7421042c983120b22272c3e109c91f163d787c4880b0f6c202440187b61002600c6752175233e03a8f2090030f6c7b1441d8b963bba1f5c49f080908c61b7836b066d03a620e8dd907d601846df805b1a7208c4074806510023cfc45bc12f104f06d40684801846210746ec83eb00b634e420d80e8883f13642a7441d846203a420e8ddb089e3c8a20ec0e9083e1e843d18dd51bca378c2a68675064a3d6a126c0eb20ad03a60748dd4848f091c1b2824c81d308c40eb80e8824711147a340e99b3a08c420f8dbf030201741f580691baa03a46ed81e91b8e20048158827109e22dc20e841f07d6196c1188425088a375c317868502463b72400c05d07d603a46ed83050616379433a90aa883b3d1c091c41f0cea427a074c23100ba0fac034841f089e101c6f2830b2062208c4628801083a41bc074812302be0f3c7b9441d8462113c03483dd0a4a1072330c0691e8d152601a8cf488b319c47a34407889e0f7429e833c87d708c420f8dd9080e0fac212842d0852376c6eb90431bc61e7446743eb880e3764118841f1baa0fac6ed87a10f4637946f181d7064a1d0c6008dbe87d737541f58dc703d208c21f5c4071baa40546c09041083e376432c83d5046219846f2879d1bc6410c6eb803520b236fc2788fc51bc2236c42f88b107d6116434284811bbe1c2c2a448b58d2e1b82330cdd5080e15048524407883e37641188d9d0cc236040a08dd51bb6101c21284291bae00fc8218de30f3a379430283cf0b0e14e4043817d00c605d41b483612025101e6ea8231194e36743308d810282376c8208dd5080e413c6df46618cc2371c11881e91ba919866ec841f0cc2109421684291f92376a330cd9d1bb2107c82c8dbf212a379420386290c5a18bc3308de31bae376c28b874320761de2203cdd9083e42546f2865907aa13c46f0866f080e213c41387f3023a10444368899116a40e282cd04f1ba90cc6198816d0265414e32390709db70eb476d504f83ae08c2822c16b01954106118841f0c5a18bc6f190431bad3f266eb850f1f9140e620f865909e21a146f0870b0cde414c203901b909e209a80ac2310076107c03280eb20b2378c3ce8de5064a42027f8c3b102f93f5601d8fb89fa711ec2574f89862a0dd2330c231083e18a43178660980308c420f8ef71bc23004653c1e91b8d30060c0865907aa095c0d78827109e21bc20885250f2923761e7817c911b018c04348698012033a430c66f0f21101e20f8659116e101a278c18104ae1c447ea440f9fa61a121f6c03507aa22cc45888dd11b6218443483eb07da104420784f109d6176423a8597111a14c220dc0651f11101e76e86848463329c20f8231086e375c1ed84391bb610c46ec84251802143c02484070c16192c6f1841b0a7a4102600cca7083e08c421c8ddb086237642128c011e4714fc8314c01a166329a3bec6750ef9221644e86bd91c62212118cc010d7a08c46ed90b7194d33d61e9862f208930066ea86bd0a4a08c46ed8ca7083e37641ea865900aa104443588dd10c21e8c6f181451b02107c3d08de5205e375c317802d0ae20fb235ecdd50462376c653841f0f421e8c6f28de30e861af46df865b00a6050c6ce83251eb63bdc33a8de11bb241b469c806b1ee241823f3c3d5209d1af633b83231eb514567d885ad01e61392175c515203508c620f8ca705d608c429e8de50a7e36746ea86bd1b8e1e746f181d31b7e40f441088dd10c204fc6c086050a220bc42c486eb08821f040a98dd71bbe33d481c83d30c5e120c1f542eb8d7a371c6538dd505d6014c86142eb84620bac6ce80731baa1af46e38ca7083e30046f286570f3a378c0e98dbf0302419c6c08f23005219c46f086051f12161c2c28d390882139c12e8dd7035e0f4c31788270fce0fb2791c2eb1b3a08c40398f26980308c41758d9d00e6375435e8dc70cea41741928f5b1ee204e41e68349071e4052432c3d307d90bae1758de5194e107c3ce8de3027e419c6c042eb85d636fc6538231027e360420f90630882375c1e9862f005a107c83988651132209481883050f290bae85f8dd4836306040d84231994e376402a8dd5083e19641ea8f230a4a10444368899104a1af46e38c01218215046f2879d1bc60f340e98dbf030206c40d78305049e0d2417582df0c0a05f40b5816d1a72) (ReplayFast.packedGroup 6 0x3e0c75950d7804a338c86ac13f0ac142ce0128ce3027e42ca869c25d1e7d434621f83ea87d3009467180551d6e0fa46ba88e31c0e433e06c90cd9c7e074c73743ed8a1e1f7a1f4c02519c60fa47428ead07da054c75981451b3141de71f906183ba39ba1f6c4530c06127c26343e987d2054c6cc80891d6a18bc0128ce300aa3adc32a8c7f190204fc6dd83ed02d61a143888e3f1ede3ab21f4c0891d6a3adc32a802519c60fa42a4856182a636621f4c05510be3eec2b484108113009467190bf1c7e433406d8ead1a420234044845f1d66050c6dd824d80d641da044c02519c642fc71f8ead01b634848678e85005a43341268e9701123adc32e805520c2381c12b81af10422094445886d08221494868848107d2139c2b08eb30c06160a868c02519c6054c2638d990c0612ca867c64108aa0faa7c5c38902b922560248f8a87d701141f5465f8cbe2252866d0bf1c7e432e0128ce301b235d2864c63f0d253d5e0398f56a18f18ec7de424d8cd60932862c4790d45430e15e8338a18301ac8354089804a338c044842b008a3a1285fc1eb1cdd41160359044a16705ac6dd50ab82d601ac7f2404d809a36ea259c1451d6509362248302811300946718425085642ca026c13f1b3100961268025009a3a5c034844f0be90136737804d0cb20222026ce6f009a02260f78eb4809b009401c824d1cde12cc71f80890022019c0318e071aea3d5441088171d5a11840f18deb009a10a4742849f080602d428782151b3200cc44b404d849a12cc71f808900ce381c0318d751eaa3ab4230882510da01342088525213d02260128039010e09342308eac804b39bc12684b31c7e34840128dbb03c607bc0eb8deb1d6a381c10d802f0cb6017444b88150e0a3f7c6ba80632156109422780891d2d42ae73781d71c0e12cc71f80251b7601740f78eb50cb6078c6f58d21005e086c44b88150e0a3f7c6ba8063035e093c434c869010d00966908e6f096638fc0f181ef03ae37ac75a8e070c62196c83388150e0a3d546ba8ead049a11840128f831d2d429623284cca13f180c2c34f0b9f7a3c2c3425067805e086c0c8402580c201942598e3f010e0024012803d007237ac690821b0322419c40a509d8c02133272fc81711661a126f0c867103a064a126ceb31bc2397c74b90ab049a427475a4eb980c2199444a424d9bd63ae41268e6e9d7312cc71f8025007e00ec01c8e851b323484277821b20dd0936216865900ca12cc71f808703ae381c03087a31d72093474284571d59093684f84e709de09346cc509f806e18c4837886510be222c38288b3035e0a44342509591623eec08f8525082141860ec8e6e9cbf37840328eb3096638fc72f8025007e00f401d80391d0a37ac6cc8d2109de086c830821b20de3d5c75a506f886642da830c425216d397e6f0906f1f7137866f08e9700d24254690803920de021a6f0cdbb20c235d484a8d211d66427c852852900ae00e42598e3f04aa19946f08eb51cbe14a4208842721673ab4742864107d53786332842d1bc2104284fcdbb0a5235d402b84b31c7e10948598eb50cb21044437901b213e3f7c70350b388c63ab2830d0951a4236ec75990bf214a1094859805d011a018c2948665082221bc80d9060a17f425469090b580c617d2854c667215142ae0f18e6ea12b36ec75990ab1aea42d484a50bb807a021a84ac063212942de31d81911e262192828d051082142d68558d75084a018c6dd84b31c7e427c7038e6f03c607bc6f58eb5005e086c44b8815011242ce8378e96a15712cc06b8e3ea14b381c84fc1d71cdd42760f78e6ea12b021c01d81411b31423e1b58248a10b01a47ab50818032043a839c607099941c624f84cea0df112c756506d84de423a259c1e91cdd12b6256859d0965047e382906b0fe6006484240898cca01840c083d50e0a3eec83587f30822022408f87daa0d7199403090678e0a418684e81aea0bb1b5c39e47e780be1f9a431c89110c5416611b90578d3640e282ac5eb10962272827c2bd05f141361628dc6a08f083c31350418a2e102281dc69f2073023c10950378bca05f2815c519021d3e167c2815ca04b0194805501f8ce23c9a80ac3170271404e2de851a9fd7041407b46378c6e21927f4c11d08213f9e6e4852b1ba53f7e12a81ae9f9300fc32084049f8b00fc7d9c069010d3ea615f80f69f4b13bc7ad4f9b8cd2429a7cac2c301ed3e4e82f84109f17145c7674f7580d23d226efc0691bbd3dce23d80989deb0eb477a4f6386de0cfa2f9c5f30b593d7e04884971b393d6e790862f006a22cc44588649eab016412a8f3f8cb606ba790c62f0d093c2682a87f29ddf1d0c4304dbf9bc236fa76ec6470809397e12a8de09bcb3bec7d94de39dfa21826f0c86f203606ba210c6790841377e33584208a2b3b8c28a48ed8cee3fa2278c65b09e1238e32e906c91a7017c46948db8706409246bc00b1fd523460358f5e919b01ac7ba48c580d63cfa1f5c3db07d522be38790b4915b0f6c82348a580c24252451c3d5206d22663ce8e5e912f05fc7c948938f5a3e920b0c14f02c1059e0a781668f7f1eb43df418f82fe063a0cac17f0329064e0bf819287cf0f4c1f343e987a60fa21f7c3d307dd05a60a7816882cb053c0b24163829e058a0d9c181036506ae0c081aa88230f5420841af8302))) (q (q (ReplayFast.packedGroup 6 0x457e38f866f1e75422e24e908aa2bb0154208515b8d2e3f5a8acc3db07ba11b28abc64708a6455624e8404a2a71cb437251518c7a1cbc22f869288b3111c22c514f890610dc7de48bf917e3d847de48c790da231a886c5d722194536029865ea2970e7c1dd4443888a110c0fa4e5f9cbe225a8a4c11b02c5451e36186cf0c4d451632386450a31450e77587bca2830e6c18683bb227f210c42a513d8f661a742d6513b830e061413f513989820fd42385137824e04b4011513589821b4c2e584d90afa0fc488a85190be23e9a899c5550ab213642c4513189b215f428d512f837a07d2896c2f7050d44ae1068284a2530f6c1ef84a8a24f16cc86651258d9a1b0431348a98ece1db431347558f061d543d246b78d6e1aac45451238ba62ca2890c6170c161de288fc2a9036a40340fc836f0e460a0288ec0c102ce446e79785eea23317bc07087ff8ffe229a88bc15d112a12b288ac6870826119a889c64b112a425c888c0af02b9443e2d385a30aa544360b3822f9e5e17aa114c22f069e08a2885c2a922090eae1d587d6a213133425651079cf633442158e88a1171c848455105836a0a0a454c8a90d09440e34c847ea20336742d647bf8b761f643df50ff836a07c287dc37b051a43ea87ec06f0ab10a1e32681a685070a1c1b58282a1f707fc11550f9a1ea07c287bc1b5067543d632181a6990307f46404b378eba1d8459b50f38b6a2172878c1ff051e236a877c4e101ed42fe85f88e4a1db384c3e08e16a1d7062c04d82249067098c41984b8a1d31acc59850e78e960f2a418c83104c521063f08841061920c64088830a1cb0d7416950e3836a0a02870c2b905a5437e4168262a1bb193432487c4a1b715ac27c50d983fe0a4411547bf8d7216ec3df48938b76224a10bc35d042e0b4a86ac35505a9433623a848aa197134c2af8530a17f221c27c50bd83824032441c7e3110542ce36886c50c4d42be1c087630f7542760cb82bf05f142260cb82f8a0ef0af417e506d8b4612ba833c647212d41860dd8334a0b7169c2574dbb870236ec3dd41698746176c090878902d20c3c421880c9eb3192c2024f0585863ad626e80f69d67216c46c4ead832e0bea74bc4d90aa13a163b087a49cdf11d425c4e3f80da008a703c2f10dd537ae7a084b89bbf158c2f74dbb9e0a0b526cccec510b935d62dc875b0f7534861d482848a0314042d64ce3823a0c3a640c1a9050120ce419888098ff19d4330484f909e23a2473c7eb0f5121d623f85ac8fb3239c43a848a8e4b14443754221836a09fa026c7fb101d00a62288dde804b01343ec8221004a338c0148dbb02861c92014cc7f005238fa63fd0bf044100a6014806b004a338c06d90891a411c967598ead0e4a4272424c665035d20be3bc8773057a42f23ecc2210fb242fc71f47d980521f64035882e8fb31f64417cdbb0442009467181431d66117c75647d9804a338c06d88491a410f2e07682c8844308841e58dea8ac301ac85743cb8052009467190611c7e036c69083cb00d643546dd43cb8052023406690b30ac1088601480250316088403681f703ea0134014826f00d636ec0128ce3027e050c6cc8eb30796416c3948605056a1f641c981570f8908860128ce31d6a20bc74b84310cb201540148c7f1a42036c6408e07044220543828fbb0fe61044292811d023e36ea640c02519c6036c8664c7f804a062c0148c7f009920be0c58029009a0094037882f1a4231fe046906d03ea09ec0674849a11200a2417c02519c6036c02680290e5600946718e3f04de0344756816b21b5088675a802519c600ac44b8219044208543188193009a00a471f826f031602dc3768c7f190206a432d81f7105e1c1445886850e160f2c15a482f8cb6014c79f81b105720e84131882f10911cae0378458827b05ac09e463789e618da259c64f08a60faa014c02519c635d406a8d2102a639bc6cc802519c600a4259404f9eb2064a014d0671d6a432c71f802519c600a483b8e071aea013c02680d51a423ab41e586030e5641c474284cb0c5e10dc24080b31f7a0ad442f824f0e0a3cfa838c45320e10fa632783e8a0cf00946718d7503d6419a86bc7470591433e0228402a0ef009467190cf1ae9419e06c8e3e9edf18c48334f698c9e012c2044d9d8122367275bc69f042533d630e860d0ef1320e31886550e22397c83340898e16132a026c0891b760094671804d1a42035406d8ead1aea38fc0b58f6e81130094671804d1a4202246f580db20ed0fa602590968113022475a8eb7190618c432a802519c601346908ead07d23a5c67a86850e2238fc38581431d66180c1e887d699eb0f540bf8051004e22cc45888171f76225c2088115013a1f721f4c02519c6435c0448eb50c62320c0128ce3009a34840138eb70caa111c1f48e850c061334263870b09023c2a641ccf5190636ea67ac0891d6a00946718ead08623a5c21c90d8990710940448eb5004a338c75684311d2e10e475984371d0a320c09f8d990a1e180c3ef8583091e126c29bc5370a6616b21f4c02519c6320c06a8d7500de180c7a48f69098e14dc299848f0b5901360448eb5004a338c1f48425086210e421b8ead1d2e3acc7428045093e4344201860b0a1e33d402650db9b76111c86bc1431d650fa675683e91d2e009467190d71b76054c6cc814521b3) (ReplayFast.packedGroup 6 0x3b9c1238773030e082439686170c464b02961d29303120dbc15f919b1dce18f439680b3014e1b8430f86152583008c0418692a57f019409952bd8d12189a95dc1191a5d4ae639b8e0ca56f0dbc1215293832e0e3401d80392525472e2e491ca834b069431f82faa56b0dd42d58098a56719a43c952b189ca16b2957c6f716c94ab61708374a55703dc2d48374a5530e340d1810705f14a8605692a0a54f019409c5069855a41a2952cd43194e0dd2951c1c305014a861c68153014e48bc17c529f82a63b9a94ecd03196203546a3529b83f607cc0338ff2a0c304ac83051b98da246e294cc0ad04854a5e3cc8edaa52b046418752939dce0dbc17c5291810215e40a6528f816649fa8f9c5c923e54a362228550a5170eb4103838d032e0d0c0da82451e061c740f9528987360eea943c0c10bba0132942c2bf01d60be2941c37d0f754a0642883bea4af495c112527f832e0abc123527d817e038293dc2af032e499636b8246a1f743ec1bd882924c949e68fa80c11dd149de0ce82f8a4eb1f0412552738f820bfa938c0b701c149be1cf91f4a34b0da41b791a4a4db166c2d384b0a4d70624917506d8b3241b2934c7b304160dd23f7c7ef01c5499e059922aa4cb214c1de4ee99dd2203a931c40d096d498603181f0a4bf0e940b3525d857e3b5a919c0c92465496e449884f23d549660839110a4af062c17c51db817e0e948ed52558b3a057282ec4c120b9494e1f89130a37f0e3411991bea4a3092c3998242a203056c0599100a49f1dcc17e524d8202041c011524b8bba3eaa924cec102c1491e1b78280a48b0e7c8b5919ea4870fc425652418ea23fee1c78ffaa47f3b040b351eb8b761ae48f5523d871a0dbc1708242a47704740a452398e0a06b291bc36f06ca411a91ac36f06ca0bea919c0c7004527ee582811b13f5297e3588a5ea46312c422984aea45f0afc011522d871a3b5c77982c10c4d47362e283f1239a1462418cd81074a20c2915c5cd02b948a63a88300a44f20140a55225836e032414147ef8fde2162911c47908f6084a910c20d0511487e0228470a08f3bcc8238374a43b2bfc06089faa437025c257521985260a6451c521790a63b148cb48db8532236a90ac7a11a9d484e0cb81f4a42301b40fa520f85820dd2906c3db07ba119a905c2c1060148262e4815ca40f0dd4779820b0c4d48169028ab10182279a902c0bf0186285a901d16b1f5548067718fe2a3ff3b041db51fd808a10223a4c7490c4d47ee238846700d23c9a8fcc3f1095147de0498212a3eb03042ee816685b70b6c1ba51f3821605728f8c38d0b9a02cc0ae82ed048d47be1498f78a3db15a40a551eb814643328f4c4db0a31479e05180e0a3cb082c86251e382a612c28f0c39b1dd5477e42d83baa3bb1a44154873ca3b7176c0b351d9872602cc12448db86fa224c46d88eb06ae3b328ebc3af06e94756157819723360be28e9c1110295048609085db02c947461c68197055e466c18051cf91d6216c1df51cd8b4e12a28e5c38d021602cc0ae51c9833e07ea8e3c28b05260a645628a7d032e47161038ebca3870fcc32851c1833e189a131c263105a21428dfc15305f146f623081faa377065c0fd51b9871a0a940d291a3840e09128b9c6fb0dfa189a88bc5cd222d0c4e2148312a2e31ccc8b9516d8cb645b288ec5d52239436e2d890da842f0dfc10b506f806e41ba889c64b2225452615291a29dbf174c76f50d380aa45c2863c5db22913ab61c68eaca16f014c8695015806e42da7efc0f12029135e02c8fde82a30f6426b408b82a2022a857c037218d21260308848a0f716e48574637886a41ea01ac0350c6d1df61ee877c9147017c4514ed586fa3b52738ce710f3a1e84732518b8c92462a8c4c2e52311410632590409f9311747e4442180ea10826eac04b1ba946de3d783970f8a1b6436385ad09be189a8dac5b30bd943968728224a36720048298242a36306ec03181f4a35f04240ae51ad836a40328d5c37b05320eda35bc6b30d6d444e20085cd222546a671481431b41469e8d186270f620b0476b51a5857e38fa8d1c1b90dfa3c0a8d0cbad0b593c5678a8164809b059c02680e2a33f176c08d81649dbf157476f4221875a08828cec4750b6e165a8cdc36f06c646660cb82449c7f0a04142808d1c7d465e1be8d74a32b01b47f9519380920bac833519185f204047f1518f832e0abc0fd518d87360eda8c5c0430482069a251c495094616b2189c659005a18bc2b885691f262192188c31306aa0c4237cc6950df1462607690d69e7f014c79f5041809241027b8c0651ee12ce62bc85770ad22ce28c3c53d0f29461634b91838ce21bfa841c6452105460630087cea2ff001c7a3440f881e06ba7d2c4331f49207631d881c9bc318ec01b8de09b7f01846df48e380c2238a6f0c637059e37828bec0370c7606428bdc06d1fc93f8600b8fe09b7f19946df5179808607d27f4c7051f763fa43f951778c5e3ef28bac43f22e93c9679287bca2eb127440051738f82219e1e687d08e0f1c1c0c8481d806e431c433881d032145c62158fdca2df09bc068516d8c561a128b5cec1077520ae4158856942b0c2c54749e593ca030c50a51698332021a8aac647007e115c8aa5167888a1caa8b2c2430dcd44b6023912ca2c7199c37f508b8c8e422a8b0c61d0dd1)) (q (ReplayFast.packedGroup 6 0x1bf437d8b0f160a47cc3b8876922e63f847f2913a960b28b493b921c845b05dc1c781a514fa08941d4822d06de0b9492c8b0522f647cc81986451a1945ee142917b05012c161b78285050201b415f818913761a9435c8b550b9a307c86291a524c108b60bb838f1376069453e8225075241f45e1822d021604040ab8153225a2c1496e92e70c4a184c3b952e7871e41f4011820d06ea48643228c2f1762086c60152dd93761a9435c8b5524c2006c96dc0cd22754986011820d08f64864811c64b09612c160db9261050508b61c781a514fa496417c818b03064bd411283a920fa1d441c19219160a07f43dc90230459496604d80a302ba17345aa4b05844a0ea41c7907d25ea0be40c19219041a2f0c3a881a502ee29f41c186a50d722d542e6815d24b2189c3b48b05243b237c3dd85b916e12c163a2874303062c1401180cd01ee0a0c08881d10e7a124c7d885d1145a3afc93b921d02c52c160db8283016e2314031806f03f21a442c48555145a3afc93b90c7160949de75f924b16c9496634481b9050607e490dc0631fc948661c78c21050206e4313520f8c921b8a902c1b9050541f63d9907ca38709cc19b500d84e240328cac4d90afa17141f88518a0af0304774924a9f974b4c1414f6b825604940114e6b9ce239aa75bc68f0999338e391871f22e6067c8e18fb698431ec49074be98b8a3daa12fc0931d6d089612f834304492f066578d4501aa34025b5c57116d5089661087d7178201e456292db03fe308496e8be90b9e0694529839116560dec8d58853105208943e286a50e661cc439690fb044e03540c58fcb1a8a46540fa4225a5b62b1496e825f034a2fa46108bc1165646ac42a87eb10a620a41bd870b03fe173c529839105961d443b782f102ba026c87d82250c6a00ac0c98817116602045878b710ae21ea43d287870d092f0696d8ac525ba30845f485cf034a294c1c887d7165646ac42a880519c61f1497586a521f6026c05191f302ba2f045a34ce3a5b62b1496e825f17d230840d28a53165646ac42b87fb0b9e0e44178815d01364b9c06e4c21879e097a60fc5cd071e49625f4d2f711ba097a5e0c57117812c8e3a18eff0ee52c663c48ce290571364290851d0afa414a12fd3090fae0694529920525fe173c3d7838f158a4b6c12f82bd075e4c141ba8be90f8a4bac35287330d82415c109809325c2161458c839d06f64c1c41592f296332c8c58c85710146340a5f4c38f25fe1ebc902825f075e3bcc15e8375158a173c98481a514a64b6c0ff87d70f822cac1ce837b260e214c42b88290ff648640ae81070202307c39d906116ca26ec06191e70046486c5aa4be789c216b25e1c38f020e49da12fc38f25fe173c98481a514a61f5c12f87c50e621ccc7064bc181f2053212fc1a52612294c56292dd25fe481496d8b2b260e21543f58851105a214c1bd81ff0ea21dbc5878b710ae21e945f38b6501862f045e1825f060e1f825f3c0b702d6097c183830b17ce2fa43f04c1f98421d4441485cf071e307c87687e1056e48640ae8cfd225a088c6e052f3857a4bca984c17724094c1e1bd83bca60b1dbc7fd5303901a20140a453018ea203e477052ffa40a4bde0bb87d2a40b05f497b920501a20f446a152fd9d8a35d297dc8df0f754be61f184fca5ef069453e828f15894bd617c864d05f914560b78514a5e70ebc978525780e604e290cc38f0136054c92b5061875e41828ebc2bd23ad294e90c8a53153920c60ff8830a5e30bec1ba818b03fa089a8e0c10b1ff60bfc16091c0a5df0e0c6ba52ed83e607ec0338f34a447488c1ba52eb8b964baa529c293051e294a975c6d30f894ba62f08174a5cf030c5b252e58b8a12a2971c6830e354b862f0812f02e94b7e33a8792a5bb0e8458748318dee20c296dc1a514f94b4e33b8792a54b0e9451641a5834a0e342e792d30f8a1b5495252d3832e06941c692d30f824b4296cd27f0fad4b5e3fd80e4a5a74b4c952d2a50fad4b4e0d286d524fe026c96991c7077e215c3fd8ac516ca4b5606180e0a5a74a945954f158bb63c52968c20705420912967c66703e54b3636a87d6a597034c33d520182de04ac0929200a59320140a652c787460132962c06300ce09fa960c36f05c6091295dc0d519594a960d291bf855a0d1c0cb91bf0f8248d494f82fea37f0e341568347032e466c12291bf048d068e1c681a325314a8630c861f0dfd4a4e2dc87b6a0d303e40a341a58fa60f143e983cf20d206140d282a3040e065c77381b713764a828e8cda9196e04fc6c5519188523322834c1a505463c0c1a3819703e61c8c3e74b0b857a0cd2514c3cf0fa5269e0408579029506960d287d2927b054c8e841a5879e0692404c46d098d06963e9906917020e34960819702ee069415e81bb1d5a0be43a892a902a6042c0ab81011dce091c1b98fe30d4a41fc49e89031dc6269c19c80bf0ba216e4088816310121eda0d2c197030a0e348c881fb0cda3cd400b806d00e24a4c17c81a524d2054c31382470f621cb49028a2915224aec4f34a29a54a0a5c58592bb14514a4e0cb919103f619b479a806d06de466c773872d016648142658d50a323065c0c2838d00ce4a4c79a861925423b9c1b79190834b0e340d252c38ee60bea960d069032e07c40f99293032e0e349618ead05f218fc0a9810b0202) (q (ReplayFast.packedGroup 6 0x2d465a88a78a5b7006c00a92daa6cf0e541ba536581e616b29b1c19b048d4d4e2e284b126a612ba9b0c64b0ef14d7e0cd81f2a57b1a3495e535d84861a5c32486e0a6b7006c00a80caa6b31bd433f8718a6af025423f53558032004c067535387e213329a8c7611dc12dbe3b08b6ea69f1a94123523b8ad248ea9a6c7470ee94d2e3a684e105914d2607c82d0a68f0b1419b534588c207e29a1c2a1036a0eb4781534189c61d3a8a0c2b922814cfe1a481f2a67b1ec41638374a67706640fa53398ec616e407f8dbaa66f0a5c070533583361de2999c2af0fad338e15c8ce2a6633c74737532f830606140f9532d8c1a1c22995c20b0e114ca60cc80b1048d4c9e3058700a64b0b0c19c53238f123b42990c39b161d4c7e08d81488ffb1ff41df52bb9d7e4aea8b1c1f322c607e298ec0c1218d33f61e78cfc8ebf0a9c14147578eae1d7c304531b8ec20b5298cc66b0c4d09963a88264a62f010c0f853158dee12e2970c3af25c14c4e3a191210f250d7e41d835ea61b06d477a52bb90a246aa921d243044149c61d1883f1d7e0c340b081a9016e09fa921c36f2359486614c83be84df09bc15a51c7873646aa12fc27504bd458e01e8286a2a30c9c13f426583160b4a130c26506ae098289fc643048d44ee2609242a1db0ff43285057899a03a270ace151da13ede0c582469c2b44fc1db4121874604826dfc0f10591338e1db8ee505a52c1631f8774845b2c3c3c48b76844b342465b80d51aa1069667e92bb1a8502860d280a10fad069611683910f5e0894050817d07623bcc2e781a505522c1497587c50d9a1b0438f92251b7e338c0ae8107020226ec89d4ce382a6338a6dfc3b106de0afc1429219001e4c52671c375060208340ce80b4960b0284116822505520e443d7817d07623bcc2e787670eda1f0459591c713760efc8b988570ff62c140ae82e51f6e411a582c22d07221ebc11280a102fa0ec4779876d0ece45cc3e0876f0552069404d8b05115248dc82390c5050a0b7c1719035262e1a440fd4b05855206e4938828292071a5c33986fe81430f3c05048c99fca01bc031846a814308941d4822d07221ebc779930d01420af41ba820d0b9e05dc15391ad036a2f0c19b89bb11920574080802319c604c46f148c9844a06d44dd82bd066e2f0c11683910f5e0dd4106907d1de6054c17e88a9119219bc0098fe50505232615e8023115219bc67147159aca345406a8cce8c730bf402382fa814308941d4822d07221ebc779930d034a0b2c1e885cf14fa2c143e286a512060dbc160871502ba47cc1708b7f053643b467e93171b82028c05084250c72064c5aa881b0db21b1c7b08fbd1c120f6c313921903724b3a38ac90305820dbc11683910b9e2c143e286a5034a05dc53e83d1044a0ea4986809b02a60bfc0c58b7f053643b41148829119245ec3768ef726261c52481c22d0722173c58287c5034a05dc53e83d1044a0ea43d78ef3261a4c1483e837505fa2f0c106810116fe0a6c98b8903036e020c6df8999a2c607e2481c0cd0046350c48180c1133136fe0db8083050632b40fc806b0d16367c70691510286383a582c1a5045a05dc53e85cf07a208941d483910f5e3bcc986876f0f822c141b782bf05ca0b8c0ae8b7f0536384c98b86b316aa02a460f917b2542008c0db808303e12c1611687c10eda1d9c3b781a502ee29f42e783d1044a0ea41c887af261a093c83e837516fe0a6c7098b050136054c17c9317084a2c3c70a82730dfe19c46f68e0b1b7e415c5164e159c2a1c3470881d10d160a0c7f08fe4a62f162459a8e0ea62b05cc7719232a6271e7470c4b0582ba44b458253118022001c05a530f87221dbc2e387c4a61b1f24116530b88c61332984c73b09594bfe21290ae966b15e42b88b34909f12244278892a5ef16840ba52f38c3219bc910802296a31ae45a8422d845a1f4a973c41308dd4b7610680a91ee508b61e8822ca56b07f4144422d8fa60f3c116527785020a0c1068ec29447047408c8a22a4c303e40ae5259900a203290ec57d09b23ca61f88f28a38715a4707513b804648cc10692b4a0671914371422d845a1f4a7dbd0bd020e0404919912b05060714011422d845a40cc3e7838f057a0bec0c182fd044a0ea40bb89bb1f6e1c8c0da91ad033e0cdc0fc91730f1a40927dbc2bd19c63eda819c7cf044a0e3c1d4822d206644ec15e907d0e4626ec8e191731fae060c0f951c3844a19348d2c1b503e544ee15e874323863082819d0330f9d42f60c38185050140ce112822d057a338c1d481771f6f06d48858281041a0332671c1c1217a01ac141422d970208b43e74b059c2637041118cfc845b08940bb81a514fa26ec1168b0520662d5460f8fb703120b046714fb782ee0e3c11283a9034a29f4582903316aa307c2e687230e4e1c7c4dd8ffb05fa0bec08081530306067c25784ad19c6425c23d8c21004609cc04181f8960b05dc1c789bb034a29f411283a9160a06241b782c1050a0a0403681b9019a3f947a6800923e640cc5aa85cd228e12bc25884c10e6e0fa47db50339126496c46f8aff24ee285a582c38f1376069453e822507523fec83e82fd05f6041c08081530306067c90c820d004606dc141806303f21cb43488737212e12b45aa80a30d723462116c177071e26ec0d28a7d070608941d48751045a) (ReplayFast.packedGroup 6 0x2eec030945917be305c12b944d18c1305e0d6830511a12f7e1b987b106da093c14081ad0cde0c14a21879b18921504317886518b6139c2a484ed17be3d446314bbb839e078ca2a800103be308ca1f88b311160dcc1b6945b050219bca218c0f22ee19bca218c0f1822016c5dd80650f661ec40c1816b1fca033437f8ba3003a45cc2418649182d516e608805b1eba2eeaa2ccf5500c22f22a2bcc3900c23032a2ad45506e20db40e781e3066e2312a2ac1cf03be078ca278c230e0a30347aa8bc4a8a719c438454518f4230f2a27c1e303be308c45881e3039e079ca1f8c3ea89b19bc38454438f661ec40c183db0c9e189aa1fc7b30b5616942cf8183287e0f74a26864f1f8e510aa26c7b3181a30dc32d90651e42310c3859182a88f31ec8328c50a87f50fca2394490f5e30dc790870b1876512e30387cea893196432d8c10a88f1ecc3d8818307b6193c313866f2887510ca22c7a1188d510e61e8c47208651063ce8c44a87f30e462186590e224194342862b186e455662091551875317662e8c4f08562e62a1ec62f0c5a3152a1dc21d032150e6008847e99ef087467b54378d5e3c92a1ac6670ce607d2207c65b081d45461b79150a86702fc9d64831818a20c2a18c3830d623c929d6c5d70b6a4eb29d7c0c1275d3f6e08c93031f553b8631d8ee0903f018412b865f103e0a7a45fc6651fb522be2418031117e22ba0cac03703292d262d3859d0a3129be53786b916913f0e2ef8e969dc33f0c1f747e98b62174c3f48ee0a85f04641d1923ea85b170c0ae4ec98b7a15ec7644ddd8f663772a15d1df114d235646a9282a8531c5c46588a0a84f15dc2f754258776508e9d18858a84319ac81450c58d8e4312a0fcf9f1bbd507636c876b0f89506e1bc83ba9bd703146f550bf8ba6158c2f54763a0f61d8c85f528b854a4a2a189c05506254d061639340a83300ac07451b78b9e46da08fc06b023d38fe85e8e3ea1cb0dfc8724f258b6a3c9288fc3ad223d505e1c7924d24d60c02a0ac39d07362a5271cce051a8235b412b8d469c0b381471c8df0a8270e0c3dd54118bae174c513540f8c9610229e1c39f233d4eee038900aa4bf02fc92f4c8b9782036406b8c8aa53b4f0c2f651fd8cf2189a674d3bb1c51323694e8c8d1926036c6744e4d894e47f265ac2110d4532ce659842919693916722842b1c994eee9dd8d64a81b3a0c9f9ccc527e6336a646c0d701b23232a05c5a70b3a1472a04c3910f89501e1478a56a80b0a4c14c8a3ea80717bc7cfcf9f077d500600c800b01694fde0c193f6a7ff173c3e253fd9ed211aa9fdc8cf03f147ce1c791f29fd713747f553f98102052a9f8c4371cf13a4e3c985589d074fc4741842b1d254fde0c38244a7eb4fc466293f38852332a9f8c431086e39d29f7c5b50b6226aa9d4c38f249a49ac9d453ed87221ebc2e7837505be1f1268cc21d043634629f5c0db1a154fa65d680db172d4f9e3448f34a097191482586e8a7cb18fc32182faa7c70d1c3e953e186fa0dec4ec4db98f1236e29efc3a70752233a960c38d25814f761c888a90f894f6e2e584a8a5630afc95851618c1e4582958c37105824ac29ecc38f24d60bf417d818324994f5e2e684a8a7ab060c0c281f6a797060c9e553d385320a4c4874feb857e3faa9e8c6130c421ba29e7c5d7045e058a284c77105f514062848500a79b191c39e5207871a481a9e5c18503e14f267438e990862333a8fec64723f94f1e1b4836106014f1615f8300a7873cbc0b2523f8bae08bc0b242e7873e48fa16dc2e705b54ee60b580f6a76b4ed49dc52819d7e4a029e0c06b00da2c2a9dfc37b06fa24929dec38f245f3bcc9178374a777036466753b993a20a3c4ef4e0584b209547024e3984ba38e29dbc6170c161dca961c18303124b0a908c06324214b0e312861325853bae8cb837d1dd54ed614c829313994ece71b93b19a06088c6e453af8bae0e7c9d6c5ed1e5e059a9d5c0a322312d2e2da85b30b622d2a9d4c15d0046166c07b53a79aa6036465c53a585fa1d0c927d2f5249d32c66d18cb1027e36229d1c8770bdd4e862bb87a6a73f383c65681451b091fbe3f783bea73b354c65c80d51a152a7e5198383153d1efe35c83830f7d096e1d2814f04b54e6631186110ef14a569cc817484b73afc41f884702c2096c1864f078ea23c1a511c1bd03f127ee51189fa96df0e8c94a4aeb8c9a1dd2572cae516de2baa572c75d15c94e4e6538328a6b74d6c9c98626a73719240d35399a7220dd294cc19925314e5e2e4851aa7230cac9c84e15873638529cac009000e03323a4cee30e9216b29c9cfe1003a032a9c8c0f1271f1d2c16452678726499a938c11924e14e360a3925902c146be2e48393015a46ba9c5c0711e654e263fb80e2a70f17848244ae58eb62b929c2c37905a90806100809d04554e0e1da817ca703011c121537f81f2062c168537d86f20dec523537b86fa1ef29bcc4df0b594dde07f82d484a309441864fc78cea3f1a9bac77f0f494dce01e8fb8a6e303fc770532d8c164cb294ac80d10864a529b7c3a3161d4db60ff837f0fc14dae36b91d8a52b0ae494a536988c2428a840c6170a753c1e07c82d496fb202c41c82d496a7002484042cd90521f84166822696a316443de4a7b9e0e1a5c9934a5f94be2d4c53d86b316f9297e5a886af14bd))))) (q (q (q (ReplayFast.packedGroup 6 0x2ebc338866f027a2f246328ba9207a02348228bec827b510c5cc865b1eaa014c32f849d1162036c5d7866f1f7606c41828001117e04f43f384b30f122eda3f3cf5518ee4fa45e6903d011a43045f7413d917e149432d87e7028a375c5fb8be3027a2f5a5d7cfbb0c9e2f4c5d984b321a2023463a8c6120d61f9c0358bf2893b014c32f94430c9e012c5cc811f03ca077400087b30f621ebc5f08baf0cde31ec8ab849d18ea1ba43d1921315d632125d7cbe100a6197ca218bf10ce22eba5f8d4430cf645d463d4be18e2645b25d7d4431e7e093c33d872701a52e6608f81e500022e640ee8c2d175e03645e74baf823e07940008b9903ba30b45f080db21562eba5f0c11f03ca00045cc81dd185a2f8406d8bae97c3047c0f2800117322f845f8544185da375298cc3cf0f31453e3d9837306da19c4395827f0e114256259915704912f8609f815317c1155e7dd88bf0a4a155a09ec06b01d604f27c7c7b10f221e4c29283050f353d467c3856097771ebc63f87cf0c0e319a3cdcf09117d15062a0879089db1ecc3d883dd263108e61ee8fc683c305145ec411f847200041b68371171e30343cd8c372886047c61c84ed0cd619c419b8c4703f230fc6219457288619c4621866b187e194c0298bbb03c131063d7879d28a2311428693b683c3510c3358c3f2882310208fc79b186e510c0008b8f0816047c61f81e10d1219a43338c23188e5154412886d1bae1c3663f8c3c823f1e6c61b94430ca600045c78c0d047219f40fc870d023e30ea620d16d18821ccc7a8411f88621ecc3d7811f22da310411d8735241d047e218805311621c147dd81af0822093c2928f8f1886238c08f8bc48e1b1c2c7a88c410e1a310c61d866f188e1ebc8c094508f3730340008b8f04721e6c61c86650856453c0fc8c3f28ba310c4718bc528b601ac215866500a64252a2ec62f00022e3c215805328ba103c1278f8f187551760008b8f062630f43d7870b187618043ea82a701a5453e0008b8f0f3630e42158c0d06e60db40c181e10c86308c8a7868b0cce0a0462182571545453e6118c0d0f660dcc3d8836d0c4e453c1408c4304ae25228a7c72325411e6e3d987b103060f743cd8c3f0c864c623cdcc0d047200045c784ed188e198c1b8836d066e0f7433e843703f21e6c3388c43229e516e79094578e161c347a88c40a29f014c5ddc8b10e0a06bc85b824f17751e6e3d987b10306189c0cf945689db1ec42a686750f2108e600087b106da0dc419a84ed03c22e3c6068c3f17d6196c11c8c4728b6517461b914f1fd230e433a81430f3614f461e514f8f623c843858f511dee453c6204fe98cb6014c7f4545d80022e3c0f08c3f28b6196c02987b30b5616942cf818307b6193c7e38c3928ba3fa67f488b0a8bb510c3378c43009600045c781e1187e516c3d887af28be3114a2e819715d5517e32d862d0f461a1461e8c3b0e1a455c620545d9baa0d9c3d78371225a050c61e850d2749516e21b8431186e30e433a9442847300045c78beb09da078461f82390f3a3114896813f17b9515e3d887af0f3a2bac622423989da078461f8c0d17d640f4410888b00022e3c157823b047231045d38027186e515ca20c42508720fa461e850d2881515e3158c0d17d640f438288b10efe196c60b868528ae453e3868c42804f009c315914ea8b314343b94f518f661ebc7a854578f66460a959cc5b189a31d433894429ea308ec9074a8f886210dc62444ed86e20db419a80010b4a16a40fc81ad09da199c3358559188e0dcc1b6828106e20cd46118c0d17d630e4621830b0a5a2a3a276c18306e20db419a800103f2190c0d687b30f62510c31381f909da0f741b8836d066a3d444c392b328ae2e7c632842b18ad515e4b3830b17d54ace5c58c110856303a7a8c69118ff1ebc30287ce982f30345f58c39114a311a276cb8f17d6050c61e41df83be2e5c62d842b1899077e0ef8b91085e31220efc427086a2e4a0d6c7b1256500060e781df03c6000421281ad09da305c63f8f50a8a7514c6334f519ea20dc41b683350b4a16a48aac5510f293d46212803d06ce0dc420394590c9e0fa4821850f05fa069c2039459084a0dcc1b3915518761a947a85455981a310ca2b865ea05714443b94c17835a000421281e3182e40aca2a9459987210a461b5455807a0d9c1b8864f07d21014821850f05fa499c0d3502ba056511462d54538866312a547c257151d513e3d787d0a87f130c3cc537398b210a4625502b885a30f27a8c3eb0491305e0008069084a42ea5efc7b328a513b6000842526e5000600081ad83ce078c61f4001a89e1c140f181df0f66308c00084ed0cb62fac02e903d035e197c6218c47049e5132000c1cf03be078c611943f1166222c00086530cb606b4a24400183be078ca278c230e0a00042768f55035e06c4127830503c62eee4688bc489db073c0f18c0c835b0dc41b681cf03c606b419b83dd007a1ecc3d8859f0b52060ca218627181e19340cf8c1b006a2f647b880eb0a7e40aa0d6cc010896304a000c1cf03be078ca278c23287e22cc44587050f6616ac3d885a50b3e060c000945517760f7433a84070a9a3f1ca21879b0c9a0c140d68c15181e13b460d41ad9eaa06b412788cd179a2f1c2768bd49777515400081cf03be078ca278c23287e22cc44587050f66) (ReplayFast.packedGroup 6 0x181c3ea41e18f5e46020d9cb330dee2cfa09ec7af0c061cdc3e7411f972a10bc63340e7951e2e4c2148b9080eb2e542188c58806b312c633842718b100960c0873f0616182480d81b28003009400084251e6e0c4a000c035004a073461c8025039a072c6118183004a04f40d0819b0c9a078400081cd187601d401281d101cd01d603a8c45023e41943d18c4308b230f20f0c1e1004a073461b41e1806a00940e6818303c10c4e01a8025039a30e20f0c64f187204f63d987b107ba47f2000c025039a00045c74035804a07340008b8f004a074401a80e7839a30fa01ac025006a510c33b81cd1882311a01ac4310cb200940e681cb006a308c61b8c450626039c0ce8197023e3c843858bba823f00b4459888b22ee120406d80d9174e3fdc5e240e78f621ebc5754035804a073461b8025039a047c218802d06262f5c8bb803509d204f445884310cb201547dd8fdd22ba176429280e70f562e14623919d1146201c0a440e78f62039a09ec6591e421c2c386411f886219643d8885f1f7645743ce8525188e039e33b8790804b000408f8b99004a2e2c09e8c0f086e0784a248c110626305425988b31116039a259c7af1e42304c385918081cf00945cc8001171604f46078437023e077460584b301ce306a0f0c1e1182a12cc60d849d0f3a307224ec7b1093907861ee87b30b5616942cf81830f4230747e3864d03c1039e01a8bd902a6039a0f0c7a3183504f6012811f03ba302c0008b8b027a305406d8ba302a6078209ec64f1826114c1f580e781b62e8a025c7b125bd009602588b10e0a000408f81dd004a2e345cc84b3173a1e743d18b9f172e039c182832520622e22073c7b1230e3bdc5c98eb91735012e000811f03ba00945cc87af01ce2e442598b9d0f462e5c5ca860127c6012a073c001023e07740128b8d1732196c0738b9d0f462e5c3d8879d173e04f42148b93093b19d429e8790827b1ec43d78f2120ca1c2c5cd87d1068a3bda073c4b3023d009608f84b31732039c38288b1027a10c408f81dd093a1dec5f080db0cb61ecc3d7943d0d0a1c2c012879d176a2ebc63e40259732039c38288b1027a10c432d86850e16014c08f81dd093a1dec2788be1104a036c43688bf0a4a2ea401287950cde0d0ca23918b176500963d987af004a2edc5d7c241241d2ea63d986ff1f1e321a3bdc4310cb612cc3bd449d973204f421880e70e0a22c432d811f03ba12cc24e877b8ef630ca24ec11f1732039c4128705116204f421884b310da22fc29280db17c212743d18bb5175e2ea224ec11f03ba16ac2d2859f0b522f4c24e8c73231646825e9d44308162e6408f81e50686065c5d787950f3a19ec012908b18e11276025849c9753462c63e449d98d6462c5d5413d81ce1c14458882111162e6408f81dd0f621ebc09e8bd317b6127432783db03062ea25e9cbd317b712cc5ed8c25185618dc6194bdba87a196c5ed802d086e2194790906517c215c43858c7518b646146394bdb98aa1e8c6264bd78c5e10dc8434bd38f621ebc24e8bdb17a62f5c21f8c2697b745d463187a318b52f5e5e98425087e2f8462f4bd38c9e0dcc1b3859f0b520fa41f5851d0492510209ecb99023e07740c184b3027a0f6c3278ba90096114c1a38bd297531ecc2d585a50b3e31646378fc71f9d04f608f84b301ce1c144588b9903ba50f409e8ba9179b10dc6254ba98cb61a143858053185231642788be118da4614635413d823e12cc0738705116220844458b9903ba1ecc3d7813d084a111c6138c4901b62f8401691771752317c240864904821ba209ed43d027a10dc84384e711a3180c2c4413d8f5e312462a879d18ae18048c383450fa5039e0298b99023e07740738425087210dc218813d179a0d1c5eb8c251892197c4684bd780a62f4c6148f550cbe155a5e9c801287e513a5e6cbcd184a012c6144bcd9eaa197c2ab804b189223468a78c528097012c6ea455798da31643958bca8097012c1b98367212904f6615865f2565039e08f87b10f5e1274029811f03ba2e6409e80e70cbe3d5432d81b1060a3cfc1278bd30aae32145ea8bdf18c623447f48bf48aaf047c0ee8b99027a039c0298bd31166222ca1e8f3f0cbe196c0d883050f5e1e745e690870ec21d6c149855697a750f432d8685052e3cfa5e6c7b118ae3bdc6294557965e0d1c57840e78cb6014c0c08c25096630cc3bd862f005a0f4c459888b22ee421c01a84e717b6011c176810f01ce1f7404f8153174912ce3d887af093904f65cc811f03ba04f4259865b0ef6155c619477b8f5e18b43d1868518561c2c3e786011851155e32787b10f5e0bbc3bd85170a1a2f6c0a28c2a8967510c32d805303620c144588fbb179a30c4338866f184e30d481e8dd717ca30ac2ab8bbf01aa30a42598ba4979b42dc5df88b11f76193c1ed865b00a606c41828f3f049e1ecc2d585a50b3e060c4688be5207a047461a915d1f8e309a3f3c06f019d04f6029865f027a31b409e8b992886047c3d887af0cde036c63887e717c21e745d78bcd23162bac5da4bcd8f621ebc5758c7c975f193c3d987af05de065c63e8bb5094e1ba23f3cb99023e196c02981b1027a510c33787e718e222c47dd8789117d1f9ea21866f0ce21ec43d78c650f3a318c24ec2ef15d504f6029865f17323d54a218f3f049e196c24e88b101b6)) (q (ReplayFast.packedGroup 6 0x2ea225ac59f0f5e187c30886e3225240aa144c0e703be17fc397898709960f7c1ed87af0c3e184439786e30b3e12c404d85ff096a039c4dd83e122b201e4144817702a623f428d893b0b6217b445087fb1246037a144d09b06e60db42f3828503aa0a22397d09b096a039c0ef87af0e621cec3978911130e2ea449789cb0d72264a25ac7370f5e07862ff87ce81cf039c62c8017003a078425a8c5903c21cdc1e7893908c22f4a49cc00103f512d615580ce81cf31642ff80e709961ebc073861f0c221ba462c80010e5e1cec488898912ee12d45dc8939177d25de00085e7180a30c449cc21d125d24462f3837306da0a1463d8bd1185e12d412c89388e5f0f744888c5e81cf0f7462c872f1792039c62f81e112231cec1ee800117fe2f242f38c6106e60db41428c27043a0964488472f98b21cbc0f083e10bce0f7c2d2859f1ece19741ed8bc709021c2c0008bb9027a2f3c2148f0a8e5f26941ef83db0b3e039c2588c5903c20f6c2f384b518a6005c260872f085617d45cd472f818205dc47d40e787ba179c62c837306da1ebc30f861107b61b8c397873509820a145e980e712ee030c4994c598bce0f746368c5921362f2c25a89a4a137005c00e90c0975f003c00e80b500020f6c0748c4b175e2eaa844c00101d208746144989933a262435c891ca057187c3d786110dd224646354c5d86e631727f4cc6d096a2f2a2f3c5e71c5726ec2ffc6050bfd254e71889531b0d307681582f88bcf4a8471589730f92272c1c49089132642dc1ed8fe907ba426c39184670ab611ac38f85b30dda187c30c8709134a175423a925b0bce24bc44d82071e3a091425c81cf016e3072860c177019942de39492a0a1373fa44c38bd325421c8c7e34e2ba5423fa43918e2b130e42565e98fc69c574a847f4908913261c8c394871f1c5616cc37683dd07b6119c235855b0bde226c4538f1d10b60a4c14c8949125e081c4d285d508ea12e49d780b7121a08841d8896704fe4a240e78377048938ae1ee83db1c56261c233846b0ab601e41ed8e2d1c3617bc24192d7114138ae1ee83db1c56386c2148e20a11717544d25089a5420f7c1ed8fe90e3e4f5a7f4c72725413c2e31780371e1526f605f828f1a59263630f86111fd21b92493c5d50bd1246648c89bd124e1acc4c6493b927623fa843d4290bdd41ae1ab834b04553176000824481cf039c62e50458ad617ba4d5c00106e60d9c1518244927724ec5dd89aaa07b3a847438dfd114a36d2818c2a318393fa62e586e29fb70de49444fcf8bca4e0a7e3c3dd07b63f1c88384291f9b10c46614fc787ba0f6c7398be31d113e3e2b2822f27853e2e2b2811b247d39162128e449b33366444e4f898d22021a47ec5d50bae23f27acc0c31cdd3d5607f8fda9e4317347714f0f87b60f842e285209dc31594a174e839e5e509a73bc7330f8939162c481de997705344028855077532ce6598e45197539069e1811b260536ee3ae837d10ba36ec475835523bd0d7e1af82d09c4b1b548d14d1f87b60f849cb4cff872e0572666c37d24890bf61c282fc996732cc21884371c81331e1ed83e10ede171c2904cc58b8e146a643c7af0b9e3b8a17ec2bd06820bf2642c37d2511320e15e8341074e0cd263cc0b702c52ede94489669317044409f8175016e037a2ffc98b176e17fa63bc37b248917fe62a87af0bfd318e70084b51a7d316e1518f0e98af264c449892e98ab05ec3e84c498002300c63c8c7b1762320c6174c418c0e119a61cc5df0a9d262e0ef89869247243405f8948923324644c586b91245246635786b1123130de5d18e22986b177c2a84c259c4a37141118cfe983b0ea47e64c1b89020fba607c63528752ebe1118bae97b7005c00e909a83bf2f6c0ef4c0b885238725f2c21b1a3d2ebe241891883bf0f6c1ee81df17e22ebc39b8be497ef4e8c4744be587b60f740ef8be517e12fce0bb813297e33a0c2178439086a39da0efcbaf03be1cdc5f983dd07b62fc45f7c427085a331a5d7cbaf17dd2fd601b8ee097e70f741ed93f283bf0f6c1ee84250c3218440ef93f50d26336a4a9c4f3059e254a0efc6110c3210941ee81df084e10cc3498ccc83bf10941ed8cc5175e077c2664bf1998217de2198ccc83bf2fc45d783db07ba077c2fb4bf187b60f740ef8bef0bef0f7c1f085f697df333c1ee83db1cf22fb62158e868bfb175c1d1929c8bef17f42fb85ac97cb10945f0c6190c221a4a5d7cbaf07ba0f6c5f04be3886e46425f0ccc3084e33225d7c435175d2f7e15e838d21112f6e2128bd297b30a741df45738ae617ba5e9c017001e021a5ddc3a528652ede1ee83db098a2ed63488466976702dc86345ff8bf217fc771495d91f63eac4ae4baf87ba0f6c2178e72975313049064ba78072487a5d1ce3d0a5a368a5cfcd1501d2086c714431b86363e225cec6970d360a125ccc6310d092e5e1c186b10b6a1ef25c8c6450f8240625c7cf8b02f92e3628d8f590a392e2e34b93270dc12e2601b8864970b1ceca254aeba8a2511463b4a8f98c2321c2938c749147309c61a85271855201e30293188fab17943e744e98f5e13a23bdc7af0f9d1cfe029840e8e1b31bc24ec79d0f4631c424e8c668c131ecc1b9836d0dfe034c339827e89e319cc38444e987a21f42259c527183911663d8867706461e4a189c7af079e) (q (ReplayFast.packedGroup 6 0x1dcc37484e7183512ce00080e9189600dc145837306ce08541218897102e22cc8329373086e241c5ca44599896000407487b30f5e1c7c2598b95086e13b410a86e714f640cc240824f18de42bc42f87051e7e1162276c4370e3e000407480370f661ebc40e8897090220545c586e10e0a093c3228f3f18de11663ce8458896712cc00083730b560d9c2cf87af09564592259c5f500c61822189c28b023e00041b98367048a0c4c5fe8c51043a296c627880728a50c4e63584a90626195c32d845998e2116460944a9823e31a2189c6330b3e16ac254800106e60a2c1b382450e260c4c214843701d242245ca8037112e205440c8705117a12cc2418bab206a2f2c26b81d7182512ce14590890bf6075c2ab84d718250c4e00080e90e2618cc01b821d1cbd047e0ec811e8367087c5d0411f8f660dcc1b687af023e12cc0d98312896719ac39587230e021f44153827e862700041b9836706da1ebc0f5891d050209142598c6d000203a46098c6b043a095c3878a3b121e0c4a259c1eb18510c4e34684ec823f201c3d7811f0e4624620d9c7370625047e48b863503de07ac3d785a506e62474381836d050216a42a7811f036612cc451470380020dcc1b382450b5216942a78c31173631d45478703085e2962451cb6315861bdc5bc44b39146103455b8257096630520d9c1b31545047e00787b30f621cdc344868d023e260c31347038002301410e8c7a8c6b245c6088c650cc600045ff87b30f5e07bc0f58b93184e00ac029891d18be18d410e8191102a1c140d7865f049e31843918702923b1cb448cc3cf0fa1245e2d285a9035a243419288070aa124363d886690f21241e03485f491ff00fc7dc45418f620db41b88337066a19a42a048fd80021ec41b387af06e218fc60e8b0491f713642bd851891e3057428d851d008a192c24b84049107003c1248245011a3d0a417c36f06ca0be2311ce4d26c21f1230fc00f0c92456a308c743268d17fe74d8d15090639e20bfc17f0c7600dc441400f801e38aa2f3c29d0e35003e2bb800e87b717943e9400f801e0f6c4b944b58bca1f5a1efc29d28050f6e25a89cb0b6a0f6c7cf83de896b0e5c2f788a710b612d45ec89c4896b179c1df828b05260a644a4892f268638945db819706f2256a1f0c77f1dbd0f7e84585ea87b7179c1498299129224bc9a189670513508c64241e18aca446a007c1770bfe26ec2bb800f0bdd077e2bb83a5223900861d38020803b0d047be401787520a8c781400f91363afc00785e7002e0074066848d134a25246c0890c81cf1ffc2f440218682430a007c1e10bfe1f24478838903c2173c00787c507c2039c30f801d0512077c0108212851317fc1f081770969077e3088623074e20ba010c1e10b9e003c1f083df07b612c42ff85e7002e0a9c0bb8fe5220a12d2007c1df03c2321c2e785ff07c20e2407385e70c3e0084007801d094205740bb8bdb021e0f441e284b5057a0dd4882821283c317fc4dd81e107c24fbc0ef8e4502ee23ec44e8ec511fa130484593ef0aee0a2247ec91712fe4bbc4bc48fb8bda41142eb88fe91e3132c0ef43e191e223ec07385c91dc6003c00e80b502ee47cc2ff81df0c22188c1ed83e1098e178c2be87750a3123ee47881df0bfe1f2426548f183be17fc47e84cd11e205dc07385c91dc617fc1ef83db07c2178c2be91310a32054c3e08f1091e323f40bb85c90bfe26ec30f861107be0f6c37184b102a63c3c68f87510ab6246489885ef1136227475f8ec5120e16d447d87bb11e224741a5911c920f241c4ce931d136524660ef85ff099923f62ff89bb0f9224642ad88fd125d24663e485c90c22188c1ed83e10a32146c488c10b0ee923f62f7889d1d8a272c47dc5c907be0f6c1f085b50706504c3de87510d4a478c29044b5937615dc4d885b1121a50bc4b343dd87a20f3c0fd42b385361c6a0efc92f056612d44e283dd0bfe077c3e480e71e4223ec30880170c4600742f080cd0afa1dcc4d889cb134a24343ad80c11ad50f761ee83db176923ee0bb85e28c330e0c97e44b583be039c79081df0e1612d404d83db07be166425481530c3203a430f86110dc623ec47e87c11e1d23f69cc83d105360f6c4a98e1a91f7187c30886e3068e0bfc6638dda8c331a942ff89bb0316509c44e8829053608a2159c1df01ce0acc25a809b0c32245c4be8f210ba205dc47d829b11fa17fca1389ba91fb228447e87fb24fa24ca47ec5e71136228475f87fb12ba038405b875f836a1d7a30cc8fd0566186430886931f8d23f60ef82b3096a005c2fa44b587be0f6c255898d09590ace0ef83df07b64f5c4c38bd30e5a3f1a0efc3db03be23f473e83dd1d160acc25a891103de334c21589869223077c72b88fd8566187c30891528567187c30882b30dd21f2437242b383be12d41ee83db1d1639f4751842912ea245c007801d016a403a0efc4b51222077c3e4909511f9077e48889190566077a488c92f132624443e486b91395244625a8be091fb245c4ba86b312f91cbe111821b1c5912d6007801d016a0f4430f8611096a1b94497872f0146264a397c5e71a36271225ac2b30d22077a144c5eb113a272c7628c5683bf179c30f86110e7a1f2437440e78bfe26ec30f86110f5e039c0ef86e9051215dc639428985122ebc0efc289096a039c0ef89870d22) (ReplayFast.packedGroup 6 0x45ac0b249778dbe47624bac7ad0b72212a4b9c39f052647fc92f4967841e43124aec29312a5256e268852092a73e7ca13494985264b5249dcec11b0124ce1468fc0925f1ffc07149238ba6219a48ec4e1024e154a48bc0190026003a487c5d724bd24361cb85cf02124442483c39d11fb0a4c7d0461f840e09fc778861f048510ee296843a91db4c0c0b247079bd63602015c02b00a61c1c0d8423f846a08fc1ba474b8cd21d2c0d948bf88f6033a45ec06f1e9122a634b86710365225e9d6834b1e49219e2d885ea883f177c20f481d808a3934204864b0f89206e34c809108fd003e00793d89033003ca0b4807801e481a3fac00f27b91eae007926a8ec7003c9d4470d801e48ba381c00f27791b8e007924c8d53003c7b5465f801e470232ac00f246518d6007922c8c67003c8234627801e48da304c00f1c7d17ee00791a68b3f003c8ad4557801e42ca2a0c00f236d13a600791728967003c89b44a9801e449224ec00f226911660079146881f003c45443cd801e3cb21dcc00f1fc50c260078fd6860f003c7d341b3801e189a011c00f004506b67a3861508fd048e23f8512805301a40914003860e06b4014867d000600041b385a506da167c0d981f703e618141e8817d02ea01947ea83088367000c01483070cfa00040d981f68627428c184c5f502b90c1e0018029035a19f4000830703f6019c2d585a50b3e16a42fa90a31e950c1e30283d10f31086e2dc8762840b00fc20141ad835a00a400182050f6216942d488ed15d5081679b81ac8407216c94441ad805219f4001800103ee06b40d9c063214642d42cf8f18835b000c01481b3035a080c39487330e1630340008205180a300c5dc862b043508165e286310436310a101c73b28a600fc7dc836d06e2080a0d6c003000206b401441b38052000c27481b284070cd457585a50b52012c8aa41b3800206b633e81f2823f1ec42cf87af0b521dd4375864b0a3500be37590170a3500a601780290e7213a2014c02f0052047a0c0c00f27964af208fc7af0006047c346813d8fa205ec3e7411f801e00043d987b12796189c052c66d03e101d60008bfb188a0b3c5ee404f8c7a029201ac00103662fe45d28223185d00a601781db0f5e04f4014872318a900a609e86070052000c03a811f06e20db419b890d02523004032837306ce000402782430f6616ac2cf87af05023d740c08613014a12bc7e480351305060600783730b5602642d2859f0b52008c01d8f4a827b003c014800300ea047c1b8836d066e3004334804f0f6616ac3d8859f0f5e1f3c3968737095e3f2401a89830d1a189a08fc0650b4a16a40d68f570a9e04e4005808680eb019402785ab0b3e1ebc2d4813d0c0a31fc47e87d30b121cb42578fc90a42076c075854117e500a600185a506da0dc42d4802920c6076c19a81ad210a1562014c0030b4a0db41b885a9005206b448683351e6e1542014c1db0b5216942a9802900061ebc03a8063010e00fc08f87372895047e01a8c1680eb16942d48553000601d2052c72d0dc5013e2d2836d06e216a401c81db010e01a40328063066a013c2a881ad00eb0db41b8833517d60dcc1b6827f188e2f1461e8c23181a14ac12a8a14809f16948318605035a44ca017cc3f0007000c1e786070f31000e0008003095200bc318862b06262fe48b88c02805f103c001802f00ea12a42598c13060a0004052811f116622c440b8fbb079e06040278c088303000402587950a4a22fc5ff804f8056013a08fc65b0f5e127434240a5895200bc08f80751826196c05280010f5e060445986850e161f441e681f483030c1c10284a9005e304c32d81810406424a183c075130908163c184b28407000c017811f08b201d42598c13060e0c2405280010f561ebc5a081f5079a2c5c1be83b910a2214c762820314b60a841578aa3167e08143788b87108d080e10186a916a2211a259c40f095201d4001802f08b200043d784b31862301460c83cd0cb6014c0d887050fa222c43858b988967103c2548075000600042ab8053096603a22abc02f182512ce32a81b10e0a22c43d78b99093b1c2c4338c28881f2e54052c0030149086e12e8059081d02960f48c2880eb047c0018075185a201c10d4075800601d40528c2880eb30a40f48075093a2f345ca40758e1a01d224ec7b10f5e192ca2c445998521ebc1e687290fa10c4e00086310c5a301a10dcc69014b07a45ca843918cd00be00181d31851000e08f87b30f5e0a2c1898459093a00fc259864720a63b7437184810e3e075c5d5800118da03a46348c131ede20643fa88150e0a086c017865f00060292259c313093a0a2c22c83730b4a0db42ab806700ca018c609817504fe2f2c12a84b3146a03044e64557862640fc24ec28b0626116408f849d0aae31a403a8a5a8aaf00042ab905301d2086c5d54557851612ca276c67304f61c2224ec11f093912ce8448c6a893b0a2c0008f3703e906ce000849d0366300a24ec21d04362ec222cc00106e60d9c121905318b90c4e08f8c6906260a2c00087b30f5e03a462580370c76116463686550e2212cc24e90651e1622cc240888b102e1ba45c481930c8a139c59b8c6e893b0a2c00080e908b231b42598c4b26e610dc5ca8069093a3dbc2fa8baa893b0004074863b006e1ecc3d887af10363d8424e8c6f0c8a)))) (q (q (ReplayFast.packedGroup 6 0xe5c3e2492b9256246e48d83c31319244e00683d1122624ae490817c9227244c0068185030626344b483b1075e0ad439c81f7123e24561cb85cf1ced244e0068079131e0a2c49580e50ff6215c1458921131a0e641e1817d075e244c983896e9227245475d89129257028c49549218f8e24844c6895513820ec41cc829d12a125560bc895492bf0a4c1734955931a0e644908945052625461df894f90a23afc4d249218f9625ba48fc2f106911cd61ce89448e431c8439a82829237061c0c1838b04861c32482c90f017e3ba2480c18903060e3417c410d8686043247bc37d23c21eea47acf1b217d23ce4ce8355267123be2eb8faa914b16d494148918ad21e243d248679d8a43ca228c5d70aee0c2e2da85ea84b31e246d241b18ad23902065c25d04b237ba006c0cb08a22244006892b0362042c07c830b238e215440289ad121215c408c8148861723dc1cf91ab10a23afc4af41b182f206c44a980a08273216443b9426803f15b4433400d8196258c00687af08a20e44779818903060c043a881391122032c38681850f2e130c3bf801f02e20ec40b6830b128a030c4d0401f802a007c0be8133121204643028da28f2f4f4c49083b10f8e05f2261c7a51d660efa006c9c70196258c228879711220df494488550fd6214c76288511d7e04e422880cb030a003400a818903060e3c180875125061e943d4858b0b6a1e2433e8fab014207d40bc808712021604477413988a2184c3128189030604e44be88a50f8e130a452c45102721c34065897d0c42186c0c2801500361e5c3d783911de61bfc0bc80cd05060eca3cbc6130c4a06240c184c38ee6130a281c38f285904e6228897d08a206240c1813909870e3c18041398b7a156c065861b0c2606140068015003e18940c18139010e07d434985030bbe136428d84050986000c3c984a5131202c40b581328a0715a42bc897a827311443b785bd0ab6032c310861b001a006c47788f30272169c28191f3016a12fc9eb804f23f504e644882990196007c22880150272186c3128797084a1dbc0c2800d0306006c28d8f29088602d49e88c25131e028c67d8ced114a341a479c569123d23be2de861b030a18940c1913108861e4c20f48918e1a25ba228c0cb08a21c341a440cb8e1a032c4b74823931a1f4a065c4510686032c1d781b1077e216443b89a102f226344db89c708cb15dc2da892683630a6449540cb819628549e940cb8c261894065898d02761dd40d8839f076e2144232891a8e8302fc6a644658e1a263409d86130c4a1dd40d8839f076e214475f817d001a006c2328153016a056477985a91866181485c895088cb0e7c8fa894f073e47d40c1899b0eba255476a41b1931a061c0c4818311de23d4482875d077e30cc42983751d8a05644aa8fb48197005400d8399063a0c7c1d6892b2356032c42888531d7e06c46a78909017e25120d8c3ad073206c447991f5126d06c600a801b075a032c1cc8305030a255c484814f278602fc4de8bbd1a7a045c9b6866303621d0441188910f15114652c93cb265e1c340c2800d002a060c043869108ca117422889211c12382c6e08ded1c1e18ec33280610ae215a47c98b8894b34f2c0068015216125a62e78cfe924324844b4829b122928ee70b8dc1059e36124dec945002a006c06589bc861734f46a7830b1a591c361e2870c929b1d744a649a9898247e2386ca3b13521c343ae89568e1b24ac4d486130c4a1c343d787750c42060c6038c33043a0f3c63e804f265d28ee38687af138d26a638683670f5e06240c1834705f2042c961495592aa088c10f8dd092ab33e410e8d0492a325444aa8761135125463ae875b12a126964d28908946b1b849fb492185320a744904a15875a4b6a4e5c0c101c127163a882d493770e7c48449b385724ce24cec99d20f526c695d91f4934b47d44d0495fa3ea257a4cec8eb10b6506a4c9c2a51c4926363d783971de5262630d80151e8e15524c3c5d70bba2d92173c2e7077d246e1cf8ebf23ea246a4c1c3a70e1b0e247794635875a081c142839306ea0b0c162861f014e02b401145fb8cd6423217fce79207a2fb4667410d836a3df2058cbc11916324406d8ce6808304341d48ed72336260c1d4810d070a3bcc020824105fe191405886c50bf502c6020898304820bfc3e087d50161167e142859f04fd02c64c18041016218d412092728c6b0ea4086919b1dad02c61d4810d1dae466c4c183a9040e0e14086804124ba090417f8645130e02ac05886cb0e1a182431a92c52869261e020898304820bfc322898707520434103925d0dc21a5c0568608930f1f340504983840e3b9a4bfc6df0f9d0106103810d070a0ea4020923d06e901061038041032e3af2457cbef1981010645783a9040e0104086925d0c121c7c77d48af8752043410383851842010492e860904821a5c31a8309259d04360868607187504361c2837100020be40a987af0f9e0e141b8800105f20bec3d887af115e00ec086877327ca07ea457c38506e2000417c8101070a0dc400082fb0f621ebc45791f30ee524e614290bd0ca922be1d4838506e200041b985ab0c264f9449c92c5004602640f9827b000610941b8800105f20bec3d887af02161dcc314864b27ca191439e8c4923921184457897d8aee0282457cc2b175a31344578c7492f3) (ReplayFast.packedGroup 6 0x3a1c7e28e78971740a47a4860b000e10125c4c40511f51f7e3ef90cf2859286633a8302938f1d444d2499781fe32ea3dcc1790f71252608e894887f30fe4898499583d607a42384979869a2c623f8c85b0fe225d686a83b691d31d443de86a523991ee648587b9138e268c1cf85dd07aa0f5c06091f5101e1fb425b47b9939228643dc481182163b223dcc17b102225c41cf837d12f2053c3d68b8911d216ec1eb83d912ea3b141cf811b1452214475f91f5132a0df44c887b9132d2e264298a288f730fc447d875102a61ee43529026902325c440887ad029e0f641eb884d170f214451448118b7226bc2dd85c3073e2e1c408919f1322494c8fa8996970f21645144a35873e25e2514c37d229528662ee89a289eb0f4c1ec875b0b7213d48cb49c78f9625c24ddc5e11d2d13f61c28fd889f713ec2c684fc936f26dc06180bf143126de55980c113d1266e0a99381021d0f0e157819b0d1a07ea1a7c0c3073a17541e18fa107820d3c86f889a92df08cc16d496b8a8205d24abc7510f51253e8f9810b057a0e3c1a18bc305f200048eb808f129e186c7f5494f857a0d0c5e19061004525361a190769297081c1b182c3048a26a40218022927b17241838520926b0c84191910e83c303040f08162926324f493f4901855e065c94d48e987ae0f6442545938d8e061a10dc56d20f6086c474859310ee007a47cc5c10f891cbe68c872e915b19a419290a091530a84110488388821562304c2c30c11206629585271b4d1fd610680988ec73c344d247499b4e36bc2938daa80b3095402c81aa8e83191434c8186801b00344544635801a18d2371c00d11051aa600688188cbf00343fa4655801a1d8a312c00d0e91188600686e28473003411c461b801a1aa2309c00d12ad155e006865e8a83003432a44e9801a155a259c00d0a8112a600684e8893b00342594459801a12a2207c00d09390f360068458875700342074307801a0f320d9c00d115906260068306830f00340d94023801a008a0c1c05d20f104e623a893480eb263c2d38f28803705046cf40158282051464e400d802a060c0c3800d0726090c9fb801b0756266c3968a29265d006e1d5817b0c2618940c4877500ea005400686210c36006c4b5894b1866385c1a48179027223e41d6893126b61d0200dc189129e0054006839300364fdc35289c700ea473c9bd8fbf0b7625320c4c075002a00340c3818903063af41c686a5120226dc180875112de0efc4298ec51f7e271a4b7c34712dd26de00a800d030e4a7a480c187002a003477381531201253e00a800d129e266e00a86210c260e4c0598a34929f0054006818703060e4c121494b8eba252a49dc93b1ef124963588924928b3eac7608eba92831b944d249258b6a3b1a00ac0150552249249bc5d7286124961e883ab0fa11cd606085dd05cd00561e883ab002a1f42125cebb0232492209cc3931de500561578014803702cc36b824a802b0f4400a83ab128a271c4b789bb129e47ba00ac01507a225ba00ac01502f226da00ac3d1056a1cec39983ab051600540c1801b019e1cd409c8941124a266c0618ce71ace088c074413985162e1c49b81391ef12e1e14588239f3e119239ad3bf01361cd441183bc92e717744b94b5185721f8259bc37d242e0ef2125c18703060e4c1254aeb89b215ec2a94a8f876224aa53dc19b25a129662e587c4942b47643528f24807b07e401e81f2865b0cb419383749383196486949bd8e621f0484149ad858643ba427c6b9109d26a61528ef0934b0e5c9ff44ff8936123c27f85ac9343180422f8586933b363409f8cb893270eb41b782c50b3d1cbe3978d0092ab0de44aa4951851a25424c7c5c5135108fe000823e931b0de49224989885e2fba4c1c36922a120c614888308e9706243a5441f8af6107a48ec5e11239245e0058916803b0e9c00e48fb8b7a23ea31dc5cb2839065631d8194903718fc80c462786d6189a24cc499103525f61b38c5c92f71b2c8f2496380022fe2166c37f0599255e33b92f292ab0e6c6714951873a43ea4a4c3791c2924fe1bc9140926b176493142db80020b6a313c3730c4d2426162874e90670e7c8d547978aee4472370c20726d50f0e1ce858b0b1e12e44198881069e3b320c2d42b0bd501d63cb81870312061403a83c5125501d61c3828b030e060c12183c30dc2260c0a986130c4a1dd44ab834500e91b860bd817712c6271c4848119136e16d42fe43c38516061c0c183870486054c1e78900830b1e5c145818507264fda0c2c1850f2e25bc3708293078624fa495c7af26cd1b8635286d50dae1b8414989348dc31cd4149894106fa16ec8a1418587561e5c3108613030a061c00a818300360a2c1c993f7048602cc370871f05060a041d880cc92431cb40fa491b8b764dea489c2b927091c361ca899287571ebc1d583951de60f1438689210fad1c361d583950daa0abc9fb43c3853a0a5c49843ab875626341e1879701361c344b783bf1047215c3fd89a112922512386c98d078624847f843c387861c323cbc28b00190eae3cb892b12420eac4c647979236248441189130da61e5c1b092eb12d2003428b93088f2f246c4b789130da6172c48d89512812248405081870f5e06241c8837512d20bc407c8797001a0efc39c885527aa201403c85770299254630986250ef2)) (q (ReplayFast.packedGroup 6 0x21841404a37840e27949a188a9170e158443090f693cb2ddc170d411284e226c75f8b09144d03b615f8abf079e0f4445183a902f60e2c17080ed16d61614248ca751c1d03b6103899b01da24aa170cabf02f62dac2c282bf134a1a941e783d111460ea40a9838b0f5e02840808107008212441708375041a003c51b85ef11422de446589e4946f46b49e08065191927963ca8a77053639c438d4491957e010415f89a5183a173c1c587af05f60b0427285e30b5a12445cf8a768923124426548a3957e05ec60e82bf13ca034461288a301a62ddc1e88d4b146e10747c885771ad9309660e80d113ca2afc0bd84cb1146034c6b44c23899e15dc2c38d151c52035c6b24c1d82ee2afa5dac287231626925b5c57716d52afe15f8abf0f8e2ed45bc4c1b8ec21ea260cc397083a02cc36f8607222d2ed65948abf02f20a745b18735144d195e051865695d31a0c2bc92e301022abc241843c957f2ddc5948bb50fae2ca455f8ae8982f1074386864d040e0ec449591490e8e12a44bd8186957f1b8455f895295d32ba45948bb597a229da574cb290fae0afc36a83950f5e26945a78b630ea216cc1e08953275e227455f8a2710721c3410381a30762062c574837506f23be2584cfab1611218e05680228caf1acc24542bb8ae2300c3b080ff1d0a1ee415d82b905b21ea494886570f1742bc431878a84c71bdc13144dd89ba2ed260ac0ff0291304e3b080ff21b5304605186b30455303637b902098131b6c3648186980f26849a24c058686065c15e91d7105e418495482090202008a601c76101fe4e12356c6810d5a1c6a5ffc5d501862ff637b8e6e97f70eb48714bf981f236ea55fcb2905262b0a53acb79053629da51bca75157e0a6c51b4a75852e0a3c53a4bf390e647aa5f7c4c70e792f4e958837496f716d42f68f1b11252856157935e93cb28544f2424b873e092a15fc2bf16f52e1e3d88f8094cb2f4c51342bf94ca0afc5f78a27170e3afc8fa8b6297df0e7c51342bf82f20afa144c08101c505fe144817e804b0a24012475785121d5a35bc2890d6d001614480048fcb0a243f247db85121f6a5f6c28921251f8e14487e28fbb0a243ee4beb8d061e9a5f0c3cf1aad2f4e584924b16c52abe04080e494cb0afc0bd8b28942b02fc0608aae926303e427dc3e309f5225e34381c70cf50afe15f8b768b231b5c059913a859b3b143d6937b1f7e164416642bf96f6225c15f893114291b8615286e092632f444988953051629dc1d885b50726081c532889d114e3b1442d937b190a1a944d4897d161202b41ba8221179b0b0c2a04a6587822d8a498c37d0b6a24c451b890714c924c62da895305262abc232889d1d8a22949bd87510d4a24c45e64a15857e2f4c5bc49078baa241a15fca151651068e152820707260ec48dc8c21034612a414289390202497415f85a927712f76059926497b7026c1f1848697a70a744a9434f853a1bdc1a7426385260e740ff826323552f4614c8952924b0e0c4924b6d87e2161ca054a2598421e4250ac177112f225c0be48e991d21eea44bcb7716da28945bd8a270bae16d45bc94310bda29dc44d8ebf1f562c2415182070bae0d141108041016e2ba444b83810d5e28545a747b7a46a20bc3a88153269e1eda5ddce83121d2db65128b7b144e175c2da82ab0aee50bc2288b09113a0d14762885d15d2010415e8a770706504c5df87511ff62db2512ca25144e2eec5614b61817e2b061d28577221928965128ac1074a15dc88e8b60979f16d46cc8450979b21745424bc780424eec00e4bc589d2252a128c80b101a1f844218250818b177437b80c51b023d047374b6f96de3eaa5e0c2072686088437680b71cdd2386470885c977f35d478d801e977b1d1c5dcc4a905092ede10382a112ed2ed60818f2897630e7c7754ba98122008a144c28917512eb604d89c981f225a24d8c39f136126e67a084bc935f178424e81749347082c104887493233b944894971893e20721eccf3112d10f4e1cb83d922260f4c4b44965815202bc01149598c7e18f44d2492d8a324514202490b8b9204b424e830707f10a262bb828890f31d7447b484b8e76091a27ac5c909b213d2415c7c902f90f66024889520ce26921ebc4d90b92212c3b7930f021647cc829852087a739344d2428987a60a244dc43d592d2173c41589a485130f5c2d98991051227241ea892d12e10f560bb890b07aa268a1ebc3d902ee242c1eb835b223a268a1ecc3d912e1212e2e784d90ede042c27ac57d0a390f661ec8bac87ab030443c83d485132ea4425890b02ee25c427a8bb1135e25644a7828912c92ec62da8bf710b90f662ea89a287af0f641eb814f0bae41525d7c4e1024e04047d4484b8bae212a43cc8790bdd0f561ea83d71387175425b4947a74e4e7a425c14f07ae0f643d685b51096227418548f58b6a23d442e492d87be270c1cb86d312a60a64149892d128e02cc4d44bad8bd6229c42d83d907ae2eb482a835906a20eea5d6c35b06a60eea5d5c751083920761cb85cf103a25a402490410812191c4d2499786f2265a5d4c3d313711ee607f87b8974b02fc99b4ba188f2061a5cdc09b090d2616098833a8f731d8427d43d387a61ee44c243d38af218143dc80810c0e0f4a575c5df15d52e4e3b7841c87a70f4c1ea8b92972b000c2d64b93999e) (q (ReplayFast.packedGroup 6 0x2c966d481411b152b563648cf513492b4634e9356956b15649c7926908fd279614e829313d125be0988129004522fe55a80c113d5220e22f81f89097091c12481cd1ec5201e5928ad50eb62b4236ec5590aaa44cc2d3923089f713ec25646cb87260dd493482070e111a1e15e833e8c131b743658186895722fc01144198dc203421b5c78f0f1a3f8216fc2070542090a0b8c5e50c1205c405983db0dbe4b6211ec4cd0956464c25741718bca05f4441868713ca18245d7884b015a05c41ed80a70046054c0cb89f10ece05f42f0817506d60e4c11e841918124ccc75e423d82fa17840ba836905f21d9c1b592e10aaa4b4c03b81e920fe3af20b8c6870bca05f43048baf1096029c05680230bc22794441817100de018c03685550aa216a426f83db103a27c43b688070f2619a423684c702a608f44b791d0847b1e4c33481f703ea0b7c11e4807857a1e3c40346878bca05f43048baf1096029c05680230bc227940a988830726162420a868702ea0da41b583db13e21d9c0cb8c2a985b2c840618aa098570be40418077037e074c6048ebc8d0f0f6c30485e513e2220c40e817d175e212c05380ad004601b40318171016e162420a855b01361a1c22f91190516484a613c78f0cf51a1e235876d0ece1ebc2f2911905161f5c3e086872582201a612d10f0d45308e49785ee9097212c4b483da982f17545b4484b91061794611858902fa18245d78c1710960f6a51dc75b09f1212e0be81710f5e20744f88a3b05ca3d3c3b3876d100e309426586d510953096031806f08d61a1c3eb4c238bca05f44f28609175e220c60b817107b617943d7881d13e228ec17287670eda0bc40378063100e1554334846d0aee131c7294c1787b617940be85e113ca05d41b58609175e220c1c989f11e9e49d25f1c4130d16119a5c2c00125592c265c28731049127962f2817d0c122ebc096816d13ca0f6c51dca3b12d129d68838be31f9a39ca51dc10713e20ee4172892a93cb029c61248838bca18241eb87d28c13179444185e50c121f4a4b5c3b112d51f9e4f28ae2843703fc10d4609961217940be86090fce173c3d785e1072613648d7857d0b5a27c426385110eca0574053847f0c2a082c51d8023035a03dc1618e92947717940be85e1072628ec2ac90a120224b8403191d0947701a403792e1069247423f3c5cf0f5e0e4c0978127025a05b429a8c1716ee002423f861d059249a2304c5cf0bca05f41c98a3b02ba27c43eb8a75014e02b424e85cf0f5e17841c984d9270e26ec3b587650fce440433a81870f260ec410382a50c1249a251dc5cf0bca05f41c98153184627c43eb8a3b14ea1f9e3d785e109b24e1c4dd87650b5a19d43c9818925c211f43f34c2382a617940be812f024e04b40b58c2716ee308c1a48577273930a60d685ac984f17940be816d025a049c0978c17a35e0ee4613892a9107220c3e948bf87723dca441d267016617340be85e10dbe107461482e118561f5c60b88bf185a162491884c10b4e220c25648bfa24233d498981b325c222fc7884c2d8bc224742a98f7b24d930ae933817d1852107436f80b3024e3d3c7bd8247095a1cec3eb4c29883a1ebc93385cd0bc213648d785110b5a11ec23c849d060e062420c89ba984f435c4f84c25815a1272532c20705422992542c5e1018e2a142a04c23815a307601d8968973f10640df867a96ef043c01180a712d12d8e26f874e9613179453a817c960f1b541578a7694eb27c467a85cf0f5e178453a8ac380322a16270887494eb27c43eb85cf0bc21b541578a7506d6082c104847f1f621de453b802312b2193490889ae94ef02b40cc824694eb0e4c12282490336029c3bc861d08fe3ec2532c393253123f61bc88fc90c7029c4314a3b8daa26a2451c5b1114528de161892a944f11fc30e86150f2527c696689a493cb2c045af89b316d1241610382a50485228e2d98b4c905f01bc0114633832e3b9c12387c12469124630e86150f210e2e25481c3050503b615f80ed0f922afa170c013000e043a076cc1d157e0afc0bd8b77282218cc076896905c22694248882f0716010c32681a70166509c44d8ebf1e3a289c4878ac313ca2d3c5e08b62871729d41c5829716f120be0bd8b7705c226944b4809b105e010c32681a70466509c45087fb01c202dc5138905158622a44f2482f82f62ddc1e7882e87170e2c9688ac2905f15dc7068e0f0b0e117c8de4491857e2afc60e80ed0c6605ec5bb82e1079e0f144b4930f0b0a2dac2f7889b1d7e228c41782330921228e3d784fd14c90b863e086a512d2026c45182e12316509c53a88a10ff650441e78a3713e2039403c81f1036a226c4508ebf0ff6232c7d580e5160e01e438d867d07b927c651d89f0946f289c4828a3b15090b863e082fd05c1228e1e783c512d205ec1c58237284e226c75f88a3144e243c56148a3925628dc16189e48c670f4455f40ed957e0f3c1e888a302a6307415f80ed0f82316c8968633036a07c40f990251f3643da319c0ed057e2afc0bd815311460ea41e883cf0f823e4462d912d071629dc28b87650ed61ebc8c48b7706ea18cc10681b9060e07c404180632212308a53bcb6b14ee29d49d940ed957e0f3c1e888a30752054c0bd8c1d057e0e2c4d280ed23e6040c0848a37273627940da81f1204a0cd487b836f058a) (ReplayFast.packedGroup 6 0x30ee0de867a9867171c60487c50d460622618c003099e02c43e789dd18620cec0dd8d989863171c3c6878f181230f43e28329041606224eec1311b31029611784d902e20f1454682ad070e1794052857d187627743e483c30d220f740fc91bb0002233c1998e970aaa166480c851d02a62c223bac5ed113a3b1430bcc7112010cce46784d9066601c42a78f3518ca166430b8f310eea14724eec2ad099602c43e780d302a6171c2be84d90a3a146c3e089dd08de1a2c0c490a104163f4435149dd919e3e340fc40a58bca131c052490193d643cc4ee40a582e20ab45468cc102e20ab40588a8d014a17f41e184050f92000c11783c5070e13642e48153014e146c2908535093211fc628934d24d117f6156800703320f749f381f0814b08bc0b883c5151a0ab41c385e5099e029466084cf0162000c26c87cf0b8e054c05383d707aa1dac3b284050a3614d423f8dbf24d102961568007033234f405283dc845f2a340b885e5045e17f44808c3118da499c61984c10f9d30ce05984cd0dae49fc17090a2986324042fe822f02e20f1454682ad0bca30cc26087cf01a61b7c994897b18ae2a0c3c6878f030e1a3c6184c6d855a1b7c994841d078a02cc933863315aa091c8908c8703362422480c5fd045e05c42f2890118da1304230844b01060214255817724ce04047988d8698db24042fe822f02e2179415680b3099a1b5c994927f010e0b849334c3b855a001c0cc8c3a920317f41178c3309822a340b882ad0bca02cc6368453088e117c8dd87cf083a172c36f8f112626168c48086dc98db05c42fe80b3055a2c22619c5fd02e20ab42f280b30b122c262bb8c8c8bfb08bc0b88a8d0bca17f41e282ad070e2c242638461010602146cc84cb0e62369c123836f0772073c094833496130f14156838709961f243988737078625f453b81f9037a06ec62f8d9916122d2e1b7820b067224263c681869013137c48445fd845e179440485fd08c216222fec171055a2a341178c7f0e6e2024636873112fa1f242f283c5070e131c0418085169615540bb85770bf92d2e5a5927f02a631425a5cb4b18ca15dc6194c658bc23192636c44b00d2233c636480982e231fc3e48b4b045e1cdc54682ad0bca0f740fc91bb1ed2233c404855b02ee30ca68fc3330aa131fe2f284cb045d319609383b91b4530ee1ee81f10d163cd2480c17718ca25a2117c1710bca352c480822e95070cec54183389863066c1ee4a83858606ec2554901855a162405980b108b612b436b82ad0162116c4bf84ac8cab3cdc68f422f9a9605c41e28a8d055a0e1c2f2858918fe1a441178655120237b40418d9915061e343c784e904924cac39e4a8386760ce40e78c3a9203105422787e79b3202c232ac2ad070e14fc09881291bda366404283b91dce266c92a8c74845f352c2f2858918fe1a440b887c9151a0ab41c3822f02ee195404d8153120237b40418863213a01e45a58c730fcd240622793fa8cab17942c4855b0162020c04289010caa08247734901969630ca2fecb4b120230ca117cd4b0bca16240b88c7f0d2214fc6f687c90ab62a34041811116960e1c0bb8f31257e427454185fd045e30c263fcdeb0136352c2ad8a8d02e231fc0bb85ef11421fec64e807918e6037a63fcdeb1a9631fc0b84deda7fa0f7263fcc7f02b614d405382ad070e1f5424c847f0416466456a4deb9a9605c415680b100f2156c3ea89691b7703e42f792c9113d369e9288249170e3da462e4da5882a06ec03b4da3a52a31ec2a74d9990c636360a989ad825226b26c3c5550f9e4c4c20e4d4f816602c26a5ca8d0aee394a69ecf351879347e61e866b03f124263c68908987b07e461e81f09a3707e40f88643215117f62f7889d1d8a17f411789ef10ba287a017c02f0a39346621a90149a0f155426f8ef698672a0c5b08c3298e7341c05f8c729a0f287406189ec801700640059355135d34166678d1501b638a261fcc3f1c7534067ab854e99ff01b403181f899f700240cc847f0c2a4bb23f3c0df0ff622841e087e6951b0f3c0b845fd93c617f4546470f9fea1c3c75187111d551c3e38787131d4933e64678ff30aa931b68b481f290d3018c4344a138186284a541c5ef11363afc63685d71f562a0c546821b152531b663689e2845f175c117890e99db41f41844ce7828a338e6c380d91a4d331e105802308fa31d2660c0b1193b054c8e84c919b2a333c09f8db48e0344f43804c8b849219241214c87821e315c9924609970e182263ecf3324d131ee2d4934b06e931d60118863013131ce0608ab6955316d42d98aa898e3175c2f6889b1d7e3eac54a4c6d93d6086c4ee4c6ba4d2061a62fc12907720cb250ac68d1429121623a85b31f5e317c2424c69887210cc6614c67881612da632c2e11e61317e04d86a513513176398911509d12a6662e8a991405317606080c313bd3166233803f08dd2d8e1d58b6298af04c409484aa98ab082c0c34c5381a625ea628c38d23a9313e33a866908dd313626c854f00e64122624c39b13fd311e1498ab6988b065c9684c438b96197a25bc5d508ea12da54cc0bf153130fe6c484f31c3930f63218692951f081c5474c3b86de4942619ca21186327dc10d8a308e8b1de43a2854e895712ac0558022985f02cc36f84ac98570924123804707712ab605f80c11559)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8c1c3848d2062187c0e08d98865717940b880a5047e081c1c383a9170e0f3c3e784cb0f5e173c1e5832b0f8230240e1822f002e2b44333853520110cae0b885e5040e0ea40bb87cf0f5e0f2c49582c309960a8c1e78c5b103e054c7f2832b258a47421e5c2a32062070431a422f838608ba11fc171014a0a8c1d48207070e0f3c02087c30796123400b917b1f0e23140368c5b04863d34000823f03a206e40e790d7271e1744398889511ce15542be8dec91cf402429b815723a122568d98f4714ea15542ad85ef11363afc5998a0924962be22e8c0a502e20a8c1e780410f860f2c2468f870752081c8bd8c5b070e090c11f90d7002e4e540e781b903a200040368f4d0bca31ec3e784cb0b9e2ddc2d685d111ce46cc7a38a750a32156c2f7889b1d7e28247d58af887971f0c052817105460f3c02085e5112a0f2c7c382c91dfa1c7c3918c5b10eb33fc7f243cb8bca05c405282a3112a1f0c1e78207070e40c49c583cb0e3e1c9c62d824502a621d21e5d0310ce60a8c44a938b0082081c1c387cf09963bf41e58c09048a21d60e791d08f8705dc0b846c98f861b2443a48958752081c49588950dfa1f3a473c57d201122561d48207070e41f41ba86ff0e3e26aa40fc3cf10c607044c247e78dae25fa3bac2c503862f12387c761143d1c0618c8c6a8dbb136466246178c7a44fa2fec4130cd215522d2c36f01ee0ee22cccd5101ae342227ac0d91ad5133e508942f15f912ae26f84a287b3025488143d58c1e3bfa1e1c2490e7a082ca26436b9aa2383406c8cb6866717bc3ff80de845f1e3c19d411f89be1e4a052c0a502e205dc06840a5845e029408f83330afa020c04284dd09550cce0b882ad023e0ccc36b93290f9208bc2e280a5078a2a341c383b5042a1794059808724fe0924008806500ce01a41b789af066a499c1b5855b0a1e12c42d185ef0dba226c44e877f1d7e3b14480436b80d2019c032870b037e15542e8906d0efe1c9c2bb87751c0a351c6b08d6d103e3502199c11f014a08bc2f280b3099a1714199832924ce143c61787ce8653136419481bf010d0cce4bf906c823f02941178171078a2a341568387023e0f0c1998083010a1a446cc85c902ba0c1c0818c2b0412331c38f86d1170e49440c381cf0826309a199c7c909b20f141568387066617248d7808703762c2c19a8a1506760dbc202836b269a1b14290815304910f0e08f80a5045e13640b883c5055a0e1c1e1857d010602146cc85c902ba0c1c0818c2b0412331c8a28b870486061c0e781e708261e3c96543c3823e4b840528079045e13640b883c5151a0ab41c385e5099e0ccc1e1855b0bde22842e491af0ff6021c0dd8b0b06760cd43c6878f0a720dbc3e7870118121f141248895013626dc06f43c3a35e021c0dd81bf06760cd42d1878d0f1e0dbc3e780d318650cce4ee8fd52411047e052822f02e22a3415683c30f92047c2ad857d235e021c03381770bde226c44e8ebf1d8a0f54085833287ab0ccc0cb8c510e5a07ca199c7e71552185a091c5ef244e227a08fc7c9078a0ab41c383d501061a4408f85990b4616942f0812319f228540f981970666054c541433382ba13d4431934d21dd048e0428083257e3cc4799909d02ba44c41ba83f704660ccc0f9411f87aa136408f85531d2e17241ec411f87aa0f1404183870b9205dc95f8f311e66006484e84f5226249a408f812287ab1f2426c91af010e01940338069037e28542aa8599080a146c28c810b20310f0e0528079045e2a340b882ad0bca1f541e1855b0afa133c49685e10bfa36ec06983d50ea21f04387867d0bde239c44f492d8afa171c3d784d9078a0ab41c385ad125a3ee40438011002601a41eb8ab4925b002401f803b19f611fc290861521910f0e0b887d50bca2a3411780a501a6132c2e382ad0786168c2f0892d010617f4549815307aa44c43e08fc90e1d2a4e4b48a83860e25ee1048098925b0f5c26c85c70652021c03280690aaa17f444a892d134922565c8876b1e021c3a2fec9b71aa114f676e88950f890f0e26c85c7065206fc04383c30aa63a5c1ecc675088a428428c43c38b8e13643d785ad037e0ca41e28387078602444d78c7d08fd0f0e26c85c70652021c3d783c5055a0e1c31983c3088a31941ec43c38b8e1364898851901d61f046154329807e00ec28d41bf80ca01a474b40a5845e05c41e28a8d055a179405281bf06521b5c1e1932918ae2a0c3c78b4b23b10ca63e7841d0dbe4ca462b8a830f1e314c0c441bf814a02cc05285e502e22a3411783290a7a1c9c4bd82ad0e6e46ec0fc86d70bfa0f0c3e483c5070e09241b78209135e2c242ad85ef1136227493383071d7e3b1428881bf1fc2371c3bf89018fce1dd42eb89008fcf243c4fb90f314611dd63ba85b515262a245b789ea8a7b05c405282ad1a9d0ca626c83c5055a0e1c05980b1099a15f48ca83f11e52462493487cf0312104c345846c814b08bc0b883c5151a0ab41c385e5014a30c43e483c30a7a15f434883dd03f200040cc81bd0376317c3f387310e4e2d2c5c38329184a061a29ec53d098e02c229ec9dd169236640dd833b0a7a01da5a4c00307862d240de8f370aaa1e3462a832896930f0c585833b03f207c468d833520321cb440082330e962d243514c31855a0e1c61884cb055a02c44ee8da51b31) (ReplayFast.packedGroup 6 0x18d2021c2030b9e1ebc34380a5000a17840ef83b125c2010c0638bd10d4f16cc5358a4b12a6175423a83c106f20a2c44d8b9106b20d6c0da87d9109919762f081750ab202dc63342038e161a1c052800503be1974353837b04051a9e0ef8005014a1a1c385865d15020df4101c203142919762d9824f25c202dc50a85d50782226c44e88a11e3a3b143fd8e6f096e1974353829923cd1a9e540892926f64a0c35a86a70df223043a98bec8fb313440e085ac8d0f1a1c3aac0050d5705dc25a46878d0e1c2c05280050bc2077c1d885b30d5605dc52b8af512da15dc05185ef11362274450889f1e3a20e443987fb100a1fac4618b270eaa231c56b8baf131605249488111162e05d44b58691016e2c84083819d2232187c25b9127043a19743ec498b95ea15dc2f7889f0fd61d5440288a10ff6227443980a312da17841d8898b27f22c848938faf09e61ea43d287870d6d231e1bf82b901fe4c6a461c0a30b9e05dc3d785e109ce13641eb85ad15ae11cc1bf82b90916121c35289a50ea20b543d487a513161e1c9fc8f5a8fb31adc6c146ab814a1aac0bb8b2f01461f62355c17714ad1a1e38580050b66077c127852525c202dc0bb875f0bda1aac44d889d11423c7443987fb11862c8405180df08ea187c4e19127010219748ae88c70df107065688b5d08fd010e1cb92e10192031c09785e107622ebc15e81c113561884343896b20fa010c3c783ab0601230e00292e1016e16cc2f6889b1e3a05dc0ef80a514a2187c3768577113e1fac09783b1055206d4140836f067e1dfc3c7878d0f4a11644e3475f8baa2c82355c17707b5080e2ea91b5198e080c45346578d562fb208bc2a90dfa4812002d42716f602942d9889d10e600144ed8a2f01461acc67c408b836a0884141820f04621e3c37f40058bca05f45bd80a503be226c75f85d71f56227443985b3049e00140458b01149e11d432b408b9142232c3fd808b01461acc14d80e10e2e02dc376875e81170ea444d8f1d1d7e29ac0608e6f02c61bb408882a7068a06d492391ac800b175c45087fb113a21cc44d8f1d1d7e16cc5b389bf14fe11d48fa80c11cde12dc051835702c6037c32e848b0116045c089807f0df2230c002498394d21abc5334337836a43dc19b811118f2260a5bdd4270bca05f45bd889d1d8a1f246724cf9a19a2872672c0a518f52dee2f28b7b02f932d61d68fd896f71f240ef889b1d7e175c7d580a5198e0f3c65a8b7b057a226c75f80c102c604448d64b7b96d22dec5354cc796262dec5274cb5913a3b142bb85b3196a323c5408b6906fe028c2eb88a10ff62274439883911363afc2d9911d018243341aa911902c6037c10e813f05a12d76107828092af255c4d24a639ec60882449cb5d1126298a662c00102e107063d78397075a0af41ba820d20fa070c0e083ab0c422532660c37b150132d65788c8f9126217452549d38bae274a492c6f7052224925fbcbe700452abe0bb8a3091db04644764aa982ee28ba4e9c56d1ea9039e2ba80e7155d077e4e98aab1552274c0bb8b4503be28425cbcbf7172d321e08582fc98ff05dc5084c7d87062efa560c7c916b11f662d987d893a72b0405289d3159628fc92d8ab693a72b04554857702ee02942f7889d1d8a226c75f89d31b0231ee518889313b5274e2d98b6113a643c450d4c758baa287262acacb112628fa41aca3110ba27da12bcae321e62da20a8c1511069032e62a80cb1a8a095c69f4c6b98d611fa350c6a1042531c668f854e98cb0a6c35980a320d52b0605285b3155217943e484cb18e215dc2f7889b1d7e03440698c6518e635a456083d1147e0a6c6a24c7182ee2aa2636c28f052e29fa632cc65159131ae350837487f3171c1fc4ac18dee2b0450e4c65945e36045b34c5f952a50bc4f64c559c5e380412a8d688a7b012429e4c11877231d2602c0831b492e161c98c04912f0a6c608459d882e225a02ec5a70b39009602e802494ab0a4c52a42f385e62e125dac0431769248e1c6909c8abb157449147b98ae21ee227ec3a709f90c9e193938a98930e7c6244c53814a03b2478c4451f8922a610388a8821b0eb40864041854601022cec59d11e1009633180248fd315943f44c5186e6480249cc3b1127130f62ed8f8e98670e5436a87c498630e741cf89ec985715b42d88c2a985f0e745554c2b86f20612613c7e510dd30960c48c1d8e3e26925e2c209041611fa3eccb7b11261ae42ca87d8972315dca124b4b990a2c42499c37b12652d265ab8b9716b1295614b828f14a92aa60528aa91613501455ad40715412aa64a98a938aee30b452b93ab16352a3623e8cb49507295c8788b1a942b2da453588db1689277601c8fb2935718844b44985834e011c0218968807300e460e41a18342194401f81f492ff07cc85d81f882e3081c0b8492d8afa4122480c66b0a9d239e01f8408912b3ff42ac481f90c6054c87747e78f1a4d1a3f1c9590d251f0e67280db191d1dd6274897c8e031e343c78700823f047c2aa46358f264284905461f8baa39ba2e8c68d030d14ee6c8813f1b610cae77b866f0a7508fe05d80b90fc505c60e0877506e902960b880a50546081c2f2823f0fce476211fc0a5047e06d40b880a5047e0a8c103838707522e1c2e8832b02ee0f3c00b871f0e4e316c0a98fe5258a04c48e845d18752)) (q (ReplayFast.packedGroup 6 0x12dc10383ad14ca22a49a180b70a821bb4161861f1256095a25bc8a9268602dc376861f14390ac61c980e7000a0ed455f8ddf113a1af42d985e5096e4e0c4a7895d05622af225bc0e7000a0ed455f85b3187a377c453885b096e0ebc1c9889f0fd6227441c856507be0efc145829315162b241bc941b06aa17a456585cf0daa2c1c619875118060b4c3d28abd03161dfc122836f041631440c481bd067d17a66ef88a710b6506c1ad835906aa0de41df828b0726227476288731072226c2e985b311e622943de8abd0ea21a9455b8475109a13442f480f902a63edc16845e98b9205745ed8520896f27dc1f0cc3128350f6e1bd837914950c460da82210506045c1078c2485630af41a1819705f24c047564229876a0f6a0b8c19705bd04e61be94371695039e11484b50b6600141148abf0aca448c2f4889f0fd6201444d887f107e1c2c15880e70272093c0b88af5023a1e2444889a702960c449d0862d0e7d05c615e8343021a46b4982877f0222432c5934139845204e455a8a9281cf08a409c8a5715ae0dfc2d98005157e159489185e9113a0ac444f87eb0d7a21cc2f280e70552028c4b68b21219a1a944d2875126e21e943d48b270f0a1e0433e876b0eca1adc254842517dd039e2d985650bd2295c051889d113e1fac414896d15422ad40ff80e704561a944d287510f4a1ea43c287810d6d04e615887af0b6600141148abf0aca448c2f4889f0fd61b5409c89a50ea2224457a8edb170a197209cc6d50e1616cc2b291230bd2227c3f58805113a1af4439889b1e3a3afc56b89a50ea222449b887a50f522bd43c2878102e22c846168475027212dc469814901f23d6c5cd896882e30e4c4d480a7054a25f410383ad07c205c45038bb304fd1d5615e83431786186c8d647539ffa4c9408746b587c22e1c36884e909524a8a1f0c2a5040e0ebc1c989a912fa029c0b8837504fe03244a542b187b608a60bb86b50eaa16cc00280ed05621f541a382290f2a230c09b83e113fe04743c48dae87c316cc2b285d30bd222744148f8b285e0d5c1a58897149d08a61a387af0b6615942e985e9113a1af44148389057a13f498281fd07c2276c5178a2101461acc14d8229031648d498082f887c30e9c2d985650ba617a444e8829113621fc75f91db1f16046c1a58753112e29cc1f08a3e8fb30a9c3bf83368ea7046c1d385d30ea62dcc1f0c2a707c20cda35ac1770eaa001407682b10f9215942d985d30bd22274762889b10fe3afc63d86b5023650bc86381e107520aac66380b706820af419b910b0efe3bbc8658ffb11251d5600280ed05621d543ee81770b6615942e985e9113e1fac402889d10e620a444d8ebf125220d446181370fb2276c4ff80a30d660a6c448923b091208a40738de08fb315948ed87d9054e317a494c5b30aca174c2f4889d1052292c57789f718ca3e2a41ac3a70b6615942e985e9113e201444e8829106a24a44ed80a306fe1acc14d8897210e436488c81fd0dda27b405b82a7050924a61a285b30aca174c2f4889f100a2274414889b1d7e476c7c5811b11820d5c1a5814b01f2225c03c8969147e2ed415390fe906b0d142b28a2f0ea6046c46082a7036a052c07c807912d22ed40f847dd800a03b415887c90ea91ede08d814a8eab05dc2d985650ba617a444e8ec518f6046c0f082568563001407682b10eaa46fc3ea4755800a03b42d987b70f2a05dc09b82ad0fb227fc08e87548fb3174c2b285eb113e201444d8ebf0236431c0a580d91e711ede0bb80ed056216cc2b285d30bd6227c40288a1119621c43fd889b1e3a3afc15683450f6e28bc3ec89ed178228723ecc5e517fe0a5c9ac8ae91c1e38345048585088e114c4d0846109ce382c7048e11195a24a486947b7868a0ab42b285d30bca476c08d90c703c202e405d80b711522a2c4a1814b11824fe403c807f01aa036407c80fb15460dac9cf8f3919fa1f7422f8f8320e221ac7088e0b13823822158c5b30f920ac441a87b702ee16cc09b834700821f623dbc5d30aca17ac44e8ec507120d0415e81971d5a0be43a880f902a6042c3f48ee70f6e2dd241ac7c9131620d458988f5159d20d62e985650bd62274762942f02ee20d24c5c5650ba617ac44e8ec511363afc0bb883523b6431c05b88a9159623d4545494196322c4a494d05f17ad18ce156863291872c445bc8ee1145d23062b2931e8d6b16cc35a8c7a8fb3159462f863513fe04743ca87558f120f3c6d74753945e18d456446f98e7a1b543e946b58c6a3152343c11d023627fa32eca0715422ca431ac3a51f1513ae1cd8afc86a715b41ef4351873e28420efc60f1281001605281df000a2f445304203873e480a0efc1df000a2c6a0efc177000a284400285d703be509c44d8ebf1f562bf20efc0050406179426581df014a2d5c530829b054e0d14706420382ee02940028a61158228442bb85b50706175c26785ef177e22745a68ec521e6504c56e8751190d06765938c1515ad041e6ee86e8800b00143aa4043876a12d2002c68717a21a1c02180a5149e0e6c10183970b9e1ebc00281df12a615dc5c885ef06a60d441bc889b113a227c5258873100a0f5c5398f1d051615dc2f085b314d6175423a884d09a216b408381110292052c27580db1f5d041e5d785e1076205d44b5865d018e07040ce81070cee) (ReplayFast.packedGroup 6 0x13f43a6879b1886084444d8ebf11de2a5445087fb0bae0344639816322320a24088809b154630144d5479b8f5e1a9436383ab25e11d363c781bd00391c66639910c8c670d1c05986328d7f08a481b4235846a08cc2564477957a289454a422982ee11dc1148aa08c3f0a2410f833285931d34164456b8d4a271a25dc4c10afa23a225cc577172d11de420822902ee2b5a01ec1f3007a4e6a130c6f70baa15ac00f889b114220b478e88cb17fa12ec84382610e3212e403086810d06187c23b879b10d60e8445d8c0d0d7d28de37b8291210d14862d38520944b134c511c11d0f1214c2284c19f0a1114862e28b6d0a4127e606184b8938f11cc9a9484184522102497c0c3125e249a420c17713f217940ef857706162c9c3eb839125d61b4c3a8875f164230b400f889d11421af43fd89c705162ad48f892c11082314a4e3c6d30b62271c144809b162e25a426080f925f212b250ac6f7164127e60bb8b2f03be15dc4fc80a50ebe285459049f9965e27e459691231642095450aca57156a0e0c4e38bbf013647cc59349f98b6a509c5cb889d14ae1af49338c53239603e443b8b26938f030c88c495d8b56488a185c3910615158e1048f72845325741148a8a86171dbc97587d68453257411489c7142908a64ae8a1518a6174c2b18a2306fa2efc185889d1d8a08a435281df251e27e2511c95303be0a74059927b158d28565e88a3e93f3077c8e583df1571271e1da85e50fae077c36a928e9387030c3fe492386fa3302420c197071a0be475680f90ea21fa212ac6d7251d094e080892284a3053c08c825102c209541298840937f0f344df49c1907243821afc2b907420d7a4dfc4ad1efe0ff45d042cd859a214a4d0cccf131731a43ee498599a24f242168cc892f30124202407380e604d200accb1002a35e40a18c9692db19bc0c349578ad22daa36dc6db0ed62692426c379109a0eea0c0c1870302288a4a5c5d90f12432a494c69d061123860c492ea91a715c460d48c3a55e2b1245ec46b0b0d22be23c8188914b144c25848a38ace2faa449c4ad095e0ffc23d8022899f133c38b488f872e173c86e89848eaf0dbc160859e8de70adc91446ef8de61bbc3ab487789a628ea427c0a3109d21867b4844290b316f428e46a78d4e40a2426cee505b121162a8855509be3bdc7e54835a67a24e21cac3950db618fc3e247dd9cf63a6421a8cd08fb30e5436d8a7a8d4f22f4353473f840e0eb451b46b7a81a2fc445746a78ce23cdc141463587022d4230fc67f0d061042275d1af060e3c140114171871a05c2267c6ed256908a62da937a83bf039c0028b4f03be2c6c11484eb16ad077e00280e7169e077c57e811d0aca05dc57e8005169e2844267858d0d4d077e00280e70452187c63f8b4f02360e9c2b285d303be16342f7889b1d7e21fc8ed8531068a1f6455541df969e046c3d783a70aca174c85f8635279e226c55580b71d7e0f2c1a282a7036a088419b8283041e218477781de8c3f00140738b4f04522d642da90bf113a3b145a48a6118fe16d485f889d1d8a226c75f85650236467c31a93cf06962aac05b87bd05461a944be83ca89d715941ef42b187a23ce2114c0e7045200145a785650b1a162c30f8177163613ac57e811d0f1214c4447885b108a0ac2275c0e70452228c30f8177163600145a7894f15ba13ac35ac85910ee377a30fc0e7045216d45ac88a3000a2d3c2b2858d1422046c353861f15f91a9e1d187891e29187e5a7813915ba263430f465d8cfa1cb44ab4229800a039c5a790bf1136229c75f883f10b608a458d93c3142213ac56e82b1077e2bf414c829314c24a2c55544eba8360efc617865d09d508a63e482288cbb121414c8a60845308a40738b1b16b2039c32e8add02ee00140738b4f217e227476285650ba628442678f8b057a0d041a58bbf0f7649045a6465d800a039c47a8b4e8c5b15dc470461f8f922c6a2f4c20d00450ede1bc83b68b6718840ae44b7823a046c4fc4485854a0ebc1c982070d690e6e30d896a86b70d0c5854359914e216c90c4185873a506a020c3cf008104e615e83432609039e00280e7076a2afc6ef889b114e20fc42d8139030a0efc14c8a4f05630e6c4bc928884af0f6c1df92890532293a0c2c0e7000a0ed455f8ddf114e216c2f2818504ae05f41c783ad077e0a2c3aa810d018e0834895866f144909961068cb484af039c00283b5157e16cc61e8ddf114e216c09c825707b606141d6889d1d8a20e42b283df077e0eec145829906aa292c53f8c8f18062a0453987af0b9e0c4406381730d4d095e90c89da830b04e4073940512a504e60738005076a2afc6ef88a710b615942e98257030a09947e781a302720e4c10383b11842068c1ef83bf17060a2c53281970f5e3af492e86db0a82167a132c2071bbe229c42d889d1d8a21cc41c889b107e15942e985b3187a0f7c15883b106b224ac15b8265159e0e6c58c42658b9e0de47ed8b110e1a0994619435986b22b3c6428af086b30e4c2d983791fb6506c5888b1306aa0d641ad88f3114a1ef45808b030ea21a9423a84850b924b4442683e3031613449a4852085633124a0d89f6830b0ed455f8ddf114e216c44d883f0b6650542b285d3077e0614149834d16322a5212bc0e7000a0ed455f8ddf113a3b1444d8f1d0b6630f42f282b1252e))) (q (q (ReplayFast.packedGroup 6 0x48e165801d000a0d1c2e581f903e2084433e813512ce0acc32f4105800a022c07685e50596007460f83470f9e1e5409b85770b0a0ea496e8105050630dc77e8efb024614240078477099a4022091c0050246046c08e863881170f442bb82cb003a001404585e50f9e09d40dec3a9070a329c13d81b91842259c0de427581160b2c00e85e50ef61f3c2e58c1f068e00147c383a9070a09d403180231fca021c106815d18420dd417982e503e6296436382fa84eb0b2c00e808b0bca1dec60f80050f9e172c7c382f7118a0d1c1d481f903e219f409a828112ce0dbc106802300de09d43348c4305671a942f7889b11423afc46585e90bae3eac52782b3162117a651782b313b509d62aa858904222d8c17d413587520e1413a866706ea3cec09a42f787520e141a093c10bd232d2045c2cb003a0d1c04582cb003a179400292dd183e0d1c3e783a9070a0bdc52c800f122e2e740db828313324afc03480830b12457c2aa42f78bca1f3c165801d0eda1d9c17b8d21050606e431342f78bca1f3c3b3876d059600741a3877b07523ffc33682f70aee1a2a336c273036e1c0a17bc27f0a120dbc31381f30ce20bdc2aa90ef0b1219b4011468b8ece1db4165801d000a0d1c1d483850222048c1938cec82471db4165801d0ece142409181f88cdb06dc041850903f118e6588829b139d07166908283038a189a2fbd40d0d6e2fc44c485f68c673384651852d199518962cd905a8a130a0c13f86670c4d0c2608b838f0a1209fc14286fb06121dc42ab461589821a9a002c00503bd15761078284861736d42968e86800b179400286ab059600742ae82ab06161f4a2aec0050d560b2c00e85e5183e47cc2ae854121563faa27ec385022e13f41e6850904fe0a1437d83090ee2067c876450986de142431344fd870a1c8c690828306de083c33693e5030d001635582cb003a0ec42f28615018e032400282ab04ce1e6424f40058596007430a80c70eaa0b2c00e8615076203240638c1f0bca05dc3cc870304e21aac1c787ab20fa13f42a0816b0c4203dc27185cd000a149431287d30da64bac32f879505de1a2433d873d03ea112c3534625983e1eac310838f001e493c3e083ab0d121cf4260897e8c2b0b2c00e86ab05520b2c00e85e50d5615761c783b102ee1f4c975876d0ece12a414281170c4d13f637e871f18861f4a24fcc1f0e0511de0db808300ed0bf608681b51bc60a0a17dc68b0d1e061a082c8ab020a0a0a148c1770fad08460dc868b03f100160bb8004837b310c36c8186824701e4091413585c6502208fc11f0aa1041613f8efd1df619c43134021841a3dca002c2cb003a2afc00283b1175e307c2a092dd135d007613086bf06ae08a400e8565074a446c8cf401d83be08448e5829103be041410885250bca0d0415e83a70b8a0e148f9810b037a3fec4ae80a9209e000427e903b20b2084c4c786150b0e429c010801d03a201c439e8135093e03cc28d429183be08448e58525026e27fc17d89da820b08440ef91cb052208440ef85250bca04143e741bd86820af41c291f302163fec054904f0002072c27e801d04261854853410586820af42e283850f5e4c3c3b7863b0d8e0bf431c8105178e06f4641900b0022084c27e41bd837606f4011847b0bc61892148c5e5145e1f3c1088525026e077c5c989ff13b60a4408e82b085f7047414782b08423077c2b282110f9211dc85f889d0d7a28c42e98a21177e21dc1c180f924ce276a108c5e504221ed43e7421185f614942f2858503be28845188633070a1ebc27e855d113621fc1a085650ba6149451789db05221c1c08890cb0efe00745e38211209e073c9cf47078f5e13f41c28c8300424e4c1088c731a8d0bee51085650ba61574269889b10fe288c4ff421186860af41c881cb037606f417d82f9042218822c7c7c9057d039e24080e684c303b413086bf06ae163c1ab8707000a1f242eb925f1d7e226c5b085b50ae62d04085921c8e0f0d5c3e4871916c1163e3ea83d70bae2d842c785b116e62d7c37b8706917728bc4ed89251439210650e86f7145d098635f8357045209841ab8229000a1f2451880a513b60e0c2da8c750aee17ac44e88a11d8a1feca098bbf0ea228848ca8c7314120a3c144426184c21f52416c3d11c19098605289db07ae1ed450e8a2f144231cc14882608f37233c63847198b6a12e62d88b7488ef16d42d88a1e842308441d544178aca105a1abc3571515105e20b931c86af08a41ab86be882f3cbc493435786ae27b420b845111363afc23b8c53094331cc8634477882e114444e8ec50bae11dc15e83410b6a28fc1c19413177e1d447fd8abc88ef105c2bb85b5285e2a5220bc7c915950d5e0ef8357082e314c8e592670aee174c23b80f90bd6227444f86bd100a23044f5887713c5105e20b85d7147e2b24a188aca88ef16d42d88aba882f27ac4f484b913990d5e3198c1f0f5e0e142f283570ede4c3c31d83d723e6042c36383c50942416425380a90e06308428f81870b0e105c345808308d50d5e2bb85ef06ae16c455e4357913a20a444d887f1d7e27b42bb85d7070a0d1c38c80ed0236467c23b8a3f15922af41ab839906960a6c76f877f003a430c0dd813520164a1487589688e330d1c44d8ebf11de227441487af070a1c641cc834b147e2b2454a829b057a) (ReplayFast.packedGroup 6 0x15dc3a8817f01fe04546298b09037a0de40c287f110a6215446c88891072201415d41bd8b62077c3af8b21003e1adc2ba889d01362c5c35e84c109f505fe3778b26822b03fc3f440bd817a2cbc5ba8353170502f600e8229059606f406985b10ada02f4629888f056a04545968b6706f2241a08aca550bde228445387fb10b6061452b8b21142a28dc96a82231b9d02f607f81df09a61fa45d58565017a16c459383df16e502f62b28a55217e2274450889f114e20a435e88cb100a216c0c28b27165a295c07f87e909ee07fc1bf87510eb202f44d286a50402089c38b86f10dea052408a817e81732cbc5ba839d1855022e1ce88fc803b00740f089ec803b078405c801d13ee077c0458a310b6a086c1c08a21047a276c14788f501da28742328575113a2824130cec5097508f647a8c5283c3022c0f08357179e2b2a0f0c08b121e3afc44d83a508a21e5c5b4408b811602e605c8a2f03c2314c05c823d05fa28c211ec0b913da07846298c6d13b6098444780d118e6034c1848577223234ec111908683c302e40f0800513ed078605c89ed03c2077c11e88f5146108f62b285ef1142232c3fd889b1e3a0a5c29285e50f5e178c11e8a1c83c30784629826103be120405c89ed144227dc4ed8c6d0ada17bc44f87eb100a2284465889d0d7a20e407f837f0ec2304c3dc88c726b24a4416c84d50f161e920f0c0050172288431c89f681732eec1ab8ac9128602e46298a3f013a2ada05ccbbb1592250c1ab85d7094216342b2811b0bde226c450889f1d7e21fc43888050fd6078486385310a5e10ec3648149017602e43c28fdd00fe03ec61344a18bae17b444d8ebf09411c0e1c988631de11bde60492d0852b0a5449d456385320a744eb42d187e20b4211ec5c70bca4b5437b87030136158c1f8896908e608f2377c379073a2e422abc96522750e6e161839a899b0f3c7068e0f0afa1332168c8912476155c3a880f912b5038e14d82b0813b0a6c1bf942711421fec44e883911363afc2bb85d70182447407189cb02c60d5409f807f00a2027408982d105aa1f9411186ef210d1c1e1538345036a38346038e0e8c13081c1c3860918b51c0e14b86f725aa158c38b809b08e61a9493685ac817b01ec05e8c22887702044d386830876228a380c8bf018602fc50d412191363afc0908b1081c7030407146c98aca1eda2c1c50f0b051b1e1e684c1095d1afe925926f15e915d60408575125d1ade96a87ff124d1a9e50989e28d472e1c22c468b854a3c0a336cacf11de27da32fc78915e918e62e9801f0b621d8444293708bd32a841d08af48b97506c76990f28b933ec49a045638baa27e22abc569144514862e288928a3f16e443b45098ab6262a27ec57716690bde1cf82f689b70d5c543401d85960072130c2cb04c10b2607a82c8815702ac2b144b98726499c0ae85c91ed2090a1e1cef1078511de3d786c887570c7c38041e18ba607821c2c2b916fa492a1a7c72f01d10d069f381fa8667028c5084309908227b210fc3092762087c67b43099bce2f9471b42ff9322463217ec8bb13d90bde1d28aa085cb3a8c73d84831a2d0ace6ca82cf1d3d09d633a908c841f36dc75085291d21071672b821d1c1906f65af8abd164e0d3c5b94181965e2c84596892514ad04d631386a2824725940ae41058bae31d2020c2a91771003e39887c4800b00142f2817d001e0b2c020801c801f003c0ef408b8bca20aa007c08b0aee048c2da800f0596007409a85d70bd622747628181057a0d040828ffb235a1d4408887bb069648fa082c5b50bae17ac44d889d1d8a3afc08280ed1f160d2c6ba931d16bd04162eb810514e62efc1a5911d14d5060609185b5026a175c2f5889d1d8a226c75f85cd001e0b2c00e82ab000a17940c091f30216026c0de80ed026e3e2c8638feb069602dc4b287bd0f761a943a88521131e161c28e851f09b60ff425481c4837b50bc90e8b0115f203040408332830316d4a1785d7160631f45274135983e003c165801d05560ea41c281bd057a0d0483e813523e6042c7fd80a925ea1da48d6818109fa25bc20d41bd826a048c007800513fe276c0de879501da04dc08e8789068e36ba0dec00523e6026c08585b50f920b2c00e82ab0752179490e8c75141217ac040889d06663b149f180b7282613f408b87510c3a155a09ac123000a276c1c18a2118ea2efa091c577001e048c09a83410596007415582bd183e0ea40de91f31ff602a408691ad0ed21dfc088896f061203b405b93cf0b1a3e720dec00f02461f240de80ed0972046c9e780c116d106f60078123026a0b2c00e87c9020a2a0209ac7c90aee2c4c1d1911d16d1048e00787c9000a28c2082c34105560af460f87c907520e143a681b5021a46b43f393a5025225bc0a983cd25ba00d417b408b8bca00140be400f83be022c2f28005059600740be83a9070a0f3c1e887cf23e602a460f810b261e1dbc31d83d7260a1b1c253851f001e0b043ab858705f633fa045c0050bca05f41e885e50ef6041404580050596007460f82fd1f0e0bda082c3d10bca1f3c3bd82cb003a0ea40028347183e04140db81b9037a4b7424f800f041e0eaa082c00501161794165801d183e1f3c2e5877b0f2a04dc2f185770b0a0ea41c28105026a018c0378123099a0f4c17f41359f0e008c7a6820d17a5)) (q (ReplayFast.packedGroup 6 0x297208ac005161d039e4ed90f11421038e002822c817b157c28f40b98b6e4332052c00516c9027600287c71655010e2e78c33090a4624547401f810607d200ec133023d005e0c4904c800b077c00e801f0dc2010c0028a4b002e2f4456b401782ee005a00fc6ab002f001402189f70bca4e0c021800515ae15dc002801d03be005c370804314961f2457883830b6a175c00f85eb113a228476287fb28261ef43a8809d01da46545718adb0182038a04ec043000a005c3e48af10b6a105c571401f808600144fb809d073e1e5c0028043013a2b7c2eb801d03be005c3708043000a007c453885b1066290a04ec043000a27dc00b85d7003a077c3708043000a2b5c5738a4b0f9231f457840178bca4e0c04e85b5008600140ef801d13ee2b5c57785d7126e17b4525889b014a3afc00b866c813b17949c18043000a077c00e89f715ae2bbc5788bb7111e292ca13829b11363afc336889b1d7e175c0ef801d01ce02f2021c181013a010c47a80ed0b6a077c05c857307822ccc5fc921c8087010c0ef801d022a1b8404e8bd11501060602181df003a027437081150302086c539818516bd06065b485d516ea2a041ac801e82430ec430d81c31dea2f3419f4115813a0ed42f2857702fa17bc0ef8043022a0e5c9758751003a1b8404e83790b9a2274453883910b60eec0c0835525c24e1406480f9024104561cb81df00864bac3a8801d0dc202741da85e501da159408a890d0c761d94254896702fe05f40ce85ef003a0ec41bc889d114e20e442d83bb077e06041aa828b0c36070c9c28283050203e42a0836f1d69045608a8a730532507a0dec5e1121624b20cec0c725b9061614c88228087010c04e4181800a095a0bfc39711c104864d68122820b4874783919481c7020430f409d813a038c0bb85b5020a18b2071c09d1642119405cc8671139027604e81210f92038c00e81df0dc21f24540837f05560ea42bb85ef11363afc0bf80ed02ee28c42eb818116ea2da4060816302220d140da80b9045e447c3f3939500c6021c1e68fe5227506062bb85ef113e1fac44e8839003a03fc469876105b219f40c58345234905fe3e481bc824302740ef8b2f0aee0e5c9758751003a1b8452b837f000a223c2f7889d113e20e43f5865d02422bd41a481850572231c07682d5164e03e415481f303f6103c4b481b70be9048604e81df165e15dc1cb92eb0ea217bc44f87eb0f4a1dfc32e8005003a1b8444785e502fa048407685e125c204bc063817e824315dc0ef92eb0ea217bc44f87eb0f4a1dfc369801d0a4a0454593863b0eca12a44b38189038619ec15486150e79027625a819d013a038e5898aaf0572077c2e688ef13a6202c75f8b751072226c2b985ef168215941f88c5301da44c4540919501f20dfc4e2409d803a077c5db85e501c603b40bb809d0aee27fc51789db0bde0a6c44e8839054e231c2668a20813b02740c08b10813b509c00e81df176e226c75f88ef12c2293c04e8b0081c700740ef8bb70aca17bc0718aa9003a077c5db812105360a9c292879502ee14944ff8137023a0962090c17713b5038e44d8ebf0a4a057c09088ef023604dc0718a4e837b05dc518931d16d106763ea819d01da05dc002801d03be2edc44781e1145e15dc2eb81bc83c306740768177000a00740ef8bb7111e17940f089db0aee0a6c1538345036a383470781f1214a07ca0f0c5d7000a00740ef8bb7111e15dc0dec5ef11363afc073419d8aca17bc44f880511363afc292801d033a05dc517811b218e1b244d380d90e0e2cfa0cec5650bde227c3f58805114221c4292801d03be2edc0ce817713b610ec14d8707141106762b285ef113e201444d8ebf218e1494002801d03be2edc44780bd01b21b220c2caf503be173400285d30aca04742f7889b113e21fc40287eb27f206741688b1683033a0c4774017875a0e4c1038b8724ce02cc1518c5b0c12090c64581c30002167c00b8f530ac20d148af90f682ff06d415483ad067e0e6c01c865d03e9039e3e483a90b9a0a9c1a281b503e207cc19b87e712b21e3c780862705f6117423182810d2e17c205ec8a11196226c75f801d0752175c1538345036a07cc19b867d1f361d8a05cc2a7068a490a045c207075a2e1c25482a5040e0eb45c3868b038633142748244803b00740bb808b154202e46298b0912a502e625a81df011600741148aa106f2377c44e88a71072216ca0d83bf06aa0a2c5848bdd26fe499a045c01d02ee007411480b90702022c073817f01da314c58480bd0b6a077c59084650aea22741308b1682ff007411488f50171039e00e822901720e0410d85b5164e241c5af408b803a08a405c83810b6a1ed40458c530302241c5e88a6a811702e400e82290436039c1c085b50f6a077c2f285d3217e022c44d8b21185a2cb40c08f1d262a3c94059856a81cf2c9c1ce829317a229cc7d18c52817b0e742e540b9803a05dc25a80b9003a08a405e80e70dde2cba073cc531612077c00e8abf0452103c2bb85ef1142229c3fd885b030a30b41448b16817b12d405c801d045202f40738b2e817b007411480bd01cf1ad40c240bd83be1b4c2b28c2d1bbe228444f87fb100a02f458491190512026c89d8b16817b499c2c880f925222c5a05cc01d045202f40738c170171039e07381df003a08a41cb86d325d6) (q (ReplayFast.packedGroup 6 0xec454781c90c9a45241648747215605cc85091010ef23c0c0e781d10df2131c0de80e31b5e363c09f8cbe80b707dc04e40438b9e30cc3a886d50516010c0a9839d048e062c2eb809c80af089c3d284a100ae05b40be828b0daa269405b81c900b607de14982ba83931c3410383b1151e19345de416d82da06fe050856482db1b544d28751013a04544aa818b0e1a05b20d6cabf01c625220b6c0a501860aea02ec1df0229015e11387a500ae05f4250873b01420d2402e80e30f2a397202ec4a1122a02841a487390f5e17840b6896900ba156c0df85890a02143404881c9000e00e405781ad196610ea0e4c9690e52024448a87510e720a2c05b80b5135e127423c8369076243bc0bf8965173e1dfc261805a837f24542be828b01421d4408a858d0aca07841ed80ff05fd01764b485e109421cec48a8739072e173c02e8ba7037e1b7472985710b1906fe3d781bf281e188c26f84a4837f1ebc207828880bb0e5c3d781bf07a6017428941bf8e5e10ea0b6c5e101420d2439d89150e72173c05b8153037e156c0b684fd065208920b6d1890bc20e5c2e787af039200e435b81f7222a42840b68ffd0aa507de35b851711e23ff42a841c9a5ce11c48508517123a3dea0dfc915231202840a985e10692223c39c83970b9e02dc3d781bf0efe05b41708cf516a644842698523089e13ec02481c925d214fc29a825908d507260e481f689f71ebc35b8ffd021e15645618441088e1b4c256444f8072113c35b889489a74e7448e8039021d05b62f084d90a2231342d68553060e05b41a0c09706e906fe05b83410eca1444733939d1dee42849698675037e428c7318df51c961094471434185c24c4c7338d0f01aa32fc9b48e5c80b713ec06184d280af05f402b8abf0f5e173c050805b01b2035c07187950692343c72e8cbf00723e64096811d1b5e05bc9b292a6825b16d414c855e80b7028407187950692386202bc4a1016e1f742f080a1111e016c02b80070fc9015e050888f072e08f425080570692367c096931102a64bac6c2813f195a019c041806903e644cc34490a0825b02dc0d28067257207ca02bc52509420d243ea8dc10682367c4678f35010e076c02b8e0b0ca6109431d8e1080b7223c11e8525094204b43f383490faa37041a088cf1e6a021c0ed8e0b0ca61094708805b0c751f9e44787e580720d241a0c3410fa91f762f087af0762045c974812d024e02842e78397111e0d243ee89af007207ec4ac869106ae187426f85ad08fe1b4c97589650e6e445a3eec3970f5e0834895837521ae30723eac1f103e600e47c447c582ee14c23dec0a302ee15da3dbc0bf018213523d2c4a10f92089a3ccc80b101a210c1868c810fc11e5e1d1814f108e07f4938478b823a4c8a3bdc06b20151dc606c8d248edf0dbc80642a5854a3caa243c475090d1db6106912b013209fc77d8efd12511da61d68a628ecf0ec41c98a65106a13a23b1cd0b19de050c644475f8ebe2e2200dce0f003636123afc8fb00923b223accd111d2a120c73a47579c6a302c71145d18d1217423aac29d0fdd1d362bd841f27223a5a1cec1e1073a0aea2ebc29306f2506c2eb89c110a5136e26d82930ad51b663d682268b271b642c9472f9c86394c2198e548e330d249764717807a384a166c39d03fe0b34499470f86862f7a37acda9196e050c72946f1930a4f2421c842f1d111bbe40c8e508cbb17041ca43019ed20c04323865c858b0b1440046cb8c9623e2364c67b002f005c0c346a18d4216b235bc4d909c2043a32fc65f1651151e2a38a270b591ad63ad85b911a91ac63ae875b148906060c08a708d5f0bf42d646ab993e36ac0a28d7a8d17046c08e89fc8cdb0dc400082f88a5f0a5c147852e8923119422880a524b6089a109c375067e1244109465d809210221b1c363256d117622e803f212d18ee8288b98800b00144614639800a2b92316c00513f5189e002936e8c3f001452f4615800a4c822f7c005254917b60028a388bd700144f345e5800a26d22f1c0051685175e0028a908bab001456645d3800a2bea2e5c00515ed16d60028af28b630014586459f800a2d1a2c6c00516e115de0028a0c8aeb00144f94573800a2c522b6c005148d15ae0028ad28acb0014576455f800a2932298c00513a914be0028a788a3f00145364509800a2bfa27dc005163913de0028aa689ab001455844d3800a2a72266c005142d12ee0028ae0896b001451544a1800a2dfa232c00516a911460028a7c8877001459e4417800a2b621efd1fb082a119a1e0c46f058a11aa045c2a1011604f49a1839307810b162c08f68827b0a8404583ad268604f4254914905fa0b14365413d8da24d8a045c8a9011a0e4c09e83df14f6022a1efc6d101150f06103935d1de10d664dc816286af12a4313828486a715c447643378c7a22d217ec7b10f66061a16ac361211d0b4615786d726510aee0028ac4830b061450242ab855627bc3ad89f485571d7438742a79cd61d4444c8e711cd90a8e8748a5a8513144c04880b484c311bc4b8846c84b3130423f4257934214249f887dc847b0014529422fa1560a0a116c00526f908a61c983b910c6090a113c0051701086e70887a31c1d08062dd887883c3001459541df86f20bfa0cec005145906165008a0324b62742050c0050141060653786b10d5e) (ReplayFast.packedGroup 6 0x10c1d780a125c204bc0678bb7111e06b46c68964835b0e5c9758cf522421b4c3da870b00861ebc4b4817f05863d4c1338271067e1d0c0d985d1095a07d426090a282ff25a41cb92eb22421b4c0118f7b007212b439b84c100f616247a385f682431b4c1cb92eb0b9e02843d781210bc22f9c7d8896520461de2090c0a1072e4bac67a91210f6a1c2c02190a7072e4bac1d785cf0f5e145409081750b5a3ec427280ef01ea25a49338375067e09c481c41218b4204844b2815b82a63e52090c6d30b9e41b425884c107a501de369839725d61ed438580430b9e1ebc486815b00ee04ac092861b12ca3f4c23d873702de08ea03bc15b121a0e5c97587650da61ed438580430f5e04843c88f9b0cea01dc0bf8063035a263c03d85870bee05cc28941ad82b61b4c1cb92eb035a054c28b85112276084e2fb807a835b169c2e78969092e124c45e851a82ff05cc11d85a7012a033c1838023073603da03bc39725d61d940ad87910cea3e6c777876b121a1b4c3da870b00860ebc3d781750b46263c03d8b390b0e020403b80870bee32e4378902f07d625a203bc58700f619d433b80ed002201dc08b817f1aa6398c6fa8e4b04ba103426a417f863207a40f18bdd042504860ad80ed121a1b4c24087b50e16010c1d78305014204840ba85a3131e01ec59c8587010205fc0d68f75205222ac6ec866b1926337466d86531956337c34a862b0d76097491c88b8835b1ed438580430c66019c19d833f03d20dbc1888977047a30da0bfcf49010e18ca090c39725d61dac48687650da60ebc2e787af02fe05cc0d68121012a02344524121819e12a4090423b931e1404289807b1e92021c2fb41ad8ed61d9436987af002e3c9c23c898f035a1404289807b010e1cdc2fb417f872e4bac3b586d300da0cfc1b7817f002e431423c87230e521c9c97289771baa46c20bfc06d00de1a2433d872912ee223c8d8415b872e4bac3da870b00861ebc970812f0bc213645f4840f02b611e4291817f12d226b43c790fd12c9077e1f2807a8393025441741a9871e16ca0c8c307171d05961e283c906e9056e09792e1137628649c3407b80f605ec21d41138c32202a03dc07b162d027e2b4811b1b6901ee0ad809f154601ec5a0843b16660a54089407b813e2a8c0ad843b1666030c03d82631832296a03dc15b087601ec089415b88762cfc04f8aa305261f1c5a08b3302f224ec504409f82b6027c4d88b3282b710ec089c1791411027e52d82ff1412027c56d839f0226506a04fc2ff1412081c001838d196a2be404f8b4106fa077c101409f887630643e3809e8227214475f926f1665027e59f807b96621c2c1da87d1076a0e7c38587d7053a0efc4288ebf10ae232c35683970b9e26040ad80b70fde1ff40b0807f00f6050c04d809f0146044c3ed896914b6205429e86070c0a064471485ff047603a20adc1a9053a0efc42a880510ae232c42988731052214475f839f072e05940ad86a50546269496888a90ea2062c0cb8af912aa2b6a0d4c29d077e215c3fd88511d7e0e7c551843b017e2e943f78161013601e40a186070c0a1c520b2c11915f2044414e83ad115206d41ad8a5b05460f6c267889682b705940b085950b16122c04d80d520d225a2093c1d703b20c84038841703a606a423881270f5e0bf432383f312fa056c0998f8704b1056e0bc8490824f0c8403882891e62049c0ec81d7035211bc0e485450a9611c40ad84a5079e140c1a4415b83b2075c0d4846f03920a24190807102663e1c79881270a96105c0e681d31e6a056c00c85c3285a2f9c1b0844e82b7056ca00815917ce1264968428982f2049e19081d903ae06a423781c90a8a152c2388071082e3cd414483f5094a0f1c093849d0a8200821e3c32103a601c40998f8701610a260ec81d7035211bc0e4832100e2105c0e98f35051211bc2a2854b02d60f1c058444f88fe1a742ae43c7974e056c848849c85130c840388f3302663e1c0be83c727be0dd41038259a80202c20d4c1d703b2096479b81a883bf177459941a9864201c420b81cd039206a481681330512006421d817b0692428435441a9864206a4088817702f202840ef441783ae07240ec832100e24b9c33c86770de20a2417fc17908750a2609980f30a9e177c21d42599e6e1bc2116c3cf06420d220efc5cb0ae624fc20b41c99156076419081df03ae11bc0e487951d4207640eb846f03be15a459d41df83b2075c37841c996761e2457c41bd9d9e192c0d9851308f210120d6c5c505fa061c1e685130be1068e1e7882c820b22443798b1880bb1edc2f580c30999015e298828f0bd5010e11387a50942015c02185cf020a30cc3a8817d013a0efc050885706921fec0df805d01f225a404d80dd027e0abc6a1816b1b3d04160f081bf02fa028411684a10c2a0edc429885710721fec1a48115057204140d68c030346147c8f3859e834717841db88570ff6214c41c85cf0f5e13642d681a30ea2244c07c8969013603820d1c9a5122a1b049ab8d42820b0ae430a83b710ae1fec429883910a220fc1cb92eb0ea2077c07c80ff12d2026c06e8081027e3b44071858d020a10ea021c2270f4a1284021816d83c20a64228405b8ad60a642b6404382fa010c02d81a30ac9016e05084da80870b2c1a485cf18660a2c3d7804324ce25a4053805b0e1a))))) (q (q (q (ReplayFast.packedGroup 6 0x372c23781831b3614fc6e283e508e1060e07488d10306370c8218dd101d211bc4b1857b07de374c29c84ff098d0fbe22d879d1b95060e237845b1b9603a41f28dc5080e01a46e985f519e62344273857b006218bc1e384a103061cc44108dcd1116120c1f7447191fe370a237d09f01d111ae7dc8d9a88bb3c8c6cd445b9b82116c0f78ca488b703a422f808088b3054c227c13f1afd110633f87850f4d10fe3a4843f1c9614b4733443f8a521bba0eac8090b2506ce2338e9900ce10fc6fe867303aa38a43898e9b0d2e11040eb81b3201111060eb8f76887f3a1c033843f1c523a643898e9b22be3a843858f770f3a3a7c3e08918887f1c2c74c843f01a6093c0308659035e209443684110a4a378a21fc1e91eed10ee809843b10b110f63a1896c887719bc0d944398d2a009221bcd75164d10d62de8b8c837b177c0de8e96867b14a47f3833d1b891096212868487cf10941f34433884a2192218c4251f791046212841080f710f403d442f886a01ea216c43700f510ae219807a885315e403d407d80fa01ea213c56700f5105e218807a881f10bc03d440d885a01ea1f5c42b00f50f96214807a87b7109c03d43c9887201ea1e3c68300f50f161bc87f082eb05d472a415b9e8a056a1dcc37313450e861d486088737177c3a641c18b8e070219bc71d066d0e2ea0a85e8867f0d9c336432d8c821172128c3a104a10c8616a884a86371b7c23b431185520c420dec5bd0bbe2bac26c8ec90cea146c7a3800703790bfe82484d91a010bce2b7807a8547019c090857f0af6100214ac0c90fad0a26103838707520dd2131cc6b0b590206040807a84b3484c1a4425790121e347d8910f08f625ba126c62520da12bc2a984791211072e1c782f302b900a679b843f039a19e401481cb049a095c855836a84af3cdc21f8441039a19e401486f4849b3cdc21f81cd0cf200a40e580cf819e383211dd39f019f033c65b420b9a4a050469741c78b4e150c2a2833e83871aac4ce8141028632620e0c76523d106b60a18d191b61062664881890282051465041899b2a35f40a18c9a82ff095c238807a82eb38343888e5882e73b74365840482df169c270897b0045056e455908d04fd04be206807a824b0eb41408283041a09343b74109873e32ea081c6cf079a0bf49bc40ef89560f32067c0db1a11032638580430f6a1f4a04bc17902ee004c3e9408f8b32383203bc72d0959019e23786f100f5010602082a900ed010639986cd072e1ed43858043075e1ebc0338041132606d41ba8721041a02c401c861a80cf0e5c3da870b00860ebc0b5806704e2070c35140778f6a1c2c0218077025e06d40334077934a25a4050888f0f6a1c2c0218f9108a2087c4ab8109020601da033c041018e03243da870b00860ebc05087af0b9e004c4478969038205cc18385ad01de008c01c80671f621de44ac81f480cf24844d240418f6a1c2c02183af25d206d43b4828322be3bbc4d2400f8f6a1c2c02189690212040c07c8013002e006c1cb85cf0082269448a800f0d82019c03bc5410621019e1d7823d23ee4ba405880ed00f215a40a6880510aa0efc0f0404186de1ed43858043075e25a408481030b9e004c00b801b0f5e1d943b585110a0e01042f0817301da119403387390e7601dc45581d5024101de19a833f03d2429c33a812080cf019c1c5835680cf08f42b48d0301461142020c96b019e1a8200dc7b50e16010c1cb85cf0f5e12144f886d5235e006c4b485110206141c020820b134606242f0817301da11942b485ff05760ee40e3873b0e4e38e2020c2af0491006e3da870b0086121404d8066802f004c3da870b0086207403b8097024a005c05384ea802f004c03b8097024a011440e87b50e16010c1d783970b9e02844478ff7016a50040ba92e9011e054c2d080ed170e005c4d289150a3a1cb476e845908b644ba00bc3970f5e1ed43858043170e2074325850d080a056c020831b0036070c2548459151a005a0adc7b50e16010c1cb87af214e4044309801b847a006c39d85691ca501064478041047a056c39d82bb014a15a40618d6482b7110c2b48c36824b011440e87b50e16010c1d7839701421ebc092812f0c36218c048808f111e0dd41968fdf02b605bc289415b922a1f5204bc077002620743da870b00860ebc1cb85cf01421ebc4b483070a2e040c282850f13e2269448a800f228a223c360872d0e3e056c097856102de02c42d688f1012e407419686c882b727c42e787af019e05cc895823d1fdd033e2d6809502e901de009881d072e173c3d7801100ee25a428b85050a7a269448a800f0d8211fc2d68173010602c203bc7b50e16010c04d9311090a019e04e82bb014a0a4c4e140138f6a1c2c02183af072e173c05092eb00ee448467a80cf05c204ac4b492670026019c31181b30e8e2e1c19f81b72071019e05082e10da61ed438580430f5e4f6c39d87370e4e130403d858909fa056c034806700c61d5c141823c82b701ec00a85f7047a40a42a1806f2619004e0958007002633d41d783970b46125c249896b02ea47dc0378063170e1de44ac812188d629d403d40cf81420e5c975807722421ed43858043075e1ebc09085a70b4611ec0d690a702b625a40bf8f5301d60b0c0ba833f04e2033a0adc0af12ca186c0ad41ad80ee048423d87b50e16) (ReplayFast.packedGroup 6 0x49e405240c982fa0aec1e880a1134a1d441cb87af176e081c1d4828918b6091415b809b22f6062c376819d014a11942b28987018239bc1e4887b110220e440982d7027e058a038c36f0ea608c419c80710321008625f858107e21374233817f00d202144b280231f5a025401040ad86c241d2053c00b098d007e02e80d1001f0f3c6a1400b801e131414a873b0e4e003c00586910982131400f80a1221606d43e9805b911e05f40fa90350081007e262800f0016016c260846508a2078405282bb0146270a007c4c509820f4400781770e4e1f240508232801f1314260800b0e16010c3da849080170abc005800f0e4e101a007c00b02ee002c26284c1067a1f24100400b898a028407a800b090a1314064400b898a0a5400584c102a6029c056839301ea0abc34884c5075e186c00f8b870fa60e4c15786d5002e2694122801b2669002e1c98237098203d4157869100b613143938731047a0924104800b060e020c3e982c3001e04ac1a442c399fe0692005c2af14ee091c16a810f05c23ff47b4800b157e1f4c4d28f91224211944ab90a71e4e2e8c3ac423d8762452410382af07261d9c4d44237898a25a43e940318c5e00c421940f5898a05f202dc05b0e4e130426280f50f920a2c050817704670804092c345036a0492100c2bb00ba06742f78227130e059c4058ec50aca21742dd8464825b3edc3ae838110ba0b642d7926081eb016c39384c1098a0a2c050817d0d2203d426d823d025a1cc4123818b0fa60e7404e89f112d21d4407c884c825b131411e839302fa1a4402d83af051602b40a980a70c36007c096886305864aaa096c05b07260ebc26284c105162e1c34887270376020c0fc81f50002066c808859d0fa6061c00b801b15a9007e1d78237046604b40dd801e825b3fb497b85a481eb0a2c2428bfb036a442c10680f5016a40d48bc40f5890a01043e9405b898a0f9414982bb098a130423283e5025a13141da870b00860df405087b50e4e0a2c2dd820100b612ec1c9820714ca1cc494488f712fa26a442888530ea2026c0538ebf10e6121c93783e30aea0ec4912893906ea03d449e8638840313141f2812d0e160804021412d898a0f941da870b008613042e9812d065a16ec1c9873125a2062c3ae837d0f762394475883b10b60b4c1aa83ba87cb131408a84c5014215941f783ed02ee131438580430f5a1c9c260828b07020ae41f2840d082e0ea421185770f8a11d43de87be8847053c08c924b07461e6220bc7ad00ae492c128880b09ee2fcc2f6440d87da0a2c3938407098a0ae43858043070205dc3d6819d04a20aea203c1770752081c8bd873118b50f9626084c505721c2c021838107de0fb40bb80a10f5a0a2c2f184cd07ca13542dd83a90f2e4bea1f7c4c501421594262870b0eba010a1f6c4c503c10f9e26c83b887cb1eb428484bb05720e0412843c9930e037c052846526621fda19ec4c501410cb605085d4864b03cc95f430b890a1f5a107c20f061614ac2938db285e32c947294097811a025a116c1530385025e04b80cc82d7129c0b541c9920a0d84152416b8e5a05fa028c1b500a102262b2875d044d01567408e9107d63362029c5bd09b23a5c0e485ac80a31284297829b0bd900fe3c48b10805b32bc2178e1a804f009c6e4803f194a00b41e4840f085e372c0748dc51b8619ac39b8776805b00fc65280271b9205146bf8dc100a637140168dd30f421e7c6eb8dcb1ba221bc0ec83cf203636f448f83050fe500b6029803f194a009c6e48dc1028a35fc0168dcb08da1e8c044402d807e32940138dc91b82050c6cd802d115a3742016c05100a6371401680271b9200fc6528dc103b236f4332841110d6222c31b8dc308aa03a2029c0271b9200fc65281431b3605146bf80eb1b82014c6e9854d064a495a029c0271b921e846e5844901d1014601f8ca5004e3724028805300aa366c6de8dc51b8207646e587a102d5060e784841082d7108c6e94089a05e374201fc0e91b82181c0b581d71b7a022401f844b1b8a01842318dcb08ae370c3178659004e37242128fa5116235fc3828fbb0fe61044182811d0a4a3dc46cd416b807e12042318dcb08ae370c2258dc503ae36f401680271b9218bc3d08dd300c21964208886b10de222c80d83e70a921fcc3d184e71afe0c146e882f1262500fe0138dc902d637142068dcb01d21cdc82b80271b9205ac6e2840d1b960f6c6e18fc9065a03a4247896301aa00fc07640d58bbe2fa201fc0271b9205ac6e283db1b8600fc06a846a82d7198403480271b9219ac6e5842b207e370a06ac525004e0cf46e4402d804e15a46e44027830603a4230845b004e374c30280a103ea07ec1ee83230691009e302818301d2118465284531b8600b422d8dcb0c5e111c6e280550cb2028401384810862217c7dd84110a5a05aa013c605030603a42308ca50142116c0138d3701aa33cc0a98d7f027e05ae6e08d9b045a07d2013c18301d21184652845b1b96114c6e184471b8a015432c816b1b3614b422c841119e621ac4458bd7004e139c6e6879d137a37420b5cdc10c0a05ac46e418388b6372c0c18ca5082e371422e818308b6372c65280e9085a370c20b8dc512c60f94247849b0a6e04fc6bf86030b050f9622d8dcb030632942168dc307da113a0c1cdc10306075c6de418388b6)) (q (ReplayFast.packedGroup 6 0x1402e8be0831f02540468f1e831b138461a416d843e17fc53041679bb60752092c0251e010276301812080b70f8c03c867d02fd0136053800b037e01343fc8803014a0304040842901be053404d805a809b1f24026822680b703e40b6404d9d8a016c1b7809d0099016e02d809d87a202741d282bb018f1c9c092405b87a2029c9b5809d0f92002c02d8727024a0aec0ff845080b7000c36c814f07021f8415b8164809b002c04083d1013a261c0af805b0e4e049402e82bb009a0a3c228405b86ca0dcc4c3815f0512082402e8167101e1fec06f809b014e1b5c04e83a707a2002c1a2873720f6499c02d858d03f206ec183409d8142029c3e486d9130e0f440a7870b0086189c063880b013a4dac0fe85650c6a045204ec9870c4e031c405809d08a105b61c4922a818f47d47d58508813b1c2c02183830c4e02843e486d9029e02743f085650572045204ec70b008620e405081fd013a15943ae8216813b002c0408627130e0f440af804d016e01743938d20808302fc08c82b90082096c9c4405b8492091c53b836f039e3ee419a40418572094200dc631031d005e0639220802705dc04e87d703c2028400d84510fa6004c35286d308ca028c4a882bb111e06d41888041055240d449040138fae006c0b687d303c20efc0d58691001621543f58853107220a422880a10aca1794385809d0026005c4d284650ea2028c872818d035a01e40bf855b0afa130c3d48abf00b61e143c08425057622cc32b8950835b006c22884650146215c3fd816d01c906ae42a880510ae1fec0408429029a03e44b4812d8136039200dc1e1014215943eb830b073a0aec14983b710a620e4762801b044e217476a83930b761a94157812d0166119200dc7d7013a004c00b801a80b7004c04e894f090a0c4415481b500b502760bb87d702ee02720c0c3791006201441c885512e90276050809d0ac901ee279807a813b060404e87d280831214020418182fa06040d581ad090a05b20d6c1f703570efc42a880502fa163407f8181075e06ac3e985e1077e21543f5880510a620e407f87af0026005c2e78397014e300c2b888d3056e053433e805f00f20484299817e835705f44ab8585029a1f4c03c8081002e002c78b4181822a1c2c02189b30b1901f67e493cd11cd017e09f826280b30d941b081f505b607e2018c5bf1fa500b66868e5701b632f42318e6908ae391c2308e61005a15a42258e4f08c639a432c841100be01846d68df7118a22dc20d402d90d6222c2b88030804b0cb4320868f004a3cdc0ed802d00b10096196802d0c7a395c3468efb00fa0cb401686410c7e1a3c3058629030219841818f571c86396c6f98cb71cb235446d4842f0d2a09740128e530efa39720c0c02d0c821a3c70681ed00b101f6321832d01d200b4320863d0d1a1a3c305828b03e2198403e88150e0a06b40d5828b00fa20543828180835b182c3308d59049e06060c08df28357093c43480ca83032124724407d9c8607148be40599c8639241f58cb680ab1c0454c8eeb155a288201bcfe51e9a12c2016c02d0c0e0b64016c02d03b207bc32186410c7a1a3434780e9006e01640d58c0f102a1c1402a405980b201f40f78641089a060429d8cc28303060434780808303016403e864303de03a4016863d0c7e334c66b8c9b043a0b3c2798bf5030206fa02cc64303de190401b80e9005a076431e868f0c1e01642148cce80b306b4118842f1bfa3a6c60788150e0a453474e872b1aca016426b83050cc63bdc75041ad846239e473e8cc31bf2303c10e88150e0a453473f872b1aba135c33182f31d0230040d64231846239e4661840f1ce508c6118842f07d63a1a118ccc907b6333a03ec2d30c8603a401681ef0c8200dc347863d0356303c40a870500f906ae11e8e7c80fb00b40ec81ef0c821a34347805585861a3c34681ef0c8200b40ec807d05ae45341188d59049e06bc0d58663060a0b5402a42d79bf20fac6fd42d58c1e453477b8231846239fa161ccc3199232a41618849049e3562169c68f0a16190431e82d302a612b2169c68f00061a3c306860b05a500b632081eb03de1a3c196802d1c52386c31f8e3105aa11346d086290d1a18f40ec8e2d0c161df41818e331bca0b5a196c68f0d1a41ca16cc68d1d6d0b5e6f780cb087238ba0c0c48103b207ac0f786430c7a1a3434784c901d2060410a897d0c2e45f440a87050cba170c16b82d90586356453d808b070e0e341a442d98c1a182ca108f471eae004423f853702a6062216bc6410c1a182c0168e29195e0fac71082d3a8423d1ca1c853685870b0c6648ca91d723352161c3eb046245346fd41818c86120426480e90c8218f431f860b0586256424084c903be0b4c0c0821d05ab32bc1f58e20830312042648983030223ec076812f01023322169c3031e8e4c4405842c39c5a334c11e830301b2359a11ece8b07d6334a095c60b025600447a3404f82fe013c25642379b260b3c74742339c8632dc2168e54809f20f434c804e84630fac74642238c0a05fa0c8d2812785058e34d8098827f0d042d6403781d2506401b8cc2807f00fc5bc412b8c1a0ff423f40f58102052a064c82b02fa0aec06483d10942269407a8451053602844478345036a20b48b1930b03e103d625080a1111e0f3c0ce862708a20a6c0138e130446) (q (ReplayFast.packedGroup 6 0x1343358050809b01340068043176e01b40378a65054211241a480530bf60daa029c0130f5e170c2ef841500a601c656a8ac316ed01be038801280a7004c2ef87af0b861b6c26c81c1226216b40c3847d060d014615081f8809b004c006804306922edc3e3805100a61f8c0264053802601441a487c70cd60132028c013072620748d78172801b004c029873f075a081c4958bb707262e1c9a18a6511520a843ec800d00a22b5440e8b770c0a061c031806f0cce0172028c0130e7e29944549343176e0a841c987c70f5e081c1d68b8700a2056c6f1833b0142022c1c980888143079433386f68113004c03180892361022e0098393045207940f180898c0e004c09083c102e50036009839300d615843718b77001a0e6a038c607044501b6302801280bb11b410940578c0e004a029c04301161b843e840518026177c2bd8052809b1324119404382f6004a020c8ab024100de0128692805b15c461f401f83ea233c0334013806e01b41e8801f005a031c036802d0082007c1d4801301420f4404481b5068a396c3088b0522c500b6064819d0c4e0294060814f006e1c2c02187b50f5a004c050806d022a0224228856524960dfc405880f005a20e431a87fb21c2085c10c80dc803f01b40bb804d00da0f4400f404d809a004c036817700ad01360af80d10f6e01b41e883cf057601341478d42809b004c2284041800a01b2009c06d0082004c0168005006e0e9c18280a107a2029c067805d068a038c16885cd24ce2f74059936b0156036c0cd8071016240640268c95037e1d7402840e3808200dc03683d10026029c06780050142080206dc2d124ce2f749b581cf06de0cd462b9024819f0e9c1c39343040e0f2c37e8b870ee9029e03680410026001401b84190375010606480cf014e0104292862d026e038c3ca8db6819f00dc385804300da0284064856507021eb41e8926717ba1b849b580f903160aec0fe811506be053c0ce4041822a00dc385804300da02840648565070200b43d68215076a1d740ce80a508ca053c4c380c124960e1402092c70b7611d45b7881301fe03ec14f85970f060542064c17700db05f4009829480a312d400985b0806f0a440be80050f9d00b61e8803702ee00b409b83cf00d900b60bd834500a200dc0408079000a01b406d81a5019e0324466800b0b9a055c04586e70c3e00b49cf40db868a01b4028803700f205dc0a9939f01b23d446a981451a49032601b838902ee06943bd815c80db01b40288079056208b406d876280db01440bd803700f205dc088862d02860d141e8822d27d6383a028c17b006e001415f817700a2046c0ce405182460f44064817b068a01b401b808100f205dc7a8813106d6117c005805103f104c61a2855b0102350c383805c82470f44064817b00da04c41a2808100f20ac40288883024504c61a28081001604c2064c17b02ee00dc0408005026e18b43e7879501c6002c6db406d879e05ec040800501920ab4040807902ee01b4348817586d621d4067406d855a01e40368111193a033a036c03702ee01b409b81318562048e03c80db193a33c2036c2ad02f60014250803700f20dac06780b301160aec46682971b3d00de0bd80a1006e048c036803702f601e400286390dd60f44098858908be002c25083dd079e05d406c8e1682eb35346b880db0e2633ac8c58d72826313d4718406d806e01b4091c57d010101b60bd80a107a201e40bb8123026217341c4817724ce05740578fe500da0f3c0d5412382f6028400286eb0c72048a098cb5305c20332091c17b079e0f440bb8e1701b6029c0d18d1c808f01bc7a6403782f602841e8808102ea048c03c800502ee0d1401b81c50262209c0f881f9008e43d2098c34507a2020403c81ad273e04c406d81d51ff23fdc0da931683ab08ec005861f0dce34320e2c079024605d4040817b07a2028401b800502ee06ee04580d0806f0d140bb80370166034410883a0806f17341c48177068a00dc4d6815d12ca02bc03681aba1f233fa01bc3450356011c6ea90f5273633fc01b41ab868a209c0f84175824605ec1e883cf02ea06940a989ad035a04c44b280a6824705ec1e88123035506b603c83cf038506ae03c80a702ea23140d581532352341406d814319e106ae03c8188824705ec00287cf02ee06ac7c3817b014201e41c481ad01021a442e6806702fe01bc1f88f7b024506b6260808083570f4403c83cf035632340a9894683570f3c1e881a502a606aa0d2c079034a03643e141ab80f205143b8939e82eb01e40588ce902a6339a0b2c07919ce33a2053c0a70995032600587ce800b1ebc0bb87cb0f9200141e881ab049e03243e081650dbe0a241e784a10996396c0d180cf06c6079c0ba8e5522be1e7472e41a3a156054c90d91d082cb1f2c3e484a102ca0a6c228416587a21f2c05083cf02ee06ac12780c90f821a9400287c90942173c1c48e1702ca018c18981ad0e2e118c0d141ad84f6076c0ba8461043505960bb87cb0356093c06487c107a20f3c70b80a1111e009c00287c90f5e32b40f8827102ca0c9c15883dd037215943f182cf1b0a054c0a180cf08be383a0d5c17701a20012007ca65036e008a002c7cb0f9212840bb8005049e03240d58177033a114414d83d1014a030400741ab891a240c81840058f961f240bb80d30942) (ReplayFast.packedGroup 6 0x6f601f8f4a83770a94142912b06ca06e605a8088835b311c590416d80de05b20d5ca110d72276a003c17f000e019a00ec071003906960418066834733347758a20833b128c2044145996e05147294195946217745b441938162111410740c39416030c4f0418f802212ba0c6cc311dd5062e0c98f65084902ae3a880aa82fb4bfc789819482f71a643744179847e20920bbc0571d4105d6921944d248613c419d4151a48a276a095c809030d001e0ba8b8b0006136403880630b5a04ac2028979000e05420bacd3908020814201860b22fe019a0b9c1df05e639e20b6c07100c60ca2090c1211c51038e68380e2826b061c254813482bb01c42d3869d230615420adc24702d9055e06080bf1549054603180dd001230a20a7c2af005104960388037024a2402098c4d9272d00a60fc802903f5048e2fe92e6824338841ed8e1a8027063c0094115831a004a018c0310025013e0278012821f10ec00940fb9f86004a010c0210025038e61a801281bb10d400940d581aa004a06dc1bd0025033e60c801281930a8c00940c78ebe004a055c8110025029e3ef8012814b2bac00940a18a06004a04ec41f0025025647d801281173b240094089a85a004a043d027002501c62ef801280df15ec00940698b02004a032c57f0025018e2de801280bb1f1c009405382f2004a028c7cd0025013625f8012808317e4009403f8b86004a01dc5c1002500462df8012801f08e42e4400d9872004a005c013001a170c53281b5036e003c370800b0bbe0044969861d0f6200ec01f857b1586043a01fc013001a06dc0da8179001e002c00892d300763cc426f81b921420a845328c35007e08a4087802911f500fe009800d036a003c005801125a61ec430e85df0dc2170c561403b80261ec430e85df0dc20e4c2e1942d1586218a008c0130016177c00786e1001a06dc0da8a65072605e40088039285a218c270854f0076004c0dc82a109d225f48808f37098a477201dc013072650b443185df0b8618743d88ac28073004c2ef8f3100b90046009800b001e1f1c00681b714ca0e4c2bd80390dd64d04431810f2859002e009800f0dc2003415081b500860e4c0bc8011120a07440e681cf0016180c1628040801701bc0ba800b08410046009800d001e42640bc81b5026e06dc021839310c6004401d8349045900ee0da81370372073c96884e909c60b1c0a980f68023004c3e38011007306e415084e925a2074453d80130952180439e401189c60b1c3a7872501ed003e009800d036e0a840da8a6500860e4c10381790692003c01c85a70b520dd413b8c1109c2004201cc01302f2010c150800d036a06e40db8a6500761e541ea8039230e15ec2bf9097010e00dc04e4039802600340da81790086299415081b7037200ec96987b10f2a177c30e85c300721544798813324ce2b0a01cc00d036a1e5402182a1001e0d240db83930a9a014402b87d1103e00e416f81d102fd00ee0098349072600ec09b8f310266177ca169267007e153c028804d0fa1014601488f11f1a07ea026c0130f5e499c2ef85c30dba2b54561403f802615ec2bf8fb90a7e180c8678037024100ee00980110bbe154c2ac857f010e1952007c013001a06d40218349037206dc1508393040e05e42e1836906e20b24193803b1ea6439c007886313361db45758095115617cc037403b80260a84532839302f250b49338863058e1e4c00885df0aa62bac301857f009a021c01b8232802300fc55f400d801a010c1a4803b00a2014c348804300221f42029c00d00860d2401d8051054200441c9820700c6346c1408ecb0e5a014a031c013001a01b401d80430692070c1508393285a346c11740478026177c2e18c35008e16b202ec6b70aa5014e0a98ef0807701b401d404d9c9a3da4968403b8542004c021803b001a0e4c0bc8053009a4b440f1806f00d2407a026c053001a00440218393009a0b7c0598337267d01360098053008600ec55f800d009a01747ba915f0c0e083a02ec01303c6014c021803b001a05e4041901f00dd014e0098a6500760e4c103817905060a0490d836d285a090c0f181e70bf2004c03180cd16a622347a685c305d616b42838c4104ea0a9a01dc013001a01341c9820702f2170c2ef805300761adc2a8855300d2439c40f82a104863bc4000915f0b5a3d3414140538542004c1c9942d02f2170c90d92670bbe00340268207050609fc6ce836906da207c2d680691a0d01360098393040e05e409b8325257e0a842ef80eb1f0e50b4141827f06da4402008c013001a0e4c0bc85c30f5e2edc008804d0bbe0a840368039064a4afc03285ad01d650b47f28d9d050500e60098bb7009a0a842ef803900a62774446884480a7004c01c808300ba3f0c222841300a5017600985df0f5e170c038404d8026010c1a487c702f22afc150803f8f2a04dc01f8daf1c3212dc14e868a807f04dc32f803f0d0e0a746cf401180da004c026800d00860d245db839302f2170c03785df00ba0e5453282a103e20224045841f09b219a43c990a10382235c47c813300220c6a045c0130bbe0e4c7fe942d0482269498987448113004c2ef818d03863a5c087406f957e04dc3ca843e80bb004c2ef87af0b86017440e841f1f86151c0088f3c809b004c006804306921f1c0268f8d00a1013600680430692)))) (q (q (ReplayFast.packedGroup 6 0x37603680030d22015c10b818f06563f4202cc05d00a22cba022d04106023dea003c0030d2207e402c82ed068e3e12001c051008a014c0018a2100ba001c593805d008a1c2c5ba8a2910a23afc8fa8200818f010402b810327ad01de02b84790d86063a022c05d01ba031c00380430e16011403b92ef11be3afc8fa81fe80ef03740218b2e808b03740218b2f01ba0204179804300ee0e4c1c78045148101de3ad807701ba031c00380430e1607fc04082f300ae47d4060880b101e1af476287fb2526037c352809b095a24c4044407781ba010c58d8b2f03be01dc1c9884f14ad056e256815a829b0abc0a6402f80c600ba06dc06f01b508e60328c5c809f0eb4027407d80ae01f2097c5a9025d06861548356802300443634025804a06820c1c0610305072e01f81ca846b0194973423380ca2f8a03ac06900e908c6348905c845f019488a422d8d2244e200bc3b1002d08ae2c88002844f01a426e4223855e2f7210fc0632289085e02b873c840302ac5ad41c781562aca098c06f026105ce03780fa82db1b5c043416b80c614620a6c057078504be2cd81c6825b0e8c1a9410d851a0b3206ec10d05320a4c17980070102265c096838f00ee04bc12a80dc825f3bac5ac412d825a002c7758a88825b3bac524410d818e001c0409287015503767758a80818f001c040800300a6288417980c701ba03d414c8997025a0e3c086412d966e27d2086c0530006288406e80f52356215c3fd829927c20bcc040812d011203e465d40dd8006014c5108057055e0e4c03b80dd17ba4dac1f4823481eb3bac4ec40dd9dd6283a03bc00300ae12040538076818f014c0218a0680ef01b40b940458b7203fc42e8ed90299001e001804300a6001c51082f3008a281a027c1b5071e0d6c1a182bd04ca2f0c4b7404580a631246188a310d6a23cc3bf810d13ed001e021839f07462bd417b81b500062c9c597835506960e643ad8d7511ca201441d800702220d6c9bb8ad6800f010c0018b2705e603d2001c06d00ae000c076812f084e3a1c0408057000603b421382168007015c02e816d000604c40bf809502a6087a001c00309b2001c0a9804501b9001e001816d00ae001c001805d004a087c06340038082015c01f84d9172a05b400180810086013c03b83fd07fe129410091f3069232da03bc057026205fc0a98076809f015c02e816b0dae1254027421f808201bc8f9881b05fd086e479898d1441086669a8d6d028234a2105c20b1aa5085e7ba8cce842702ac5b34203873e4f0c75f885123562f6453f41fd9c0e028437541e183aa042c1a480570de9075602b8188835f015c74c41a98e6600a20bccf4d0b5904d62d3813482cf00fc0d4412594221cd458d412380da333a07ecb73053a2c9a05dc5ab0b4e1294a008045175102e657a8119140d02be0428083004502a626c806f010210a41e3816d024a336a038c0a9136201740388053145d01c614c807100ca01ea038c053072e0a64273805d076a08542b8807b077e21543f5807127fe1d443d4867d015e33d489086ff00ae400a057c05d00ae07148018e53056a09b413493ec80e30a641df88550fd6215c465885310e626c427386a50f8202ec2f3867d0f3a01c40268a11042602e2038c071201238a475081e9132a313c05740bb8f8201940388e651c761ea40f4867d00ae05fc97380af903a1254259407b877e215c42a8871100a1fac2b88081078e01ec0a640a980a601fe14c83bf10aa1fac42b88710ae201745b3837b143a01fc04083c7021201ee03d87a880ff1ebc02e83970406287414c83bf10aa20142b88b6709ce0dec1da821500ca013403f809b011203e4084814900f2044408c8e530e2a34140918b0103d609bc0b3900280ff1ebc1cb8203009a019414c83bf10aa1fac2b88b6709ce00ec03f86a514b21d4426187a90efe19f47bb8e291a2a400c0f48995015202bc1308efb1ebe078203fc1d5143a0a641df8855100a214c41c882910a220fc2b8899f06f643641158ab703fa0d746018ae3196a2c0408c824b061e0c340a5814901761e1c0d7807f01fa05e2101ca1d05320efc42b87fb10a621cc41c882916ce0dec5a2821101c21acc2db8897091631cc0fe835d0b2a300c1018ae3196a2c02109c9b1066508460518b44841f28844d88b5e840b1114014420180223f4c257896f049a1e3c887400f89d21b44362800e830719940c140eb89b2017400c80eb02524874017833f0a8d04fe18b813e831718c40c541ff81562c7a0fdca7f05322cb20f3d25923d904be0f3812f015507de06082aa83e301b472941e78b1e2afa0f2c0131d85061e008818708f21b1a0f0c07125ce105417e8bf683b70bf41f9800283b3014c0ec83512836214475f8a1124de02aa0ecc0511635055e23482308187055c06141d199c6326a0e2c0571c51070e02b8e0c806f19ac01b40ab8156014402e8053157e2c845b48ccd143902ae036805d0386071402980ab085202040ea81d106fa2da20eac39f1439074600183bb1976215407c880523a6036a055c0ab03850716029805d16d2070c5af8bb11439070e0288b20815701745b4804100da015c1be8053143a0e7c5148eeb10a62d7c76284d90156162c2dd8a3504062d140888b011e5241243c6878f02a626fa055c85d250602ac57141bf85262b2209ac4df0269) (ReplayFast.packedGroup 6 0x442c08b805300ba1fd40e480af02ce45842708793007206f2008c041022e00fc32382fd01de00442d684d909be102472681a100920d84044401180ba12640bd800f82e2002a003c0ab001e015c0018691002208bc00386ed042e014c01f805d002a04c401780c722c2412c0168045003e0e3c4a6879301150116001869100da015c233803f0e162f546b78d5f1ae234ac2a18d771f49007e02e8051100e0aac4d8813b003d00be00880150262003c00180570d2201b40bf8085045e001c376821700a601740288499011202841bb86eb2736018406e8045100e0aac4d8801f92e61ac451e4015801e000c02b869100da00440bf8085045e0f7c00386ed042e00fc0a98015018e018423d8167273500560208053001e000c02b869100da00440bf8085000e1bb410b803f002a025400f8b530d6e440c2d68bcb00ba015c0fb8c6e803f00440018691000e1bb410b800f002a0254028805302a601b402b8467045e0f7c01f805d0202188400f8649005e02641b992350a860d0c1c5805501170144584806d00061a446a392151a91011602b8d6a805f003c02b80030d2201b4008822f07be001c376821700a6037406583431aa9007e374817b02c5005602e916120961914488400f8082000c02b869100da00440bf808508ce08bc1ef80070dda085c01f82310d8a003c0c78ac30a9a08a40f18f768023010400386ed00061a4410b864700a61a9402280c3002200fc02e8057002a03bc00f8445005e16b426c8e4d016100be3238499220605ec10484b8803f010400386ed00061a4410b864700a61a9402280c301de004402b80c911ce022c05a8173013a428400f901c802b010400386ed00061a4410b864700a61a9402280c3002201b402e80570826316400a85a71fa212640ce80a1005d0056001869100ae08d4041806d0826316400386ed042e191c02986a5008a030c01f80150175030e001805705fa3fa42098bc8808b017402880030e022a64618837d0776214c02a8ec507e2246c06140118082000c34880070dda085c323805300a201b401f805d00ae054c02481550022011405a8409092a040c9db80bb01824ed47f740bb80a2015c5848d44816b0104323803f00ba000c1f884d9020d011602080030d22085c323803f0462090c1f384088023000c34880070dda085c008801f01bd0046024939b05da035a003c003000e020c022801103c602d46ea80bb01ae028205dc041000200fc05d8be70b5a259426c8f6881af000c036869100ae03aa05ac0070022078c022800301060214029806d0d22015c05a80d701d744b480440d780da017402880030d2204c4060802d276a1bac17182f5274a3e5a05ac057000608bc06b81530169035e06b87090c1a1a7434f81a70132059a05ac04100061a44036805708ce08bc01f8d5704161c242a2913c802301040228003000e0214029806d007e017434880110826111403080eb02a602d4098809101e2085c825802d1ece151410c40f1808203ac022800700060044209844500a2014c0a98131007e017484087090c1a44f43b98545005a2c240368d2d1a8e0504691402d80da014406086a7276a00b2075c041000e000c0088413008a014c01f80eb0e121ecc34e869f17ce026405740eb80a2015c06b8e2f01824ed206ec05d0e02458403680510b4e05ec3a0821f01821a9c9da85710eb638ea06bc0571ad1032e036813307aa443a030c0410006020c042805100da00fc34880c708f611e43848217079a126412b81670e31004602080450006001c04180850a4a01b4348805708ce03742a881730aaa04542d384df0472259400886530cde19dc06b8c6300c21044437901b0196212206bcd631c4e035c68940dd8082000c348806d00ae119c0418085007e03741f883f301d604a44b7901d04ae259401881870e3e30ea075c0410006020c042805300da0174028869102660c943cd80190a9e07cc59186a906910376001869100da015c2338083010a014c0288239013a407494d81331e620d24a0080a0808b01040018007010602140298051007e015c1c9800f008a088c11480f301e204a41dc83b3048a017c38f818f1fd211146304045800e003c001805300da1a4402b81e3003e119c2a68c731ab5007e020803f000602140418001002a169c0cb81e3001e0e4c03684451fa24e4400f8f6900be03ac198401f808202cc62b84a301b9003e020800301060214036803f00ba003c0008197033600542d3910f20324a342d3806d000605ac00f80b302d9007e020803f00061a445e2801f00322b0c881869d042d007e1c988631336022200ac04117ce3042007c0410726000c041808500da00fc11182290032138408a83b908260914881800e800f0104036803f00061a4402b823500ce05fc20a8029000e0e4c00a80df044607d400f8323062a24d46cc90490642003c022808881bf01041c9801500061a44036805700ce05fc014841500a206640e6864f04b236641d5816f0aa5005602080030d2201b402b806702fe00a4028803f0a8a049c0fa933b04b2000418e813f12dd001e02080030d2201b402b806702fe00a4029803f002a151409381f50002375406f85ad092e001a00ac06d00ae080400a8153016108e6204932d00f908060288b0883f31bac153418f80061ec411c897c81bf0bbc176808b1ed1)) (q (ReplayFast.packedGroup 6 0x3b140108436800f0144550400180ba014400082af0552001c055801100a600544ef8a9f14660bdc8fa925b10162a5c76280091aea2a6a00ac001000e0144029801101560abc5038a57002a1774089925e802b00440038001055e01445418009164d004602c800780a6001c000828b00ba02ac39a8a30800f0004157828b00a20efc4298ec50156014c0038009024a1cd40d5891a80130004399801f0006089c2ab400781560a2c1548735031a2882000c00700022314020805300121364000800700da000c0b9892d0096011a004c0070006002400a8011088a014c0f240118082000c00a808500f20044003801f0002002404b88c5015602dc036805d0d22038c08a811f0aaa085c01193b70cee024c00b803d03e6014c0e580a10732009200bc0b7003a078c028834900f202ac00b927707324f1c012c0f900ba01440128a2114623bac503402580a24e3408c80b91362293a00ac0410022001c00f80010012025c462805100da000c3488057046a019c0bf8029045a076c1f9834901de061c10b80310c4a4204160827d04be008c17480f680230024003801f0002025c03b88c500da01440018691046205b427680e322ce09640a74009800e00740208007004a0004462801f00da00fc001869100ae002438f86fd0df609ec071802700220f540bf8553010a16a42708a8511921c0c00a819f050e078c01740098002001c462805100da000c3488057042e0024209802d02fe06a40088647069209c413b82fd05d20622016c0030012104c3488217000e0094000805d088a00b48b0904b0f2600cc01a80030d22015c753806d00ae1e8474f403580ae3aba019c06d00061a44019879f0f3a06ba019c06d00061a4402b8ea90f463a82017c06d00061a44153402d808200fc274818f26f10096001869115a20f6410b4001800e000400ec05301a100464308002801301b4001869100ae119c03e806680030004003801f00a63d32000c007003e000400c80530199000602081b5075a001c00f806d007e000c34880570012008c046820d05021c7c37e80270e0600c4008817f08ce005400081e30b5a150c2a290f6802b0104036803f00ba000c34880570ca207cc0ad81fd09ce13642d6803514c20b94625906f01d10046003808d00ae00c4182852500da000c34880250c963da422181f306862d4c1a780e9149608dc15981831c061e8c6ff400980da000c3488057001202140bf8f6d03e9001e020801f00da00fc001869100ae001c00a8011075a06d4110836f06e608342d68be7025e316401140118082001c08b80110e3e00540138053003e01b401f80030d22015c1ea801d02fe031c042802d02663044011820d0fea054c496805700061a44036817f0066075c13f8399005e01b402b8d271a6205046b2402f815601b402e805100ae03045108185005e03d414c8e28806701b402b82f0805b010400180570d2201b400e817f010a00fc00a8007022e031c008871f004e0f54029801f003213845f3855306ce25f479881b8803b001c08b80110e3e0054013800307e60104003811700221c7c00a80270c96000c1fd802507aa007c03680510d223da400e801909c21aa42a78349040900760038117002a004438f802700060fec029801f00da015c00e8133004611143fa815302ca33a4650814103a1009e020803f026a1aba012c041007e000c1fb84d90d5d0056020800700221bec029801f00da00fc02880030d22169c2d58027004a005423f8ac3001204cc0658553005a11142048029021e042c1a4402d808201b42d38025003e014c00380110df616ac01f8015158604cc2a980cb087a1c7c6ce8027081611cc05586ed00a2015c04a802d02b600bc2ee80c113721afa017c571144100b602b80030d2201b40bf81e3011d009602085ab0b4e001c00886fb0e3e01b401f805d00061a4402b804f075a06d411080ad06de083402f80210dd6202425483f30ca200940bf81e312de05d2013c0410b56169c003806d00061a4402b84671fa21544013804f1152375480e4027808216ac00380110df6045c029801f00da00fc00a8ac30039007e03680030d22015c20a81a4802b000c348800700424b7437084810b4e11cc008871f0dda02ac029806d00ba014402b8015015a007c0bf8467010e01e404280af0816054c01682cb0f5603dc088854d005e4f143a88027006600e42c5819513fe23dc50340398066288425e887d100a15c40a540338bba0d62013c0ab01822884036800300ae009c07485711cf23a6c10e817c804f000c3488027006600e402284ef1c3d00ce2b8806d00061c2c6c48df10066196c0c5402f80061a4402b806d02fe078c017404580da000c34881ae8073000c34880571b2d00be03680030d22015c7bb402d8006015c348806d02fe021402e805106921bac0f981a707aa0a9a00fc05100061a447af83f507e6059c0d3933e802b000c348802125ba16ac02e805100ae09e4139849f06921bac00a8f5f011d005613982790e3e01b4001869100ae05fc04381cf015e0564328933d09510046003806d00061a4402b8217050600440bf81d7002a12640474015800e0a0c02b80030d2201b410b801102fe073c0eb808508ce06dc08b803f00ba031c00a815302b204c40dd836906da0be42a181f8802b010400180570d2201b4008817f010a) (q (ReplayFast.packedGroup 6 0x2afc00089ed143a01642ec8f58800f0004032802f00b20344003402180022842002c001144215c4013881d0f5e0014010805d00da015c006800f00f50036000803c800b00045108027001a009401e8001142215c40118abf026e04740024023800216dc5ec885310e60e4403889db143a008c3528c448047008c8664025800227fa00ac05703e100360298027004a00b40008a210ec203fc1cb8571142200f42db8015053a2f640c083c510aa0524444811126a20034076402d800227da013c001004a009c0298a210002014c019803d00f601341df88530d7a01b4000857103e2003c1a183e30f7227da013c001004a014c510802d009a009a019c00100ba2edc02840278002009c2b8805300e2276c933841d123e07c2016c001019e017403d803c804f014c55f81370002009c5db805d077e21444ff8a1d10fe04744a54027800200bc02c80d118e627fc08e8d34804b014c0008a0680271ebc01d806b004d003e72989951c51003603287eb110e13e426893750091001603680571b69000602180010182177404187af072e00344d882e7004a016c0198bb70042002c002802d007e065c07692d107ae1a940278076801b010c023800f14ae01d4009800d1635004e00080c123ce028c3fc927910523192006c043008e00040078a5710622a8403a8083018201f402b806d001a10a40408039199d003602b806d002601d40af800d22de38a42b880728027057c0768f51013d0036004896700da015c0af939500ea011c1cb87af164e15c4714826704d60dd4006899503ca004c77686f4801b01b402b87af07e6003480181af094e01bc020896920020b7435b400d85f6012c3a584df001901f602b806d1aca10a42b4857101da01ce0048b26801f010c02380830f5e00040af800f16362edc02b80d1005e4014550400f8086011c00080c10bba057c0628aa10042081c00586bf1016203c43987ed1cde1bb400782a1032e45ec04d91c506d21a9403790ad219a042c2db8b2680b7000406085dd053a0b9a027c00124de202c43985dd0b6e04b45d690cc8073000c0f68e28806f015c0914003878e000a002c047248a06c44c68191000a0d3407c803901b205a401f870f00e9001608d81e7278500060418037000a000402d80ed16420a740c840018002016c07685db02be013a000c2130002016c07685db0f5e2c84010829d128a2c02000c05b01da0004528405b80b629ac00583d704262c845af829d00f615c403282a10389013e0ff804f12be071a02dc21302be034417b8b2118e606b45ec88511d7e05840368bd910ae1fec3aa80e100f2050c04d80570e2900de0218083010a016c04084290f5e057c01b837b10662154084880501f2052c08880db00fd00de042805b03fe0a6c1e3807307a601b421481af006e01f2042c0ed18ee2c8202dcb2100b6057c03fc07f041d016e419885711961fec429887300ca002414c8213168a0844359848901ca015c02d85e68107010c014407580ea0a7414d8a5680fb015c0ab81ed02410006000820280ef000407e4075800207ea039c00101510106020819c806f000401b406f80020cba033c00102b9017e020805e80c301042a3405d8002158a02cc00106110156020892c80a300044f2404f800226da025c0011f1901260208552808f0004596404580021b9201fc001162100f60008a2e807300045774035808216b2019c00114fd00c600082b4805f0004069402d80022d5a014c0010fa1009e0208178802b029c00a402580020a740df401585e60052011c09b02e1008676d800a803f400c33881b2803b000434e86fe8037000426c8699043e0cbc095401780821364037892d25be154200ac1df00ae01b473c40118082144c4d2400987e201343d79195046622bc06a400798e635b2001c05700da3a62000c0070022002400a80170532000c00080ed00da470a004c0530022001c004837d000203b40368343248a1e5409b89ff023a15a46dc401780a6001c004837d0002054407640038e660aa4157828b0022001c004837d000203b4001805318620ef44288ebf233e27b40d180e7021601d200ac0030d220abc0cb918f010a020c12982288023001c004837d000203b4922805313ee086c00881d90b76236c42e89db11d6002c42d83e08023014c004800700da000c34880570456008411383f113b627b40bf810d01061a944b285208013001c00080ed00ba0024578898d00a628c2004c007000203b402e8053146206c41cf919f248a03e4406834d12461c3c4218940800f01740288b2f00120abc00080ed00da000c3488057000e1b5c168805304560e4c059926704aa10640a6816d1ffa064a003c009000e093c00080ed00a2014c1c98a0716360bdc8ed85bb1016203435e8ec510861fac42e8ad7002203e408580bd164d00460048197000203b4028870f020a2bd2004c05114ae00040768569000e01b402e805100061a4402b8053165e281c1c190f123b602fc08d8b1b10163b146ba8b2707e2089c0bf846700e602bc0098d32800f01445508007000203b4028856914ae0aa4000806d00a2000c348870b00121e5432f8e3d1d620a7c41b881700220b2c0cb801b1bd10046000879500da01441a48e668013017409e40078156014c0288007140e0004076805d00a2000c3488b2f263a0e0c92d880b1636) (ReplayFast.packedGroup 4 0x10c0298001140e003414e8003000a00a4003800909b20f5c3d7806900c6015c00583490386003c0098011028a08940a98d8a80234afc0f6801900c23dda007c005001a000c03480fb002e078422281c080170014006829d000601a4031805700521ebc00384d9006a0e5c0048bd910aa201400781c30016015403386f50f1e07b400d900680171ebc1cb8009001e018c26c80350222004c094800b00f202bc0a380911391002e0058224801f1364031800f014a0c7418b805e801f0c7c18c805e80171ebc03184d9006a01a40a9809107f225bc0ea4007800a003414e800300d22afc2b48007009a0fc40074007957e003414e856900522f6442a87eb000a000c00389a50ea21ea433e80570f5e01a400f9003001e00740084007957e15a4014800d17b2215c4658005053a000c03486a50f821c6c00a879d000e04e43ca8176800f00040068bd910ae232c14e86a50e36001400180690ad200a43e080150f3a21543f58441072e214441f89f70f1627fc02b8e53001e001c75083f700160eb418c907d0089005602b8e9e800f07c40e281eb03a607a40ee8031035e37f401b80e9042a1a040154003810210a4001803703de0052002c02900a600045038001007a00040028051077e214478e8a210ae2009c03d8021000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35051 : (runProg 6 (evenMask 217) (s35051,get4 s35051 0) p35051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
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
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h60 h63 h64 h72 h76 h78 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s35051 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1050 29),Z5259,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1759,(R Z6372 u40 40),Z1759,Z1759⟩,⟨(R u128 Z2478 128),(R Z7608 u40 40),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3688,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1196,(R (R Z5508 u63 63) u127 127),Z1196,Z1196⟩,⟨Z1924,Z6683,Z1924,Z1924⟩,⟨(R u60 Z2639 60),(R Z7746 u40 40),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u78 Z491 78),Z4230,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1358,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1358,Z1358⟩,⟨Z2165,(R Z6974 u40 40),Z2165,Z2165⟩,(R Z2835 u127 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4585 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),(R (R Z5868 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2279,(R Z7207 u40 40),Z2279,Z2279⟩,(R u60 Z3002 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1112,(R (R Z5297 u63 63) u127 127),Z1112,Z1112⟩,⟨Z1815,(R Z6451 u28 28),Z1815,Z1815⟩,⟨(R u113 Z2517 113),(R Z7652 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3761,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u84 Z1228 84),(R (R Z5541 u63 63) u127 127),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1966,(R Z6771 u40 40),Z1966,Z1966⟩,⟨(R u113 Z2726 113),(R Z7801 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z531,Z4354,Z531,Z531⟩,⟨Z1394,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1394,Z1394⟩,⟨Z2187,Z7029,Z2187,Z2187⟩,Z2869⟩,⟨⟨(R u84 Z925 84),(R (R (R Z4646 u63 63) u103 103) u127 127),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1564 29),Z6048,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2318 109),(R Z7335 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,Z5432,Z1140,Z1140⟩,⟨Z1846,(R Z6516 u28 28),Z1846,Z1846⟩,⟨(R u113 Z2551 113),(R Z7688 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3820,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u93 Z1287 93),Z5575,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2068,Z6839,Z2068,Z2068⟩,Z2762⟩,⟨⟨(R u12 Z569 12),Z4414,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1440,(R (R Z5788 u63 63) u127 127),Z1440,Z1440⟩,⟨Z2225,Z7100,Z2225,Z2225⟩,(R u49 Z2908 49)⟩,⟨⟨Z979,(R (R Z4718 u63 63) u127 127),Z979,Z979⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z6125 u28 28),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2358 109),(R Z7501 u28 28),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1171,(R (R Z5480 u63 63) u127 127),Z1171,Z1171⟩,⟨Z1862,Z6588,Z1862,Z1862⟩,⟨(R u49 Z2589 49),(R Z7713 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3874,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1341,(R Z5627 u103 103),Z1341,Z1341⟩,⟨(R u109 Z2122 109),Z6867,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2781⟩,⟨⟨(R Z745 u16 16),(R (R Z4509 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1484 93),(R Z5826 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2246 12),Z7138,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u84 Z1028 84),Z5226,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6212,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2421 109),(R Z7542 u40 40),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),(R (R Z5276 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,Z6396,Z1763,Z1763⟩,⟨(R u49 Z2505 49),(R Z7633 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,Z3715,Z194,Z194⟩,⟨Z1200,Z5519,Z1200,Z1200⟩,⟨(R Z1947 u40 40),(R Z6720 u28 28),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u84 Z2661 84),(R Z7770 u40 40),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4250 u63 63) u127 127),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1378,(R (R Z5697 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2174,(R (R Z6984 u28 28) u40 40),Z2174,Z2174⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4592 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5968,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z7231,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1118,Z5303,Z1118,Z1118⟩,⟨Z1821,(R Z6464 u40 40),Z1821,Z1821⟩,⟨Z2522,(R Z7660 u40 40),Z2522,Z2522⟩⟩,⟨⟨(R u78 Z282 78),Z3765,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u84 Z1234 84),Z5557,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1971,(R Z6810 u40 40),Z1971,Z1971⟩,⟨Z2743,(R Z7806 u40 40),Z2743,Z2743⟩⟩,⟨⟨Z554,(R (R Z4365 u63 63) u127 127),Z554,Z554⟩,⟨Z1401,(R (R Z5742 u63 63) u127 127),Z1401,Z1401⟩,⟨Z2198,Z7049,Z2198,Z2198⟩,(R u128 Z2875 128)⟩,⟨⟨Z936,Z4666,Z936,Z936⟩,⟨(R u93 Z1581 93),Z6068,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2323 109),(R (R Z7345 u28 28) u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1145,Z5441,Z1145,Z1145⟩,⟨Z1850,Z6536,Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R (R Z7697 u28 28) u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z343,Z3827,Z343,Z343⟩,⟨Z1304,(R (R Z5583 u63 63) u127 127),Z1304,Z1304⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z6848 u40 40),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2769⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4420 u63 63) u127 127),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5798,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2232,Z7112,Z2232,Z2232⟩,(R u113 Z2933 113)⟩,⟨⟨Z988,(R (R Z4731 u63 63) u127 127),Z988,Z988⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6136,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7505,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1178,(R Z5486 u103 103),Z1178,Z1178⟩,⟨Z1866,(R Z6608 u40 40),Z1866,Z1866⟩,⟨(R u113 Z2603 113),(R Z7718 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3878,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,(R (R Z5642 u63 63) u127 127),Z1345,Z1345⟩,⟨Z2144,Z6894,Z2144,Z2144⟩,Z2785⟩,⟨⟨Z750,Z4538,Z750,Z750⟩,⟨(R u93 Z1489 93),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z7148 u40 40),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,Z2982⟩,⟨⟨(R u84 Z1032 84),Z5231,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1734,(R Z6251 u28 28),Z1734,Z1734⟩,⟨(R (R Z2457 u16 16) u40 40),Z7550,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1088 93),(R (R Z5284 u63 63) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1789,Z6416,Z1789,Z1789⟩,⟨(R u113 Z2509 113),(R Z7637 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1205,Z5527,Z1205,Z1205⟩,⟨Z1953,(R Z6740 u40 40),Z1953,Z1953⟩,⟨(R u84 Z2673 84),(R Z7774 u40 40),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z512,Z4316,Z512,Z512⟩,⟨(R Z1384 u28 28),(R (R Z5704 u63 63) u127 127),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2178,Z7002,Z2178,Z2178⟩,Z2847⟩,⟨⟨(R Z906 u20 20),(R (R Z4619 u63 63) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1533 93),Z5992,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2301 45),(R Z7249 u40 40),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3542,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1124,(R (R Z5312 u63 63) u127 127),Z1124,Z1124⟩,⟨Z1828,Z6480,Z1828,Z1828⟩,⟨(R u49 Z2526 49),(R Z7664 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z292,Z3793,Z292,Z292⟩,⟨Z1242,(R Z5561 u103 103),Z1242,Z1242⟩,⟨Z1975,Z6822,Z1975,Z1975⟩,⟨Z2749,Z7821,Z2749,Z2749⟩⟩,⟨⟨Z558,Z4378,Z558,Z558⟩,⟨Z1405,(R (R Z5760 u63 63) u127 127),Z1405,Z1405⟩,⟨Z2212,(R Z7060 u40 40),Z2212,Z2212⟩,(R u128 Z2880 128)⟩,⟨⟨(R Z960 u20 20),(R (R Z4672 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1593 93),Z6084,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2330 45),(R Z7354 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3614,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1149,(R Z5456 u103 103),Z1149,Z1149⟩,⟨Z1854,Z6552,Z1854,Z1854⟩,⟨Z2574,(R Z7703 u28 28),Z2574,Z2574⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3855,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1328 u28 28),Z5601,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2083,(R Z6857 u40 40),Z2083,Z2083⟩,Z2773⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4442,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1471 29),Z5807,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2237,(R (R Z7120 u28 28) u40 40),Z2237,Z2237⟩,Z2946⟩,⟨⟨(R u84 Z1019 84),Z5211,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z6152,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨Z2382,Z7509,Z2382,Z2382⟩,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,Z5492,Z1186,Z1186⟩,⟨Z1870,(R Z6624 u40 40),Z1870,Z1870⟩,⟨(R u113 Z2613 113),(R Z7730 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4196,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,(R (R Z5652 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2154,(R Z6924 u40 40),Z2154,Z2154⟩,Z2791⟩,⟨⟨(R u80 Z758 80),(R (R Z4551 u63 63) u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1495 93),(R (R Z5846 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z7160,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,Z2992⟩,⟨⟨(R u84 Z1036 84),Z5241,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1749,Z6272,Z1749,Z1749⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z7571,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,(R Z5288 u103 103),Z1101,Z1101⟩,⟨Z1811,Z6436,Z1811,Z1811⟩,⟨(R u113 Z2513 113),(R Z7641 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3756,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u8 Z1215 8),(R Z5534 u103 103),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1960,(R Z6753 u28 28),Z1960,Z1960⟩,⟨(R u113 Z2713 113),(R Z7797 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z518 12),Z4336,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1390,Z5720,Z1390,Z1390⟩,⟨Z2183,(R Z7011 u40 40),Z2183,Z2183⟩,(R (R Z2865 u40 40) u64 64)⟩,⟨⟨(R u84 Z921 84),(R Z4632 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1553,Z6008,Z1553,Z1553⟩,⟨(R u109 Z2313 109),Z7285,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1133,Z5426,Z1133,Z1133⟩,⟨Z1838,(R Z6500 u28 28),Z1838,Z1838⟩,⟨(R u49 Z2531 49),Z7669,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3810,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u29 Z1255 29),Z5568,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2001 u40 40),(R Z6832 u28 28),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2754,Z7846,Z2754,Z2754⟩⟩,⟨⟨(R Z562 u76 76),(R Z4392 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1409,Z5774,Z1409,Z1409⟩,⟨Z2221,(R Z7087 u40 40),Z2221,Z2221⟩,(R u128 Z2884 128)⟩,⟨⟨(R u84 Z969 84),(R (R Z4707 u63 63) u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6116,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u45 Z2335 45),Z7381,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1158,Z5467,Z1158,Z1158⟩,⟨Z1858,(R Z6572 u40 40),Z1858,Z1858⟩,⟨(R u49 Z2578 49),(R (R Z7708 u28 28) u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3864,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1333 u28 28),Z5612,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2110 109),(R Z6861 u40 40),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2777⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4467 u63 63) u127 127),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1475 29),(R (R Z5816 u63 63) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2241,(R Z7125 u28 28),Z2241,Z2241⟩,Z2956⟩,⟨⟨(R u84 Z1024 84),Z5220,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6184,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2393 45),(R Z7531 u40 40),(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨Z141,Z3680,Z141,Z141⟩,⟨Z1192,Z5499,Z1192,Z1192⟩,⟨(R u109 Z1905 109),Z6656,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),(R Z7741 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,Z4210,Z459,Z459⟩,⟨Z1354,(R (R Z5671 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2159,Z6956,Z2159,Z2159⟩,(R Z2809 u63 63)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4564,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1501 29),(R (R Z5859 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z7176,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u84 Z1040 84),Z5247,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1753,Z6356,Z1753,Z1753⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z7589 u40 40),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3433,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u29 Z1051 29),(R Z5260 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1760,Z6384,Z1760,Z1760⟩,⟨(R u80 Z2479 80),(R Z7609 u40 40),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R u84 Z177 84),Z3697,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1197,Z5509,Z1197,Z1197⟩,⟨Z1943,Z6684,Z1943,Z1943⟩,⟨(R u60 Z2645 60),Z7748,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u78 Z492 78),Z4236,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1359,(R (R Z5692 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2170,Z6975,Z2170,Z2170⟩,(R Z2836 u103 103)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4586 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),(R (R Z5871 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2290 u76 76),Z7209,(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u60 Z3003 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z5298,Z1114,Z1114⟩,⟨(R Z1817 u103 103),(R Z6452 u28 28),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2518 113),Z7653,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3762,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1229,(R (R Z5550 u63 63) u127 127),Z1229,Z1229⟩,⟨Z1967,Z6772,Z1967,Z1967⟩,⟨Z2731,(R Z7803 u40 40),Z2731,Z2731⟩⟩,⟨⟨Z538,Z4356,Z538,Z538⟩,⟨Z1395,Z5733,Z1395,Z1395⟩,⟨Z2188,Z7041,Z2188,Z2188⟩,(R u128 Z2871 128)⟩,⟨⟨Z926,(R (R (R Z4647 u63 63) u103 103) u127 127),Z926,Z926⟩,⟨(R u29 Z1565 29),Z6052,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2319 109),Z7336,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1142,(R Z5435 u103 103),Z1142,Z1142⟩,⟨Z1847,(R Z6520 u28 28),Z1847,Z1847⟩,⟨(R u113 Z2552 113),(R (R Z7689 u28 28) u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3821,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u93 Z1292 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2070,(R Z6840 u40 40),Z2070,Z2070⟩,Z2763⟩,⟨⟨(R u12 Z574 12),(R (R Z4417 u63 63) u127 127),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u84 Z1441 84),(R Z5791 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2229,(R Z7107 u28 28),Z2229,Z2229⟩,(R u113 Z2921 113)⟩,⟨⟨Z980,(R (R Z4719 u63 63) u127 127),Z980,Z980⟩,⟨(R u80 Z1640 80),(R Z6127 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7502,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1172,(R Z5481 u103 103),Z1172,Z1172⟩,⟨Z1863,Z6592,Z1863,Z1863⟩,⟨(R u49 Z2590 49),(R Z7714 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3875,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1342,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1342,Z1342⟩,⟨(R u109 Z2128 109),Z6876,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2782⟩,⟨⟨(R Z746 u16 16),(R (R Z4510 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1485 93),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2248 60),Z7141,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z2965⟩,⟨⟨(R u84 Z1029 84),Z5228,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1712,Z6228,Z1712,Z1712⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z7543 u40 40),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),(R Z5277 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z6404,Z1765,Z1765⟩,⟨(R u113 Z2506 113),(R Z7634 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z218,Z3716,Z218,Z218⟩,⟨Z1201,(R (R Z5520 u63 63) u127 127),Z1201,Z1201⟩,⟨(R Z1948 u40 40),(R Z6723 u40 40),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u84 Z2664 84),(R Z7771 u40 40),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z4251 u63 63) u127 127),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1380,Z5698,Z1380,Z1380⟩,⟨Z2175,(R Z6985 u28 28),Z2175,Z2175⟩,Z2840⟩,⟨⟨Z883,Z4608,Z883,Z883⟩,⟨(R u93 Z1530 93),Z5980,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2297 45),(R (R Z7240 u28 28) u40 40),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3025 u63 63)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1119,Z5305,Z1119,Z1119⟩,⟨Z1822,Z6468,Z1822,Z1822⟩,⟨(R u49 Z2523 49),(R Z7661 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z283,Z3767,Z283,Z283⟩,⟨Z1236,(R (R Z5558 u63 63) u127 127),Z1236,Z1236⟩,⟨Z1972,Z6811,Z1972,Z1972⟩,⟨Z2744,(R Z7808 u40 40),Z2744,Z2744⟩⟩,⟨⟨Z555,(R (R Z4366 u63 63) u127 127),Z555,Z555⟩,⟨Z1402,(R (R Z5746 u63 63) u127 127),Z1402,Z1402⟩,⟨Z2199,Z7050,Z2199,Z2199⟩,Z2876⟩,⟨⟨(R Z957 u20 20),Z4668,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1582 93),(R Z6072 u40 40),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2325 109),(R Z7346 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1146,(R (R Z5442 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1851,(R Z6540 u40 40),Z1851,Z1851⟩,⟨(R u113 Z2556 113),(R Z7698 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3829,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1307,(R (R Z5586 u63 63) u127 127),Z1307,Z1307⟩,⟨(R (R Z2080 u72 72) u103 103),Z6849,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2770⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4426,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1468 29),Z5800,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2233,Z7114,Z2233,Z2233⟩,(R u113 Z2934 113)⟩,⟨⟨(R u84 Z1016 84),(R (R Z4732 u63 63) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u80 Z1649 80),(R Z6140 u40 40),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2363 109),Z7506,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1182,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1182,Z1182⟩,⟨Z1867,(R Z6612 u40 40),Z1867,Z1867⟩,⟨(R u113 Z2604 113),(R Z7720 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1346,Z5645,Z1346,Z1346⟩,⟨Z2145,Z6898,Z2145,Z2145⟩,Z2786⟩,⟨⟨(R u80 Z755 80),Z4546,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1490 93),Z5838,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2254 60),(R Z7149 u40 40),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z2989⟩,⟨⟨(R u84 Z1033 84),Z5233,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1735,(R Z6252 u28 28),Z1735,Z1735⟩,⟨(R (R Z2458 u16 16) u64 64),Z7559,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1091,(R Z5285 u103 103),Z1091,Z1091⟩,⟨Z1799,(R Z6420 u40 40),Z1799,Z1799⟩,⟨(R u113 Z2510 113),(R Z7638 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u8 Z1209 8),Z5530,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1954,Z6741,Z1954,Z1954⟩,⟨(R Z2675 u124 124),Z7776,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u12 Z513 12),Z4322,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R Z1385 u28 28),(R (R Z5707 u63 63) u127 127),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2179,Z7005,Z2179,Z2179⟩,Z2853⟩,⟨⟨(R Z907 u20 20),(R (R Z4620 u63 63) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5996,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2302 45),(R Z7257 u40 40),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3543,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,Z5420,Z1127,Z1127⟩,⟨Z1832,Z6484,Z1832,Z1832⟩,⟨(R u49 Z2528 49),(R Z7665 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3794,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z1245 84),(R Z5562 u103 103),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1976,(R Z6829 u28 28),Z1976,Z1976⟩,⟨Z2750,Z7825,Z2750,Z2750⟩⟩,⟨⟨(R Z559 u76 76),Z4384,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1406,(R (R (R Z5767 u63 63) u103 103) u127 127),Z1406,Z1406⟩,⟨Z2217,Z7061,Z2217,Z2217⟩,(R u128 Z2881 128)⟩,⟨⟨Z962,Z4688,Z962,Z962⟩,⟨(R Z1604 u127 127),Z6088,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2331 45),(R Z7362 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1151,Z5459,Z1151,Z1151⟩,⟨Z1855,Z6556,Z1855,Z1855⟩,⟨Z2575,(R (R Z7705 u28 28) u40 40),Z2575,Z2575⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3856,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1329 u28 28),Z5603,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2084 45),(R Z6858 u40 40),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2774⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4444,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1472 29),Z5809,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2238,(R Z7121 u28 28),Z2238,Z2238⟩,(R u60 Z2947 60)⟩,⟨⟨(R u84 Z1020 84),(R Z5214 u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6156,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2383 45),Z7510,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3672,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1187,(R (R Z5493 u63 63) u127 127),Z1187,Z1187⟩,⟨Z1871,Z6636,Z1871,Z1871⟩,⟨(R u113 Z2614 113),(R Z7733 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4198,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1350,Z5658,Z1350,Z1350⟩,⟨Z2156,Z6947,Z2156,Z2156⟩,Z2793⟩,⟨⟨(R u80 Z759 80),(R (R Z4552 u63 63) u127 127),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1497 93),(R (R Z5849 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u60 Z2259 60),Z7164,(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u84 Z1037 84),Z5242,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1750,Z6280,Z1750,Z1750⟩,⟨(R u128 Z2467 128),(R (R Z7580 u28 28) u40 40),(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3495,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1107,(R Z5290 u103 103),Z1107,Z1107⟩,⟨(R Z1812 u103 103),Z6440,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2514 113),(R Z7644 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3758,Z247,Z247⟩,⟨(R u8 Z1217 8),Z5535,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1961,(R Z6756 u40 40),Z1961,Z1961⟩,⟨(R u113 Z2714 113),(R Z7798 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4338 u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1391,(R (R Z5724 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2184,(R Z7012 u40 40),Z2184,Z2184⟩,(R (R Z2866 u40 40) u64 64)⟩,⟨⟨(R u84 Z922 84),(R Z4642 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1554 29),Z6016,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2314 109),Z7308,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3051 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1134,Z5427,Z1134,Z1134⟩,⟨(R Z1843 u40 40),(R (R Z6504 u28 28) u40 40),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2532 49),Z7670,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z305 8),Z3811,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u29 Z1261 29),Z5570,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2002 u40 40),(R Z6833 u28 28),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z2755⟩,⟨⟨(R Z563 u76 76),Z4396,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1410,(R (R Z5778 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2222,Z7091,Z2222,Z2222⟩,(R u128 Z2886 128)⟩,⟨⟨(R u84 Z970 84),(R (R Z4708 u63 63) u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6120,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2337 45),Z7390,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1160,(R (R Z5472 u63 63) u127 127),Z1160,Z1160⟩,⟨Z1859,Z6576,Z1859,Z1859⟩,⟨(R u49 Z2579 49),(R (R Z7709 u28 28) u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3866,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1335,(R (R Z5616 u63 63) u127 127),Z1335,Z1335⟩,⟨(R u109 Z2115 109),Z6863,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2778⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4468 u63 63) u127 127),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1476 29),(R Z5819 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2242,(R Z7126 u28 28),Z2242,Z2242⟩,(R u60 Z2958 60)⟩,⟨⟨(R u84 Z1025 84),(R (R Z5221 u63 63) u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6188,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2395 45),(R Z7539 u40 40),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3682,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1193,Z5501,Z1193,Z1193⟩,⟨(R u109 Z1906 109),Z6676,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2626,(R Z7742 u40 40),Z2626,Z2626⟩⟩,⟨⟨(R u12 Z462 12),Z4216,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1355,Z5675,Z1355,Z1355⟩,⟨Z2160,Z6959,Z2160,Z2160⟩,Z2817⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4566,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u29 Z1502 29),(R (R Z5862 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2269,(R Z7177 u28 28),Z2269,Z2269⟩,Z2997⟩,⟨⟨(R u84 Z1041 84),Z5253,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1754,(R Z6360 u28 28),Z1754,Z1754⟩,⟨(R u80 Z2474 80),(R Z7597 u40 40),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3434,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1057 29),Z5266,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1761,Z6388,Z1761,Z1761⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7614,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R u84 Z183 84),Z3708,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1198,Z5515,Z1198,Z1198⟩,⟨(R Z1945 u40 40),Z6692,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2651 u20 20),Z7761,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z495,Z4246,Z495,Z495⟩,⟨Z1360,Z5693,Z1360,Z1360⟩,⟨Z2171,Z6979,Z2171,Z2171⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4587 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),(R Z5910 u28 28),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7227 u28 28),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u60 Z3007 60)⟩⟩,⟨⟨⟨Z35,Z3505,Z35,Z35⟩,⟨Z1116,Z5301,Z1116,Z1116⟩,⟨Z1818,Z6456,Z1818,Z1818⟩,⟨(R u113 Z2519 113),Z7655,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3763,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1231,(R Z5551 u103 103),Z1231,Z1231⟩,⟨Z1968,Z6794,Z1968,Z1968⟩,⟨Z2734,(R Z7804 u40 40),Z2734,Z2734⟩⟩,⟨⟨Z550,Z4362,Z550,Z550⟩,⟨Z1396,Z5736,Z1396,Z1396⟩,⟨Z2189,(R Z7042 u28 28),Z2189,Z2189⟩,Z2872⟩,⟨⟨Z927,(R (R (R Z4648 u63 63) u103 103) u127 127),Z927,Z927⟩,⟨(R u29 Z1567 29),Z6056,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2320 109),Z7341,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1143,Z5436,Z1143,Z1143⟩,⟨Z1848,(R Z6524 u28 28),Z1848,Z1848⟩,⟨(R u113 Z2553 113),(R Z7691 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z320,Z3823,Z320,Z320⟩,⟨(R u93 Z1293 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2073,Z6841,Z2073,Z2073⟩,Z2764⟩,⟨⟨(R u12 Z580 12),(R (R Z4418 u63 63) u127 127),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u84 Z1444 84),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2230,(R Z7110 u40 40),Z2230,Z2230⟩,(R u113 Z2927 113)⟩,⟨⟨Z981,(R (R Z4720 u63 63) u127 127),Z981,Z981⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z6128 u28 28),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2360 109),Z7503,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1173,(R Z5482 u103 103),Z1173,Z1173⟩,⟨Z1864,Z6596,Z1864,Z1864⟩,⟨(R u49 Z2591 49),(R Z7715 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3876,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1343,Z5633,Z1343,Z1343⟩,⟨Z2133,(R Z6890 u28 28),Z2133,Z2133⟩,Z2783⟩,⟨⟨(R Z747 u16 16),(R (R Z4511 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1486 93),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u12 Z2249 12),(R Z7145 u40 40),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z2978⟩,⟨⟨(R u84 Z1030 84),Z5229,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1723,Z6248,Z1723,Z1723⟩,⟨Z2435,(R Z7544 u40 40),Z2435,Z2435⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),Z5280,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1770,(R Z6408 u28 28),Z1770,Z1770⟩,⟨(R u113 Z2507 113),(R (R Z7635 u28 28) u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3719,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1203,Z5525,Z1203,Z1203⟩,⟨(R Z1950 u40 40),Z6724,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u84 Z2667 84),(R Z7772 u40 40),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z505,(R (R Z4252 u63 63) u127 127),Z505,Z505⟩,⟨(R Z1381 u28 28),Z5700,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2176,(R Z6987 u28 28),Z2176,Z2176⟩,Z2841⟩,⟨⟨Z901,Z4616,Z901,Z901⟩,⟨(R u93 Z1531 93),Z5984,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2298 45),(R Z7241 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3041⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1120,(R (R Z5306 u63 63) u127 127),Z1120,Z1120⟩,⟨Z1826,Z6472,Z1826,Z1826⟩,⟨(R u49 Z2524 49),(R Z7662 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3773,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1238 84),(R Z5559 u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1973,(R Z6818 u28 28),Z1973,Z1973⟩,⟨Z2746,(R Z7810 u40 40),Z2746,Z2746⟩⟩,⟨⟨Z556,(R (R Z4367 u63 63) u127 127),Z556,Z556⟩,⟨Z1403,(R (R Z5749 u63 63) u127 127),Z1403,Z1403⟩,⟨Z2209,Z7056,Z2209,Z2209⟩,(R u128 Z2877 128)⟩,⟨⟨(R Z958 u20 20),(R (R Z4670 u63 63) u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1590 93),Z6076,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7348 u28 28),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨Z88,Z3594,Z88,Z88⟩,⟨Z1147,Z5449,Z1147,Z1147⟩,⟨Z1852,Z6544,Z1852,Z1852⟩,⟨(R u113 Z2557 113),(R Z7699 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3830,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1316,Z5593,Z1316,Z1316⟩,⟨(R (R Z2081 u72 72) u103 103),Z6850,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z2771⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4434,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1469 29),(R (R Z5801 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2235,Z7115,Z2235,Z2235⟩,(R u113 Z2939 113)⟩,⟨⟨(R u84 Z1017 84),Z5208,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u128 Z1650 128),Z6144,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7507,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1183,Z5489,Z1183,Z1183⟩,⟨Z1868,(R Z6616 u40 40),Z1868,Z1868⟩,⟨(R u113 Z2605 113),(R Z7721 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1347,(R (R Z5646 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2150,Z6920,Z2150,Z2150⟩,Z2787⟩,⟨⟨(R u80 Z756 80),(R (R Z4549 u63 63) u127 127),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1492 93),(R (R Z5842 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u12 Z2255 12),Z7154,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z2990⟩,⟨⟨(R u84 Z1034 84),(R (R Z5234 u63 63) u127 127),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1736,Z6260,Z1736,Z1736⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7567 u28 28),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R Z5286 u103 103),Z1095,Z1095⟩,⟨Z1800,Z6424,Z1800,Z1800⟩,⟨(R u113 Z2511 113),(R Z7639 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3737,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1210,(R (R Z5531 u63 63) u127 127),Z1210,Z1210⟩,⟨Z1956,Z6745,Z1956,Z1956⟩,⟨(R u49 Z2682 49),Z7777,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z516 12),Z4326,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1388,Z5712,Z1388,Z1388⟩,⟨Z2180,(R Z7009 u40 40),Z2180,Z2180⟩,(R Z2862 u64 64)⟩,⟨⟨Z908,(R Z4623 u103 103),Z908,Z908⟩,⟨(R u93 Z1535 93),(R Z6000 u40 40),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2303 45),(R Z7265 u40 40),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3545,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,(R Z5423 u103 103),Z1128,Z1128⟩,⟨Z1833,Z6488,Z1833,Z1833⟩,⟨(R u49 Z2529 49),Z7667,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3799,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1251 u72 72),(R Z5564 u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1996,(R Z6830 u28 28),Z1996,Z1996⟩,⟨Z2751,Z7835,Z2751,Z2751⟩⟩,⟨⟨(R Z560 u76 76),Z4386,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1407,Z5769,Z1407,Z1407⟩,⟨Z2219,Z7064,Z2219,Z2219⟩,Z2882⟩,⟨⟨(R u84 Z967 84),(R (R Z4705 u63 63) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1606,Z6092,Z1606,Z1606⟩,⟨(R u45 Z2332 45),(R Z7370 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1154,Z5460,Z1154,Z1154⟩,⟨Z1856,Z6560,Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R (R Z7706 u28 28) u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3860,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1330 u28 28),Z5606,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2089 45),(R Z6859 u40 40),(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z2775⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4462,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1473 29),(R (R Z5810 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2239,(R Z7122 u28 28),Z2239,Z2239⟩,(R u60 Z2949 60)⟩,⟨⟨(R u84 Z1021 84),Z5217,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6160,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2384 45),(R (R Z7514 u28 28) u40 40),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u128 (R Z3314 u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3675,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1190,Z5495,Z1190,Z1190⟩,⟨(R u45 Z1873 45),Z6640,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2615 113),Z7734,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4202,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1351,(R (R Z5662 u63 63) u127 127),Z1351,Z1351⟩,⟨Z2157,(R Z6951 u40 40),Z2157,Z2157⟩,Z2794⟩,⟨⟨(R Z776 u77 77),Z4556,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5852 u63 63) u127 127),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u12 Z2260 12),Z7165,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u84 Z1038 84),Z5245,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1751,Z6284,Z1751,Z1751⟩,⟨(R u80 Z2468 80),(R Z7581 u28 28),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3496,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1108,Z1108⟩,⟨(R Z1813 u103 103),Z6444,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2515 113),Z7645,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3759,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u8 Z1221 8),Z5537,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1962,Z6767,Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R Z7799 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4340 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1392,(R Z5727 u103 103),Z1392,Z1392⟩,⟨Z2185,(R Z7013 u40 40),Z2185,Z2185⟩,Z2867⟩,⟨⟨(R u84 Z923 84),(R Z4644 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1555 29),Z6020,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2315 109),(R Z7312 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3570,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1135,Z5429,Z1135,Z1135⟩,⟨(R Z1844 u40 40),(R Z6508 u28 28),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2549 113),Z7671,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3813,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u93 Z1281 93),(R (R Z5571 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2003,(R Z6834 u28 28),Z2003,Z2003⟩,Z2757⟩,⟨⟨Z564,Z4404,Z564,Z564⟩,⟨Z1411,(R (R Z5782 u63 63) u127 127),Z1411,Z1411⟩,⟨Z2223,Z7095,Z2223,Z2223⟩,Z2889⟩,⟨⟨(R u84 Z971 84),Z4716,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6123,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2356 109),Z7489,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1167,Z5474,Z1167,Z1167⟩,⟨Z1860,Z6580,Z1860,Z1860⟩,⟨(R u49 Z2587 49),(R (R Z7710 u28 28) u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3868,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1336,(R (R Z5624 u63 63) u127 127),Z1336,Z1336⟩,⟨(R u109 Z2116 109),Z6864,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2779⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4476,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1477 29),(R Z5821 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2243,(R Z7129 u40 40),Z2243,Z2243⟩,(R u60 Z2959 60)⟩,⟨⟨(R u84 Z1026 84),Z5222,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6192 u28 28),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2397 45),(R Z7540 u40 40),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3683,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1194,(R (R Z5502 u63 63) u127 127),Z1194,Z1194⟩,⟨(R u109 Z1917 109),Z6680,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2628,(R Z7743 u40 40),Z2628,Z2628⟩⟩,⟨⟨(R u12 Z463 12),(R Z4224 u103 103),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1356,(R (R Z5679 u63 63) u127 127),Z1356,Z1356⟩,⟨Z2162,(R Z6971 u28 28),Z2162,Z2162⟩,Z2820⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4576,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1504 29),Z5864,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2270,(R Z7180 u40 40),Z2270,Z2270⟩,(R Z2998 u124 124)⟩,⟨⟨Z1042,Z5254,Z1042,Z1042⟩,⟨Z1755,Z6364,Z1755,Z1755⟩,⟨(R u80 Z2476 80),(R Z7605 u40 40),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3439,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,Z6392,Z1762,Z1762⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7625,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3710,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1199,Z5516,Z1199,Z1199⟩,⟨(R Z1946 u40 40),Z6696,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2660,(R Z7769 u40 40),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z502 78),Z4248,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1375,Z5694,Z1375,Z1375⟩,⟨Z2172,Z6980,Z2172,Z2172⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4588 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),Z5938,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7230 u40 40),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u60 Z3008 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1117,(R (R Z5302 u63 63) u127 127),Z1117,Z1117⟩,⟨Z1820,Z6460,Z1820,Z1820⟩,⟨(R u113 Z2521 113),Z7656,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3764,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u84 Z1232 84),Z5554,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1969,(R Z6798 u40 40),Z1969,Z1969⟩,⟨Z2742,(R Z7805 u40 40),Z2742,Z2742⟩⟩,⟨⟨Z551,Z4364,Z551,Z551⟩,⟨Z1400,(R (R Z5737 u63 63) u127 127),Z1400,Z1400⟩,⟨Z2197,(R Z7045 u40 40),Z2197,Z2197⟩,(R u128 Z2874 128)⟩,⟨⟨Z934,Z4656,Z934,Z934⟩,⟨(R u93 Z1580 93),(R Z6060 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2322 109),(R Z7344 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1144,Z5438,Z1144,Z1144⟩,⟨Z1849,(R Z6528 u28 28),Z1849,Z1849⟩,⟨(R u113 Z2554 113),(R Z7692 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z340,Z3824,Z340,Z340⟩,⟨(R u93 Z1299 93),Z5582,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6842,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2768⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4419 u63 63) u127 127),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u84 Z1450 84),Z5797,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2231,Z7111,Z2231,Z2231⟩,(R u113 Z2928 113)⟩,⟨⟨Z982,(R (R Z4730 u63 63) u127 127),Z982,Z982⟩,⟨(R u80 Z1644 80),Z6132,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2361 109),(R Z7504 u40 40),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1177,(R Z5484 u103 103),Z1177,Z1177⟩,⟨Z1865,(R Z6604 u40 40),Z1865,Z1865⟩,⟨(R u113 Z2602 113),(R Z7716 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z406,Z3877,Z406,Z406⟩,⟨Z1344,(R (R Z5637 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2136,(R Z6893 u40 40),Z2136,Z2136⟩,Z2784⟩,⟨⟨(R Z748 u16 16),(R (R Z4512 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1488 93),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2250 60),(R Z7147 u40 40),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z2979⟩,⟨⟨(R u84 Z1031 84),Z5230,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1733,(R Z6249 u28 28),Z1733,Z1733⟩,⟨(R (R Z2456 u40 40) u64 64),Z7547,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),Z5283,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1788,Z6412,Z1788,Z1788⟩,⟨(R u113 Z2508 113),(R Z7636 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3724,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u8 Z1204 8),Z5526,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1951,(R Z6737 u28 28),Z1951,Z1951⟩,⟨(R u84 Z2670 84),(R Z7773 u40 40),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z509 u76 76),Z4314,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1383 u28 28),(R (R Z5701 u63 63) u127 127),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2177,(R Z6990 u28 28),Z2177,Z2177⟩,Z2844⟩,⟨⟨(R Z905 u20 20),(R (R Z4618 u63 63) u127 127),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5988 u28 28),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2299 45),(R Z7246 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3045⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3540,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1121,(R (R Z5309 u63 63) u127 127),Z1121,Z1121⟩,⟨Z1827,Z6476,Z1827,Z1827⟩,⟨(R u49 Z2525 49),(R Z7663 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3774,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u84 Z1240 84),(R Z5560 u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1974,(R Z6821 u40 40),Z1974,Z1974⟩,⟨Z2748,(R Z7815 u40 40),Z2748,Z2748⟩⟩,⟨⟨Z557,(R (R Z4368 u63 63) u127 127),Z557,Z557⟩,⟨Z1404,(R (R Z5752 u63 63) u127 127),Z1404,Z1404⟩,⟨Z2211,(R Z7057 u28 28),Z2211,Z2211⟩,Z2878⟩,⟨⟨(R Z959 u20 20),(R (R Z4671 u63 63) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1591 93),Z6080,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2329,(R Z7351 u28 28),Z2329,Z2329⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R (R Z5453 u63 63) u127 127),Z1148,Z1148⟩,⟨Z1853,Z6548,Z1853,Z1853⟩,⟨(R u113 Z2558 113),(R Z7700 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3854,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1327,(R (R Z5597 u63 63) u127 127),Z1327,Z1327⟩,⟨(R Z2082 u72 72),(R Z6856 u40 40),(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z2772⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4438 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1470 29),(R (R Z5806 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2236,Z7116,Z2236,Z2236⟩,Z2942⟩,⟨⟨(R u84 Z1018 84),Z5210,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6148,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7508,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1184,Z5490,Z1184,Z1184⟩,⟨Z1869,(R Z6620 u40 40),Z1869,Z1869⟩,⟨(R u113 Z2612 113),(R Z7725 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4194,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1348,(R (R Z5649 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2151,(R Z6921 u28 28),Z2151,Z2151⟩,Z2790⟩,⟨⟨(R u80 Z757 80),(R (R Z4550 u63 63) u127 127),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1493 93),Z5845,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u12 Z2257 12),Z7155,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z2991⟩,⟨⟨(R u84 Z1035 84),Z5240,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1737,Z6268,Z1737,Z1737⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7570 u40 40),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1096,(R Z5287 u103 103),Z1096,Z1096⟩,⟨Z1801,Z6432,Z1801,Z1801⟩,⟨(R u113 Z2512 113),(R Z7640 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3741,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u8 Z1211 8),Z5533,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1957,Z6752,Z1957,Z1957⟩,⟨(R u113 Z2708 113),Z7789,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z517 12),Z4332,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1389,(R (R Z5716 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2182,(R Z7010 u40 40),Z2182,Z2182⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨(R u84 Z920 84),(R Z4627 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6004,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2312 45),(R Z7266 u40 40),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3546,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1131,Z5425,Z1131,Z1131⟩,⟨Z1834,(R Z6496 u28 28),Z1834,Z1834⟩,⟨(R u49 Z2530 49),Z7668,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3800,Z300,Z300⟩,⟨Z1254,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1254,Z1254⟩,⟨(R Z1999 u40 40),(R (R Z6831 u28 28) u40 40),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2753,Z7844,Z2753,Z2753⟩⟩,⟨⟨(R Z561 u76 76),(R Z4390 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1408,Z5772,Z1408,Z1408⟩,⟨Z2220,Z7083,Z2220,Z2220⟩,(R u128 Z2883 128)⟩,⟨⟨(R u84 Z968 84),(R (R Z4706 u63 63) u127 127),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1627 u16 16) u28 28),Z6096,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u45 Z2334 45),(R Z7375 u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3617,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1155,(R (R Z5463 u63 63) u127 127),Z1155,Z1155⟩,⟨Z1857,Z6564,Z1857,Z1857⟩,⟨(R u49 Z2577 49),(R (R Z7707 u28 28) u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3861,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1331 u28 28),(R (R Z5607 u63 63) u127 127),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨Z2107,(R Z6860 u40 40),Z2107,Z2107⟩,Z2776⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4466 u63 63) u127 127),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1474 29),(R (R Z5813 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2240,(R Z7124 u28 28),Z2240,Z2240⟩,(R u60 Z2950 60)⟩,⟨⟨(R u84 Z1023 84),Z5218,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6164,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2386 45),(R Z7523 u40 40),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨Z139,Z3677,Z139,Z139⟩,⟨Z1191,(R (R Z5498 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u45 Z1885 45),Z6648,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2616 113),Z7735,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z455 u77 77),Z4206,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1353,Z5667,Z1353,Z1353⟩,⟨Z2158,Z6952,Z2158,Z2158⟩,Z2797⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4560 u103 103),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1500,(R (R Z5856 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u60 (R u12 Z2261 12) 60),Z7168,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u84 Z1039 84),(R (R Z5246 u63 63) u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1752,Z6288,Z1752,Z1752⟩,⟨(R u80 Z2470 80),(R Z7583 u28 28),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1111,Z5296,Z1111,Z1111⟩,⟨(R Z1814 u103 103),(R Z6449 u28 28),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2516 113),Z7646,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3760,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R Z1223 u20 20),Z5540,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1963,(R Z6768 u28 28),Z1963,Z1963⟩,⟨(R u113 Z2720 113),(R Z7800 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z528,Z4346,Z528,Z528⟩,⟨Z1393,(R Z5728 u103 103),Z1393,Z1393⟩,⟨Z2186,Z7017,Z2186,Z2186⟩,(R u128 Z2868 128)⟩,⟨⟨(R u84 Z924 84),(R (R (R Z4645 u63 63) u103 103) u127 127),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1556 29),Z6024,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2316 109),(R Z7332 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u60 Z3055 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,(R (R Z5430 u63 63) u127 127),Z1139,Z1139⟩,⟨Z1845,(R Z6512 u28 28),Z1845,Z1845⟩,⟨(R u113 Z2550 113),Z7680,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3816,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1286 93),Z5573,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2067,(R Z6837 u28 28),Z2067,Z2067⟩,Z2759⟩,⟨⟨(R u12 Z567 12),Z4406,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1412,(R (R Z5785 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2224,(R Z7099 u40 40),Z2224,Z2224⟩,(R u49 Z2895 49)⟩,⟨⟨(R u84 Z972 84),(R (R Z4717 u63 63) u127 127),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6124,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2357 109),(R Z7493 u40 40),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1169,Z5476,Z1169,Z1169⟩,⟨Z1861,Z6584,Z1861,Z1861⟩,⟨(R u49 Z2588 49),(R Z7712 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3873,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1337,(R Z5625 u103 103),Z1337,Z1337⟩,⟨(R u109 Z2121 109),Z6865,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2780⟩,⟨⟨Z724,(R Z4482 u103 103),Z724,Z724⟩,⟨(R u29 Z1483 29),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2245 60),Z7134,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u60 Z2961 60)⟩,⟨⟨(R u84 Z1027 84),Z5224,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6200,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2409 109),(R Z7541 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3684,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1195,(R (R Z5505 u63 63) u127 127),Z1195,Z1195⟩,⟨(R Z1920 u103 103),Z6681,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u60 Z2633 60),(R Z7744 u40 40),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u12 Z475 12),Z4228,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1357,(R Z5682 u103 103),Z1357,Z1357⟩,⟨Z2164,Z6973,Z2164,Z2164⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4584,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),(R (R Z5865 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2273,Z7203,Z2273,Z2273⟩,Z2999⟩,⟨⟨(R u29 Z1044 29),(R (R Z5257 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1756,Z6368,Z1756,Z1756⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z7606 u40 40),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3399⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35051 ok35051)
