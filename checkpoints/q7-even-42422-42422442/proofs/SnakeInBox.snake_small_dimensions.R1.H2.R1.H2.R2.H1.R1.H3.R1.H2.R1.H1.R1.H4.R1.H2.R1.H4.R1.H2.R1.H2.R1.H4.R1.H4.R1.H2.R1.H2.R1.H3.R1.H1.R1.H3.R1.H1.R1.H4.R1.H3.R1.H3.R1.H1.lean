import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s33780 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 5534689832924518449166) (lf 57349)) (node (lf 11611234443) (lf 136347495456822) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 9150548926545760272430) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642313) (lf 10403020812) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13490004103) (lf 3211601) (lf 107762072190996) (lf 13490004103)) (node (lf 62126769446957) (lf 1144026463994478659) (lf 62126769446957) (lf 62126769446957)) (node (lf 131956429430984) (lf 963875879145439286) (lf 131956429430984) (lf 131956429430984)) (node (lf 69826572574827) (lf 1107970730551590934) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1220629) (lf 3473789) (lf 107763280150566) (lf 1220629)) (node (lf 66524279136309) (lf 1144046259834699888) (lf 66524279136309) (lf 66524279136309)) (node (lf 1007711) (lf 9371864833728054919240) (lf 1007711) (lf 1007711)) (node (lf 139104933028083) (lf 1107993270875504708) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1335331) (lf 1144021519279570988) (lf 135253218738246) (lf 1335331)) (node (lf 1441187619047669808) (lf 109962706092076) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843843) (lf 138555109113976) (lf 843843) (lf 843843)) (node (lf 1040507) (lf 7305658325498614562824) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597587) (lf 3408175) (lf 8781388847497343172622) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 963875879145463872) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1053954476615417994) (lf 963869282075590708) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175145161) (lf 1130512367651176462) (lf 16175145161) (lf 16175145161))) (node (node (lf 5167751181) (lf 3490139) (lf 7305703369191469744150) (lf 5167751181)) (node (lf 3691421747) (lf 16912769148) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262509879316) (lf 14227767350) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1144046262788341934) (lf 1130512369261789222) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7822230220957683957892) (lf 89620667088924) (lf 8707800048277673082928) (lf 7822230220957683957892)) (node (lf 1007677) (lf 98966515908636) (lf 1007677) (lf 1007677)) (node (lf 1810525) (lf 9372026963314640552008) (lf 1810525) (lf 1810525)) (node (lf 9298276040563618382004) (lf 16845946950) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12148121765) (lf 1080959575597277230) (lf 12148121765) (lf 12148121765)) (node (lf 46734412161093) (lf 9150548925446248644652) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 9150666047623862812768) (lf 1990819) (lf 1990819)) (node (lf 1139548161054703836) (lf 8560172030501967134728) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 7674674275065304383502) (lf 13221568645)) (node (lf 61026184060971) (lf 954873085252239432) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886871749) (lf 112162266251316) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 1130494775867523092) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 122891) (lf 3211625) (lf 108861718052886) (lf 122891)) (node (lf 93091568025198314593337364) (lf 1135023662652096579) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672278) (lf 1117015860944044086) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132507192074449) (lf 1130512369932877872) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117657878806662) (lf 1116978477548462108) (lf 8560226100085774745656) (lf 117657878806662)) (node (lf 1126004372394033306) (lf 123155772080156) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 16980353237) (lf 8855401037858544992332) (lf 16980353237) (lf 16980353237)) (node (lf 140204444672231) (lf 15838961772) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 15503581351) (lf 963869287243235380) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821732469624815622) (lf 900815587817996334) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 1130504670667014152) (lf 15638241445) (lf 15638241445)) (node (lf 3326211) (lf 135249057988616) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 8559964871516177481748) (lf 4764917767)) (node (lf 131403384971407) (lf 13691805772) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395977) (lf 8265105214304626065460) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823949) (lf 747682760361295894) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5435924489) (lf 3342709) (lf 96768029491236) (lf 5435924489)) (node (lf 1098977826827436180) (lf 1080987066810892384) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711950551) (lf 131954281152576) (lf 16711950551) (lf 16711950551)) (node (lf 16577880275) (lf 1130533261190987832) (lf 16577880275) (lf 16577880275))) (node (node (lf 1279072875734867988) (lf 11544059948) (lf 114362363281476) (lf 1279072875734867988)) (node (lf 8523358271) (lf 7379508371979579588652) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 131955623329876) (lf 1843297) (lf 1843297)) (node (lf 1693419988264583272) (lf 7674485120582419595272) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 15637880997) (lf 112161125400630) (lf 15637880997) (lf 15637880997)) (node (lf 57729796874309) (lf 9371846805035894243374) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 1130481581190922252) (lf 7986798663) (lf 7986798663)) (node (lf 3375385) (lf 7674593209172499939340) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 6051207674188580175886) (lf 1138821)) (node (lf 8633859947400709554314) (lf 138551552344118) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638012101) (lf 9150593962542034059310) (lf 15638012101) (lf 15638012101)) (node (lf 13282196226605860044872) (lf 698140415144149006) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 9597722763) (lf 3424597) (lf 8560226080294565445652) (lf 9597722763)) (node (lf 11879702701) (lf 14362001443) (lf 11879702701) (lf 11879702701)) (node (lf 102158438002440724053245970) (lf 1008916274136809526) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13503521126143666995246) (lf 747687708499165220) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5704687637) (lf 3383707) (lf 8707800042780114944038) (lf 5704687637)) (node (lf 4362543157) (lf 1144050655733727352) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 131954818023496) (lf 1810643) (lf 1810643)) (node (lf 139104664576181) (lf 16845930564) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 417827) (lf 864786796906020910) (lf 127557308317776) (lf 417827)) (node (lf 12953526449) (lf 9371846803936382615596) (lf 12953526449) (lf 12953526449)) (node (lf 1925349) (lf 9298167936022699835476) (lf 1925349) (lf 1925349)) (node (lf 2089211) (lf 6789194527430081380360) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1409359877) (lf 3277107) (lf 6494001589552452780046) (lf 1409359877)) (node (lf 97318390243469) (lf 1116998271643877440) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 1144013269854765108) (lf 59928820162629) (lf 59928820162629)) (node (lf 109412288176133265261412394) (lf 1130531059349127182) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112711552835723) (lf 3408225) (lf 96767089967126) (lf 112711552835723)) (node (lf 16308936883) (lf 17046683715) (lf 16308936883) (lf 16308936883)) (node (lf 14295916693) (lf 16643981366) (lf 14295916693) (lf 14295916693)) (node (lf 62129856946225) (lf 1130531060959739942) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3691175955) (lf 900827138327379996) (lf 127555160834096) (lf 3691175955)) (node (lf 417835) (lf 963856087936057372) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 117661435084876) (lf 6510321693) (lf 6510321693)) (node (lf 2023543) (lf 1130534362313244752) (lf 2023543) (lf 2023543))) (node (node (lf 15369412773) (lf 1135002774548742190) (lf 15369412773) (lf 15369412773)) (node (lf 97926681079912863791333380) (lf 9150593961442522431532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 9372063005305799114848) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544365527102) (lf 8560181037701221892104) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11074183301) (lf 3473729) (lf 101164599672846) (lf 11074183301)) (node (lf 61026184060943) (lf 1080973869248479299) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724033677) (lf 9150503893848021368884) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792429613) (lf 882790749048438804) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9597698182) (lf 3506539) (lf 114359276273686) (lf 9597698182)) (node (lf 101716973740197) (lf 1008923970718318659) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134423) (lf 1144046255204073526) (lf 14430134423) (lf 14430134423)) (node (lf 132507057856689) (lf 1130531061630828592) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3825377289) (lf 1144003926019784732) (lf 130854232637496) (lf 3825377289)) (node (lf 8389140541) (lf 139648446742556) (lf 8389140541) (lf 8389140541)) (node (lf 16980353181) (lf 8855446073854818779212) (lf 16980353181) (lf 16980353181)) (node (lf 140204310323415) (lf 16846274670) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12416508069) (lf 1008913530995081268) (lf 12416508069) (lf 12416508069)) (node (lf 1035945575462789314) (lf 1008901980485500974) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 1130512367248523272) (lf 16443547845) (lf 16443547845)) (node (lf 3482023) (lf 78074720927756) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 3424585) (lf 8560027921910960783380) (lf 11208302727)) (node (lf 7010555477762724118670) (lf 963882476215304259) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7583965261) (lf 9371909858729212428340) (lf 7583965261) (lf 7583965261)) (node (lf 132507057627309) (lf 1130504671606538262) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1225023080049508360) (lf 3408249) (lf 7305793448880598712356) (lf 1225023080049508360)) (node (lf 65424767508519) (lf 1135030262339436640) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711852233) (lf 9150539929242110165056) (lf 16711852233) (lf 16711852233)) (node (lf 2007157) (lf 12349300792) (lf 2007157) (lf 2007157))) (node (node (lf 14832345229) (lf 954870334929666092) (lf 129755526299716) (lf 14832345229)) (node (lf 516143) (lf 9371756731943835041836) (lf 516143) (lf 516143)) (node (lf 1585320401457348688) (lf 123159664394326) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988130267192) (lf 7674512142180183867400) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 15637815433) (lf 1597494) (lf 15637815433) (lf 15637815433)) (node (lf 12101532530700077023300) (lf 116559910174766) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16577798375) (lf 1130494775330652172) (lf 16577798375) (lf 16577798375)) (node (lf 3522841) (lf 7674674273965792755724) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 8559964868217642598414) (lf 1138823)) (node (lf 26941055082509) (lf 900827140743299136) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399305) (lf 9298239972726016966702) (lf 14027399305) (lf 14027399305)) (node (lf 136904835915977) (lf 1130494775464869902) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624500363) (lf 3408215) (lf 134150351650836) (lf 13624500363)) (node (lf 16174686383) (lf 15033172035) (lf 16174686383) (lf 16174686383)) (node (lf 16309182611) (lf 13690830902) (lf 16309182611) (lf 16309182611)) (node (lf 132507192058031) (lf 891802896575283236) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670547) (lf 3539327) (lf 7674674293757002055728) (lf 117108525670547)) (node (lf 12953526453) (lf 1144052856904466556) (lf 12953526453) (lf 12953526453)) (node (lf 2056415) (lf 8265096218100487585864) (lf 2056415) (lf 2056415)) (node (lf 139104933028021) (lf 1130531063107223622) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1466531) (lf 11678277678) (lf 134154378182736) (lf 1466531)) (node (lf 581699) (lf 123156845821996) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 8855446079352376918102) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675347548) (lf 7231952413996934955016) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 7231916388498450808846) (lf 2483134469)) (node (lf 792728653582860428) (lf 1144019869408149568) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827939109294114947140) (lf 9298023803242437673012) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 1130538755930636302) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552966797) (lf 3514795) (lf 9076626829067826954262) (lf 112711552966797)) (node (lf 64324987412517) (lf 1008922871206674499) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295802005) (lf 1080980466318344246) (lf 14295802005) (lf 14295802005)) (node (lf 62129722695729) (lf 1130537658029604902) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5838921751) (lf 13087506460) (lf 135251742343216) (lf 5838921751)) (node (lf 1564827) (lf 7822320292945868685340) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 138552156323916) (lf 8389369933) (lf 8389369933)) (node (lf 69827109511255) (lf 16846028880) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1368103) (lf 864790095440904244) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 9372026947921477763116) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 9372081032898448162936) (lf 7315693637) (lf 7315693637)) (node (lf 1148555360443678910) (lf 8707800026287440527368) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 114358739402766) (lf 1006706695)) (node (lf 91277957943850287122169894) (lf 1117002671837872200) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 117659824472116) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016382146554406048989228) (lf 1130531059751780372) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 95667109314694) (lf 3211631) (lf 134150485868566) (lf 95667109314694)) (node (lf 134702322573461) (lf 1117010366271782998) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430036119) (lf 109964048269376) (lf 14430036119) (lf 14430036119)) (node (lf 8892402629997261095088) (lf 1130537658700693552) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 153935386165256) (lf 810742501865848876) (lf 8560181070686570725444) (lf 153935386165256)) (node (lf 4094009373) (lf 9298239962830412316700) (lf 4094009373) (lf 4094009373)) (node (lf 794719) (lf 9150666036628746534988) (lf 794719) (lf 794719)) (node (lf 1117028513516142806) (lf 16846340214) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 11879637129) (lf 1116999922052169780) (lf 11879637129) (lf 11879637129)) (node (lf 1035945575395639430) (lf 1144009971319881774) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 1130531058946473992) (lf 1892455) (lf 1892455)) (node (lf 3490059) (lf 6493929530858903093260) (lf 3490059) (lf 3490059)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 96766955749396) (lf 13355835527)) (node (lf 8781505959783715618958) (lf 1080976068271767619) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716473473078755400) (lf 9371954894725486215220) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104127393965) (lf 1130512368188047382) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1543675923) (lf 3506553) (lf 108862657576996) (lf 1543675923)) (node (lf 65424633159703) (lf 1117024659922944112) (lf 65424633159703) (lf 65424633159703)) (node (lf 136353804878024) (lf 9150666030031676768320) (lf 136353804878024) (lf 136353804878024)) (node (lf 68727329415221) (lf 936856485035114564) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 157236471513110) (lf 1080958476085649452) (lf 8781587036667273412678) (lf 157236471513110)) (node (lf 17114341567) (lf 963864884029079596) (lf 17114341567) (lf 17114341567)) (node (lf 15101321425) (lf 139652339056726) (lf 15101321425) (lf 15101321425)) (node (lf 16712130745) (lf 7231799291609604079624) (lf 16712130745) (lf 16712130745))) (node (node (lf 1044931881714614408) (lf 117658683621430) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13490512069) (lf 136351119769646) (lf 13490512069) (lf 13490512069)) (node (lf 16040911047) (lf 1130511268005314572) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 108861046964236) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204363) (lf 3375405) (lf 6789140487533087719438) (lf 1204363)) (node (lf 90671650296583557193433100) (lf 12885450816) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5167996939) (lf 864790088797044788) (lf 5167996939) (lf 5167996939)) (node (lf 16712016101) (lf 1130504671069667342) (lf 16712016101) (lf 16712016101))) (node (node (lf 3020005381) (lf 3359067) (lf 90170020102166) (lf 3020005381)) (node (lf 132504104607917) (lf 16643981347) (lf 132504104607917) (lf 132504104607917)) (node (lf 64327672045637) (lf 1080976068271767606) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144046262788374758) (lf 1130504672680280102) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 810733704834072708) (lf 878296495806578716) (lf 107763951239216) (lf 810733704834072708)) (node (lf 136352328261812) (lf 8855220867485170778140) (lf 136352328261812) (lf 136352328261812)) (node (lf 1728667) (lf 9298167929425630068808) (lf 1728667) (lf 1728667)) (node (lf 139104664461493) (lf 1130537660177088582) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10773132750418740527108) (lf 963865983540813870) (lf 135255768875116) (lf 10773132750418740527108)) (node (lf 1630403) (lf 139649520484396) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 9298239994716249522262) (lf 1990891) (lf 1990891)) (node (lf 114852565098911132447113276) (lf 9002839845076273135624) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 9076590795872761413646) (lf 4630814725)) (node (lf 1062946280693858444) (lf 13422362691) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827939107644646129676) (lf 8265042163909842763828) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 698140415546802196) (lf 1941613) (lf 1941613))) (node (node (lf 918828892453707914) (lf 3228003) (lf 8560172038198548529174) (lf 918828892453707914)) (node (lf 64325255864341) (lf 1117009266760155220) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 1117010363385823286) (lf 1761367) (lf 1761367)) (node (lf 13577312604388730732592) (lf 1130504673351368752) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117657878806662) (lf 963856087936163868) (lf 107764488110136) (lf 117657878806662)) (node (lf 2056371) (lf 9150503880653881835548) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 9150539935839179931724) (lf 15101305037) (lf 15101305037)) (node (lf 113039213253971786519593046) (lf 15570526312) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 10847144912193109418018) (lf 12080021539) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412670170696942895236) (lf 810743594062610478) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 698140414741495816) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 127552476479496) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543626759) (lf 3293509) (lf 6493929535256949604372) (lf 1543626759)) (node (lf 97318524477583) (lf 1144024267454660680) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 138550545711156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639757) (lf 1130538756333289492) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3288457225) (lf 3457393) (lf 91270471270436) (lf 3288457225)) (node (lf 134702322458773) (lf 1135024762163740739) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101255893) (lf 9150503900445091135552) (lf 15101255893) (lf 15101255893)) (node (lf 7986913395) (lf 1130511270958104632) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269899) (lf 900814488306475052) (lf 8560226106682844512324) (lf 1269899)) (node (lf 1564735) (lf 7895990184446622285868) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 9372062994310682837068) (lf 15101321431) (lf 15101321431)) (node (lf 66528440393833) (lf 7674476113383164837896) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416589989) (lf 1144013269854871604) (lf 12416589989) (lf 12416589989)) (node (lf 40136939708425) (lf 109962840309806) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 1130538755527983112) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 7674521151578461880332) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3457357) (lf 7305793440084505690132) (lf 7305658333200028598407)) (node (lf 62125695688749) (lf 1135019267223158860) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353737) (lf 9372080995515052818484) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007368015970476) (lf 1130531059885998102) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14161191059) (lf 3375485) (lf 96768163708966) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 1135039055815114819) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761939) (lf 112163608428616) (lf 761939) (lf 761939)) (node (lf 66528305913909) (lf 1130533261996294212) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1835164) (lf 1135001675037114412) (lf 9076843028238220197958) (lf 1835164)) (node (lf 11806208975238779568176) (lf 105564659515436) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843877) (lf 139653010145376) (lf 843877) (lf 843877)) (node (lf 16712016057) (lf 9002686722688942260232) (lf 16712016057) (lf 16712016057))) (node (node (lf 1400875) (lf 123158389325878) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 8855392014166615818286) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 1130533258238197772) (lf 15503777959) (lf 15503777959)) (node (lf 3408159) (lf 9076734909961325903884) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 548871) (lf 3178789) (lf 6051198666989325418510) (lf 548871)) (node (lf 15772000427) (lf 136352529055798) (lf 15772000427) (lf 15772000427)) (node (lf 14027399365) (lf 9298122879135705120814) (lf 14027399365) (lf 14027399365)) (node (lf 13282196226605860044900) (lf 16845471756) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 109960357789828) (lf 3277139) (lf 7674737328758622568468) (lf 109960357789828)) (node (lf 7583703085) (lf 1144026468625399884) (lf 7583703085) (lf 7583703085)) (node (lf 1080987069898653896) (lf 1116998268757737526) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 69826572574823) (lf 1130538756467507222) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3556941843) (lf 3506557) (lf 7674737338654227218470) (lf 3556941843)) (node (lf 4362543159) (lf 1135043456478969976) (lf 4362543159) (lf 4362543159)) (node (lf 680011) (lf 116561655005256) (lf 680011) (lf 680011)) (node (lf 136905641320661) (lf 1130538759554515012) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 303139) (lf 810743601377476654) (lf 8707908152260916215888) (lf 303139)) (node (lf 1441187618913452080) (lf 7822320301741961707564) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 942147) (lf 139654620758136) (lf 942147) (lf 942147)) (node (lf 1007731) (lf 7674593206973476683784) (lf 1007731) (lf 1007731)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 9002749776382260445198) (lf 7158066364012550996100)) (node (lf 90673421238059478307602444) (lf 1008911876090257472) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 1008905279020384308) (lf 1679437) (lf 1679437)) (node (lf 16712016073) (lf 936833944174329870) (lf 16712016073) (lf 16712016073))) (node (node (lf 42334217805837) (lf 3539291) (lf 7674638250666331865110) (lf 42334217805837)) (node (lf 7717969971) (lf 16912449603) (lf 7717969971) (lf 7717969971)) (node (lf 12544308438262509764628) (lf 14362001462) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1144045712696983726) (lf 936839992360697894) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 954862087519248516) (lf 864780749122306076) (lf 8781587024572645507120) (lf 954862087519248516)) (node (lf 516147) (lf 7896017197248293535772) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 9372062992111659581512) (lf 6510321749) (lf 6510321749)) (node (lf 9150688575524852891828) (lf 1044949473161969744) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 11611185285) (lf 1080971124630487086) (lf 11611185285) (lf 11611185285)) (node (lf 55531042086981) (lf 9298122878036193493036) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 9298240000213807661152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2089087) (lf 9002893888271801679880) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 8560117990604973473806) (lf 10000375941)) (node (lf 26941189316623) (lf 963880282359513160) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 7822338320538517733428) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930605) (lf 792718756500865044) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 122887) (lf 3260777) (lf 8560226081394077073430) (lf 122887)) (node (lf 93091568007182266614972436) (lf 1135023667417153620) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511432038389123694614) (lf 1135030259721961526) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507192074417) (lf 936845489918836784) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1543675913) (lf 1116999920441557020) (lf 114361557975096) (lf 1543675913)) (node (lf 4362575925) (lf 131951865233436) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 9150548943038434689100) (lf 14832803997) (lf 14832803997)) (node (lf 140204444672215) (lf 16846258284) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15503515783) (lf 963869282075697204) (lf 15503515783) (lf 15503515783)) (node (lf 12027736550504384708614) (lf 11677384750) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443613413) (lf 882790748243132424) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 6493893502061884063756) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 9002686729286012026900) (lf 4765048839)) (node (lf 105015105872015) (lf 954875282128011340) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448841) (lf 8855401024664405458996) (lf 5436448841) (lf 5436448841)) (node (lf 132507057823917) (lf 1130494776001740822) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5436219405) (lf 3252619) (lf 7305739405685070168100) (lf 5436219405)) (node (lf 1098979476296204436) (lf 1080987068958376032) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16711868617) (lf 136352327729216) (lf 16711868617) (lf 16711868617)) (node (lf 16577880243) (lf 1130534360702631992) (lf 16577880243) (lf 16577880243))) (node (node (lf 1279072875734867980) (lf 13087637548) (lf 9003056050843736145988) (lf 1279072875734867980)) (node (lf 4228309039) (lf 98967589650476) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 136353669906516) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988264583224) (lf 78074452492296) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 15637717129) (lf 442403) (lf 15637717129) (lf 15637717129)) (node (lf 44535120437257) (lf 112161863598126) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 698139315498287116) (lf 7986798631) (lf 7986798631)) (node (lf 3408153) (lf 6789194529629104635916) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 6124994650483552600078) (lf 1204357)) (node (lf 1417261) (lf 139648916504630) (lf 1417261) (lf 1417261)) (node (lf 13490495625) (lf 9298167915131978907694) (lf 13490495625) (lf 13490495625)) (node (lf 13282196226605860028488) (lf 1130485979371716622) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 11476770955) (lf 3473749) (lf 114359142055956) (lf 11476770955)) (node (lf 106114751783085) (lf 14362632278) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150867) (lf 1117002666804314166) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735787) (lf 792723704772952100) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801187861) (lf 3408255) (lf 114360350015526) (lf 46732801187861)) (node (lf 66524816023605) (lf 1144050653250650179) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810635) (lf 136352864600136) (lf 1810635) (lf 1810635)) (node (lf 134706483601589) (lf 936857584546742342) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1351843) (lf 900827139535339566) (lf 8781713142954398154832) (lf 1351843)) (node (lf 106115624272048) (lf 112161729380396) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990885) (lf 9371954912317672259668) (lf 1990885) (lf 1990885)) (node (lf 2056435) (lf 7305703361494888349704) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483101701) (lf 3375413) (lf 6789149494732342476814) (lf 2483101701)) (node (lf 130304007577765) (lf 1135012670153392192) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 105565196386356) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1071941932995690510) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049477) (lf 3440993) (lf 7305739397988488773654) (lf 95118293049477)) (node (lf 16308920467) (lf 17047249022) (lf 16308920467) (lf 16308920467)) (node (lf 16443482325) (lf 16912449590) (lf 16443482325) (lf 16443482325)) (node (lf 62129856913489) (lf 1130533259983028262) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 188423) (lf 918820090991370268) (lf 129754184122416) (lf 188423)) (node (lf 11585104751533025017898) (lf 1008892084880850972) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6241820749) (lf 123158993305676) (lf 6241820749) (lf 6241820749)) (node (lf 69827109511283) (lf 1130537660848177232) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 15369281669) (lf 1135014320159031342) (lf 15369281669) (lf 15369281669)) (node (lf 97926681115941660810297348) (lf 9298167914032467279916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 9372081019704308629600) (lf 7047258181) (lf 7047258181)) (node (lf 115457101795695841518534718) (lf 9002902895471056437256) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 107761669537806) (lf 13221666949)) (node (lf 25841409253391) (lf 1080973874818842696) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 9298077846437966217268) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 1130511268542185492) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95667109314694) (lf 3195245) (lf 127553416003606) (lf 95667109314694)) (node (lf 101716973740181) (lf 1008923977362178134) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967038151) (lf 1135043453861691446) (lf 14967038151) (lf 14967038151)) (node (lf 132507057660081) (lf 1130533260654116912) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1261038683465875464) (lf 1144000075715338268) (lf 134152767569976) (lf 1261038683465875464)) (node (lf 4094074925) (lf 8855392004271011168284) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 9150593979034708475980) (lf 1826911) (lf 1826911)) (node (lf 9372063017957968363734) (lf 1130538762775740532) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 11208532105) (lf 1080962877555081268) (lf 11208532105) (lf 11208532105)) (node (lf 963880284776317062) (lf 1080959575597170734) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 936833943771676680) (lf 16443547813) (lf 16443547813)) (node (lf 3514795) (lf 6051198665889813790732) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 3457353) (lf 9002749779680795328532) (lf 13355786375)) (node (lf 8781505959783715651750) (lf 1008918473160097859) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223433) (lf 8855446060660679245876) (lf 6510223433) (lf 6510223433)) (node (lf 139104127590605) (lf 882790749182656534) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1225023082331226124) (lf 3424633) (lf 8560172045895129923620) (lf 1225023082331226124)) (node (lf 65424767508503) (lf 1144037459110920227) (lf 65424767508503) (lf 65424767508503)) (node (lf 16711950537) (lf 9298113881832055013440) (lf 16711950537) (lf 16711950537)) (node (lf 68727597867123) (lf 16845832248) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 990878240020267148) (lf 963864884029186092) (lf 130855037943876) (lf 990878240020267148)) (node (lf 8523341871) (lf 864785690750533676) (lf 8523341871) (lf 8523341871)) (node (lf 193520556818512) (lf 131955757547606) (lf 193520556818512) (lf 193520556818512)) (node (lf 16712130805) (lf 8559955857719852957704) (lf 16712130805) (lf 16712130805))) (node (node (lf 15637880969) (lf 116559171977270) (lf 15637880969) (lf 15637880969)) (node (lf 12101424440460528091144) (lf 117659421818926) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15638257863) (lf 792718755963994124) (lf 15638257863) (lf 15638257863)) (node (lf 3375389) (lf 7674728317161321299980) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 9076473702282449567758) (lf 1204359)) (node (lf 59926672416805) (lf 918839888039215168) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638012041) (lf 9372026949020989390894) (lf 15638012041) (lf 15638012041)) (node (lf 16712016103) (lf 792718756098211854) (lf 16712016103) (lf 16712016103))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 135249863294996) (lf 7453250302387237781643)) (node (lf 132504104607919) (lf 15033983072) (lf 132504104607919) (lf 132504104607919)) (node (lf 8929188018558074372242) (lf 954875276826345526) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140203907735727) (lf 1130537657895387172) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516339626117) (lf 10939293750) (lf 9002839867066505691184) (lf 99516339626117)) (node (lf 136902151184565) (lf 94568469331996) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826971) (lf 9371900862525073948744) (lf 1826971) (lf 1826971)) (node (lf 136905641205941) (lf 1130533262130511942) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1351717) (lf 13087653934) (lf 135253889826896) (lf 1351717)) (node (lf 614467) (lf 131952938975276) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 9150593984532266614870) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675347516) (lf 7305739390291907379208) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630618117) (lf 3408183) (lf 7305703364793423233038) (lf 4630618117)) (node (lf 1062946280693907620) (lf 1144019866924638272) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344237589254090412032012) (lf 7527172400960118521908) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 10403037198) (lf 16040943787) (lf 16040943787))) (node (node (lf 774704907278172292) (lf 3539297) (lf 101165136543766) (lf 774704907278172292)) (node (lf 64325524332597) (lf 1008922877850550356) (lf 64325524332597) (lf 64325524332597)) (node (lf 16443416725) (lf 1117009263874179126) (lf 16443416725) (lf 16443416725)) (node (lf 62129722499121) (lf 1130538757541249062) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3691175955) (lf 954852741669879836) (lf 7305793459875714990136) (lf 3691175955)) (node (lf 2056383) (lf 112160655638556) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 139651667968076) (lf 6241755165) (lf 6241755165)) (node (lf 69827109511223) (lf 1130533264412213352) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 30239724199943) (lf 900818892459933748) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670172896167502018) (lf 9298276000423524368428) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 698134917183275016) (lf 7315693605) (lf 7315693605)) (node (lf 1148555360443547838) (lf 8781587002582412951560) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1543577607) (lf 3195205) (lf 127552879132686) (lf 1543577607)) (node (lf 91277957943850287122169870) (lf 1135017068199903304) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 123157382692916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091627) (lf 1130533258775068692) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1006739465) (lf 3244399) (lf 135249997512726) (lf 1006739465)) (node (lf 101716973625493) (lf 1117010363385823299) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577650839) (lf 9150485886046581620800) (lf 16577650839) (lf 16577650839)) (node (lf 1085498367919390896) (lf 1130538758212337712) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 153935386148872) (lf 94568939175980) (lf 9002902928456405270596) (lf 153935386148872)) (node (lf 8389107757) (lf 9298275991627431346204) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 9298239989218691383372) (lf 8523604055) (lf 8523604055)) (node (lf 1144050661371723990) (lf 5239505895649074839560) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 12416508041) (lf 1135006073083625524) (lf 12416508041) (lf 12416508041)) (node (lf 1646665) (lf 105564793733166) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 1130533257969762312) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 6789077436038792790028) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3375437) (lf 7674674278363839266836) (lf 11208417415)) (node (lf 1450033) (lf 1080976073842098252) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 9298239976024551850036) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007368016167116) (lf 936833944711200790) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10109185075051545919507) (lf 3539321) (lf 114360215797796) (lf 10109185075051545919507)) (node (lf 93694038668630720082395158) (lf 1117024657037197379) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 136354475983048) (lf 9298276011418640646208) (lf 136354475983048) (lf 136354475983048)) (node (lf 64329148440629) (lf 1130517868833275972) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 157236471513102) (lf 1080971124496269356) (lf 9002947965552190685254) (lf 157236471513102)) (node (lf 17114325167) (lf 1008900880973873196) (lf 17114325167) (lf 17114325167)) (node (lf 15101305041) (lf 131956428636256) (lf 15101305041) (lf 15101305041)) (node (lf 16712114409) (lf 7305586267904576503816) (lf 16712114409) (lf 16712114409))) (node (node (lf 1044936279761125512) (lf 117653516083254) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128106595147973) (lf 138550143057966) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 1130512367516958732) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 8560226075896518934540) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335435) (lf 3391789) (lf 7231862345302922264590) (lf 1335435)) (node (lf 90673421238059478307651620) (lf 13087801408) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12175328511995280900106) (lf 900818886352879668) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15638241481) (lf 882790748645785614) (lf 15638241481) (lf 15638241481))) (node (node (lf 5167489029) (lf 3391835) (lf 7305658333195195957270) (lf 5167489029)) (node (lf 16174817457) (lf 16644333688) (lf 16174817457) (lf 16174817457)) (node (lf 64327135043605) (lf 1117004865827602486) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762366017710) (lf 882796796832153638) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 954848892909928580) (lf 783715955829489692) (lf 7674737344151785357360) (lf 954848892909928580)) (node (lf 516157) (lf 9297942725255005323292) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 9371954905720602493000) (lf 2056395) (lf 2056395)) (node (lf 139104664330421) (lf 1130538759688732742) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10773348923200854310916) (lf 1008901984982138926) (lf 135256305746036) (lf 10773348923200854310916)) (node (lf 1663171) (lf 8265096202707324796972) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 9372026971011221946454) (lf 1925315) (lf 1925315)) (node (lf 139105000128748) (lf 101164197019656) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 96766553096206) (lf 9463472261)) (node (lf 1433647) (lf 13423370312) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 8855337974269622157364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792478797) (lf 1130485979774369812) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7527046286980775231620) (lf 3260771) (lf 107762206408726) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 1117009263874179139) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 1135024762163740726) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 882802294390292528) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14362534034) (lf 1080953531236483100) (lf 7674737348549831868472) (lf 14362534034)) (node (lf 1400987) (lf 9298077833243826683932) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 9298113888429124780108) (lf 16980386013) (lf 16980386013)) (node (lf 113038991888536552793096246) (lf 16846225512) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10847144907794593103878) (lf 12080930868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 7379508373079091216430) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 1130485978969063432) (lf 15906709733) (lf 15906709733)) (node (lf 3195139) (lf 129751499767816) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 7231799298206673846292) (lf 2617368583)) (node (lf 131403519221927) (lf 1144024264971190339) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854107422429315212) (lf 139650057355316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 10403086356) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5435940873) (lf 3482023) (lf 7231916400593078714404) (lf 5435940873)) (node (lf 828761849185206420) (lf 1135024766928781398) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14430150857) (lf 116561118134336) (lf 14430150857) (lf 14430150857)) (node (lf 16577896691) (lf 1130512370469748792) (lf 16577896691) (lf 16577896691))) (node (node (lf 1286173) (lf 900827139401121836) (lf 8707800059272789360708) (lf 1286173)) (node (lf 4362592311) (lf 8264925065921484406828) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 9372081008709192351820) (lf 17114603743) (lf 17114603743)) (node (lf 66528440393785) (lf 76974940848136) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11879620745) (lf 1144021519816441908) (lf 11879620745) (lf 11879620745)) (node (lf 57729796874311) (lf 7822320302841473335342) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986864231) (lf 10402988040) (lf 7986864231) (lf 7986864231)) (node (lf 3490065) (lf 82472767504396) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3490125) (lf 7674728321559367811092) (lf 1122313)) (node (lf 4362477615) (lf 1135019264605519939) (lf 4362477615) (lf 4362477615)) (node (lf 123159329734856) (lf 900825483422728246) (lf 123159329734856) (lf 123159329734856)) (node (lf 9298226494919463764140) (lf 1130533258909286422) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013723795) (lf 3391869) (lf 101166210285606) (lf 12013723795)) (node (lf 1515577) (lf 1135039060579942512) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 7822338331533634011208) (lf 761931) (lf 761931)) (node (lf 68727329300533) (lf 1071964473856475204) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 15033958556) (lf 1135001672419401772) (lf 127556637229126) (lf 15033958556)) (node (lf 11806208975238779568176) (lf 7896071249239915102252) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942181) (lf 136355548954736) (lf 942181) (lf 942181)) (node (lf 1121531563521933496) (lf 82472499068936) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3154485291) (lf 131952334995510) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614601) (lf 9298113871936450363438) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 1130534357749841932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440927) (lf 114358605185036) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 6493920524759159963662) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 138549404860470) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035269) (lf 9371909855430677545006) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960349040712) (lf 698139315632504846) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1006739467) (lf 3375445) (lf 8560181044298291658772) (lf 1006739467)) (node (lf 7583834161) (lf 14227767363) (lf 7583834161) (lf 7583834161)) (node (lf 1728595) (lf 1144019866924613686) (lf 1728595) (lf 1728595)) (node (lf 69826572574767) (lf 10403102742) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3557007381) (lf 3539325) (lf 8560181054193896308774) (lf 3557007381)) (node (lf 66524816023607) (lf 1135043453861691459) (lf 66524816023607) (lf 66524816023607)) (node (lf 12765696389844770111562) (lf 117661166649416) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 136905641320629) (lf 13154607172) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 319523) (lf 95668450803758) (lf 9003056057440805912656) (lf 319523)) (node (lf 12953575609) (lf 7896107278036934131756) (lf 12953575609) (lf 12953575609)) (node (lf 106994141370981130044981282) (lf 139654889193596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007723) (lf 9002758780282980319240) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1089541) (lf 3506479) (lf 9076536752677232869390) (lf 1089541)) (node (lf 130303739125925) (lf 1080969474624847936) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921925) (lf 1080962874132054068) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052579048063176) (lf 1130517865209397262) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 95118293049483) (lf 3318163) (lf 8560081966206000955414) (lf 95118293049483)) (node (lf 92487031301390908245950482) (lf 16913031292) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14295916741) (lf 15033172022) (lf 14295916741) (lf 14295916741)) (node (lf 1974385) (lf 1130517866820010022) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 900809546141335580) (lf 9076734929752535203888) (lf 1237015)) (node (lf 516139) (lf 918820090991263772) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 9372081006510169096264) (lf 6510321741) (lf 6510321741)) (node (lf 9298262528114529304756) (lf 1130533262801600592) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15369347237) (lf 1116988376039227438) (lf 15369347237) (lf 15369347237)) (node (lf 46734412128261) (lf 9371909854331165917228) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 9372026976508780085344) (lf 1876069) (lf 1876069)) (node (lf 14093884496544902529086) (lf 107761266884616) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 8707691943194918322190) (lf 11074117765)) (node (lf 61026184060967) (lf 963880277192015939) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871693) (lf 7896125296833490157620) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722466349) (lf 1130500273425743892) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 385039) (lf 3309929) (lf 9002947939163911618582) (lf 385039)) (node (lf 93091568025196665124454420) (lf 1144030864524427348) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134471) (lf 1144037459110920246) (lf 14430134471) (lf 14430134471)) (node (lf 132507191877809) (lf 1130517867491098672) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825393685) (lf 1134992876326379548) (lf 127555697705016) (lf 3825393685)) (node (lf 4362575917) (lf 136349911810076) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 9298122895628379537484) (lf 16980353229) (lf 16980353229)) (node (lf 136905775440087) (lf 1130537662861443182) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1035923583015338118) (lf 963877534721294388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007083520135) (lf 954858784151748654) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676933) (lf 1130511267736879112) (lf 15906676933) (lf 15906676933)) (node (lf 3416479) (lf 6789041407241773760524) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9597689991) (lf 3375433) (lf 82473304375316) (lf 9597689991)) (node (lf 131404458746023) (lf 954875276826345539) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192781) (lf 9150548929844295155764) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091597) (lf 1130500273559961622) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5436219401) (lf 3277175) (lf 8560118002699601379364) (lf 5436219401)) (node (lf 31339772796967) (lf 1117015863829921888) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101239497) (lf 138551351017536) (lf 15101239497) (lf 15101239497)) (node (lf 16309182643) (lf 1130537659237564472) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164998020038557708) (lf 954857689941966892) (lf 9076843027138708570180) (lf 10478164998020038557708)) (node (lf 516151) (lf 7896017206044386557996) (lf 516151) (lf 516151)) (node (lf 1585320401457348688) (lf 138552693194836) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 13872496543863466164280) (lf 7231790284410349322248) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416589961) (lf 1335350) (lf 12416589961) (lf 12416589961)) (node (lf 57729259970569) (lf 8265060175009817395246) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 666609718919331852) (lf 6912794663) (lf 6912794663)) (node (lf 3424537) (lf 7674638245168773726220) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 6493929531958414721038) (lf 1335429)) (node (lf 26941055131685) (lf 139646432993334) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595131529) (lf 9371954891426951331886) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803303) (lf 738675560569667598) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3539285) (lf 127553281785876) (lf 13624254603)) (node (lf 132503030849709) (lf 14362001475) (lf 132503030849709) (lf 132503030849709)) (node (lf 16309215443) (lf 1135017065582231606) (lf 16309215443) (lf 16309215443)) (node (lf 132507192090799) (lf 1130504672546062372) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 83418980840616371454885892) (lf 3441023) (lf 127554489745446) (lf 83418980840616371454885892)) (node (lf 8120639541) (lf 1144052854756982908) (lf 8120639541) (lf 8120639541)) (node (lf 2056413) (lf 138551887888456) (lf 2056413) (lf 2056413)) (node (lf 139104933028069) (lf 1130517868967493702) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1368227) (lf 918829992434565166) (lf 129756331606096) (lf 1368227)) (node (lf 1597507) (lf 116559775957036) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 9150666041026793046100) (lf 1876163) (lf 1876163)) (node (lf 2056427) (lf 7674638242969750470664) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 91268994875406) (lf 4630585349)) (node (lf 130304007577741) (lf 1135012667535679552) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162573) (lf 7822284277342989189172) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 1130534357884059662) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479093893) (lf 3473761) (lf 7674674279463350894614) (lf 112710479093893)) (node (lf 1089970077883973778) (lf 963886879429279828) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14832803989) (lf 17046683702) (lf 14832803989) (lf 14832803989)) (node (lf 62129856913457) (lf 1071947981182058534) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 450583) (lf 918841536836894748) (lf 130853695766576) (lf 450583)) (node (lf 1564851) (lf 105563585773596) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 131955086458956) (lf 8389369941) (lf 8389369941)) (node (lf 66528440377399) (lf 1130538760359821392) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 125906229502117) (lf 1144009973803499566) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 9371954890327439704108) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 9298276037806919712880) (lf 7047258149) (lf 7047258149)) (node (lf 140204310388959) (lf 108860778528776) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 108861181181966) (lf 13221798021)) (node (lf 61026049777679) (lf 1117002669690388552) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 9371864822732938641460) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623630630988) (lf 1130512368053829652) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11678113930) (lf 3244397) (lf 129752439291926) (lf 11678113930)) (node (lf 134702591025331) (lf 1080981565829988419) (lf 134702591025331) (lf 134702591025331)) (node (lf 14967038103) (lf 1144050653250650166) (lf 14967038103) (lf 14967038103)) (node (lf 1085498367919587536) (lf 1071953478740197424) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 153933104447496) (lf 1144021518205829148) (lf 135252279214136) (lf 153933104447496)) (node (lf 4094074909) (lf 9371909845535072895004) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 9298167931624653324364) (lf 6510338135) (lf 6510338135)) (node (lf 1144050661371822310) (lf 16375832692) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 15637733541) (lf 1080971125033140276) (lf 15637733541) (lf 15637733541)) (node (lf 1035937878814244998) (lf 1116988373153005614) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 1130517864806744072) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 6493920523659648335884) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3490121) (lf 8560036929110215540756) (lf 10134610055)) (node (lf 8781442908838841073806) (lf 1008918479804039244) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965257) (lf 9150593965840568942644) (lf 7583965257) (lf 7583965257)) (node (lf 139104127590573) (lf 1130511268676403222) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1225023082331226120) (lf 3449251) (lf 107763145932836) (lf 1225023082331226120)) (node (lf 30239992635415) (lf 1144037461594194016) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159665344712) (lf 9150548936441364922432) (lf 123159665344712) (lf 123159665344712)) (node (lf 66528306159701) (lf 891820488761327684) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 157234323701774) (lf 1008900885470511148) (lf 8560226107782356140102) (lf 157234323701774)) (node (lf 1040447) (lf 918828887084285996) (lf 1040447) (lf 1040447)) (node (lf 193520556802128) (lf 136353804124246) (lf 193520556802128) (lf 193520556802128)) (node (lf 136905775554745) (lf 81372987424776) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 828759099600830600) (lf 116553870237750) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12101532530700077006856) (lf 123156980039726) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638257831) (lf 1130504670935449612) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 107761535320076) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 82472901722126) (lf 1335431)) (node (lf 59926672416781) (lf 918841539252813888) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560226109437932765320) (lf 9298276001523035996206) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257865) (lf 1130500273023090702) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155085) (lf 3490135) (lf 7305649325995941199894) (lf 1155085)) (node (lf 12953460909) (lf 16107044931) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 963882476215304246) (lf 1744981) (lf 1744981)) (node (lf 140203773485231) (lf 16845668388) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525670533) (lf 774708756574732316) (lf 101166881374256) (lf 117108525670533)) (node (lf 16711622837) (lf 6641611578635998052380) (lf 16711622837) (lf 16711622837)) (node (lf 1728715) (lf 9298122893429356281928) (lf 1728715) (lf 1728715)) (node (lf 136905641074869) (lf 1071965573368102982) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 29140078338053) (lf 954858789453594670) (lf 134155988795496) (lf 29140078338053)) (node (lf 680003) (lf 136350985551916) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 9371954913417183887446) (lf 1892547) (lf 1892547)) (node (lf 14020088513050675216444) (lf 7674674271766769500168) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 7674638246268285353998) (lf 2483200005)) (node (lf 1062946280693907596) (lf 918844280247222339) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827885064449117683724) (lf 109963242962996) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15772246187) (lf 9530466318) (lf 15772246187) (lf 15772246187))) (node (node (lf 918820095354028164) (lf 3162467) (lf 7305793441184017317910) (lf 918820095354028164)) (node (lf 31339638464533) (lf 1080980466318344259) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 1008923970718318646) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129454063665) (lf 11141341222) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5838921751) (lf 954848888547205148) (lf 7674728341350577111096) (lf 5838921751)) (node (lf 1466539) (lf 7822338307344378200092) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 7896161338824648720460) (lf 8389369885) (lf 8389369885)) (node (lf 66528440148023) (lf 1130534363923857512) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 56628540203047) (lf 900827139937992756) (lf 56628540203047) (lf 56628540203047)) (node (lf 7822338331541218279556) (lf 9372062976718496792620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 698136016694919176) (lf 7852564549) (lf 7852564549)) (node (lf 1148555359906676926) (lf 9002947931467330224136) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 130851414065166) (lf 2617319431)) (node (lf 91277957943850287122137102) (lf 1135017065582231619) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8117504253868195217548) (lf 131953475846196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873101) (lf 1130534358286712852) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3288457229) (lf 3285391) (lf 6494001601647080685604) (lf 3288457229)) (node (lf 134702591025317) (lf 1117010368419266646) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 112163071557696) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085498367650955440) (lf 11812429872) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1286299) (lf 107213926875180) (lf 9076689904751377694788) (lf 1286299)) (node (lf 8389107741) (lf 783720896786710572) (lf 8389107741) (lf 8389107741)) (node (lf 778327) (lf 9372026965513663807564) (lf 778327) (lf 778327)) (node (lf 1144050111280365782) (lf 6493884492663606050824) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 15637880999) (lf 1135006070465912884) (lf 15637880999) (lf 15637880999)) (node (lf 44535120453701) (lf 7896071250339426730030) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 1130534357481406472) (lf 7986815079) (lf 7986815079)) (node (lf 3408145) (lf 7231799293808627335180) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355901063) (lf 3391821) (lf 8560117993903508357140) (lf 13355901063)) (node (lf 35737416622125) (lf 1117004868713644108) (lf 35737416622125) (lf 35737416622125)) (node (lf 132505178579145) (lf 9372026952319524274228) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007368016167084) (lf 1130517865746268182) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10134659219) (lf 3187075) (lf 127554355527716) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 1117024662070427760) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136354475966664) (lf 9372062987713613070400) (lf 136354475966664) (lf 136354475966664)) (node (lf 68727597867093) (lf 1044942876092203076) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15101075613) (lf 1116987276527599660) (lf 114362497499206) (lf 15101075613)) (node (lf 139650863194286) (lf 1116987273641377836) (lf 139650863194286) (lf 139650863194286)) (node (lf 1843421) (lf 136354475212896) (lf 1843421) (lf 1843421)) (node (lf 136905641238713) (lf 7674521149379438624776) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1044936280432230536) (lf 117660831105078) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 110514274869385) (lf 139649654702126) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 936833944040112140) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 8707800028486463782924) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597579) (lf 3457325) (lf 7305649321597894688782) (lf 1597579)) (node (lf 90673421184014633310388236) (lf 954868685058244672) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15772262603) (lf 918833285130797108) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803273) (lf 1130511268139532302) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3020136461) (lf 3440987) (lf 91269531746326) (lf 3020136461)) (node (lf 1080969475564880044) (lf 16643981379) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12544308438262509879364) (lf 1135019264605519926) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1080995317913796782) (lf 1130511269750145062) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 954862087519248530) (lf 783712101566103580) (lf 108863462883376) (lf 954862087519248530)) (node (lf 499763) (lf 7379508363183486566428) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 9150666034429723279432) (lf 1663131) (lf 1663131)) (node (lf 9298276040563618513108) (lf 13288824902) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10773348927598900822020) (lf 1008913530592428078) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728707) (lf 8265105209906579554348) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 9298276023513268551766) (lf 1925283) (lf 1925283)) (node (lf 139105000128732) (lf 7305793433487435923464) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 7231952417295469838350) (lf 10000343173)) (node (lf 26941189349415) (lf 954873083104755784) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323595) (lf 9150485879449511854132) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792478765) (lf 1130493676355878932) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918828892453707908) (lf 3309923) (lf 7674737329858134196246) (lf 918828892453707908)) (node (lf 93089501971846011145191444) (lf 1117009268907638868) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104422856248672326) (lf 1144031961552699446) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 132507192107217) (lf 1130511270421233712) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117657878806662) (lf 1080949679992627228) (lf 8560181064089500958776) (lf 117657878806662)) (node (lf 2056363) (lf 116558702215196) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 9371900864724097204300) (lf 15101304989) (lf 15101304989)) (node (lf 140204444672243) (lf 1130534364192292972) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10847144912192639614982) (lf 954862087988478004) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630279) (lf 98967723868206) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 1130494775062216712) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 130851011411976) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764852231) (lf 3162439) (lf 7305586274501646270484) (lf 4764852231)) (node (lf 131403519221903) (lf 1144024269602144328) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898083468) (lf 8265096207105371308084) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307900154029) (lf 16845537300) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5436219407) (lf 3539313) (lf 7305703376888051138596) (lf 5436219407)) (node (lf 1098979476296319140) (lf 1144031964036055126) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711868629) (lf 117660629778496) (lf 16711868629) (lf 16711868629)) (node (lf 16443662547) (lf 1130517868027969592) (lf 16443662547) (lf 16443662547))) (node (node (lf 1279055281468375052) (lf 918828887084392492) (lf 8781587035567761784900) (lf 1279055281468375052)) (node (lf 4362592303) (lf 8855220876281263800364) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 117661971955796) (lf 17114587351) (lf 17114587351)) (node (lf 66528440295481) (lf 6051171642093026263048) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 15637815461) (lf 105564055535670) (lf 15637815461) (lf 15637815461)) (node (lf 44535120453641) (lf 8265042160611307880494) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 16845438984) (lf 7449927751) (lf 7449927751)) (node (lf 3391763) (lf 7305649320498383061004) (lf 3391763) (lf 3391763)))) (node (node (node (lf 73733) (lf 3539277) (lf 8560172037099036901396) (lf 73733)) (node (lf 7583703087) (lf 1135019269370642508) (lf 7583703087) (lf 7583703087)) (node (lf 131955422757064) (lf 918839882200645686) (lf 131955422757064) (lf 131955422757064)) (node (lf 9298240007367613317292) (lf 1130534358420930582) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161436819) (lf 3416479) (lf 7305793449980110340134) (lf 14161436819)) (node (lf 35737953558581) (lf 1144046257687216240) (lf 35737953558581) (lf 35737953558581)) (node (lf 778323) (lf 8855355999663247949896) (lf 778323) (lf 778323)) (node (lf 68727329169461) (lf 1130534361507938372) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1835200) (lf 1135014320024813612) (lf 129755660517446) (lf 1835200)) (node (lf 1441187619047702584) (lf 9150449846254446313516) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876647) (lf 138554572243056) (lf 876647) (lf 876647)) (node (lf 2056315) (lf 7231862342004387381256) (lf 2056315) (lf 2056315))) (node (node (lf 7181017131) (lf 131954482479158) (lf 7181017131) (lf 7181017131)) (node (lf 15638012103) (lf 8265105211006091182126) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 1130537656284774412) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 127552744914956) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 1106053) (lf 3227941) (lf 81373390077966) (lf 1106053)) (node (lf 15772016811) (lf 138546787147830) (lf 15772016811) (lf 15772016811)) (node (lf 114912455598217) (lf 8855446057362144362542) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757368004680) (lf 1130484879860072462) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9814001136676590682123) (lf 3391829) (lf 108861583835156) (lf 9814001136676590682123)) (node (lf 11216124835161333678124) (lf 14228676692) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5839167571) (lf 13422362678) (lf 5839167571) (lf 5839167571)) (node (lf 69826438324271) (lf 16845553686) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5704491029) (lf 3359103) (lf 108862791794726) (lf 5704491029)) (node (lf 8120639543) (lf 1135043458626453624) (lf 8120639543) (lf 8120639543)) (node (lf 1827037) (lf 123158724870216) (lf 1827037) (lf 1827037)) (node (lf 139104664576213) (lf 13154345028) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 352291) (lf 107214061092910) (lf 9076843033735778336848) (lf 352291)) (node (lf 12953575601) (lf 9298059827641410191404) (lf 12953575601) (lf 12953575601)) (node (lf 1892581) (lf 8855446078252865290324) (lf 1892581) (lf 1892581)) (node (lf 2072827) (lf 91268592222216) (lf 2072827) (lf 2072827)))) (node (node (node (lf 872488965) (lf 3178801) (lf 90169483231246) (lf 872488965)) (node (lf 130303739125901) (lf 1080969471201927232) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921869) (lf 1116991671687888948) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449976939) (lf 1044920335231418382) (lf 7449976939) (lf 7449976939))) (node (node (lf 112710479093899) (lf 3375457) (lf 9076590800270807924758) (lf 112710479093899)) (node (lf 12148170899) (lf 17046986878) (lf 12148170899) (lf 12148170899)) (node (lf 16443416787) (lf 16107044918) (lf 16443416787) (lf 16443416787)) (node (lf 62129856946281) (lf 1044926383417786406) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 188435) (lf 900805692213452828) (lf 114361021104176) (lf 188435)) (node (lf 1007679) (lf 10469425180) (lf 1007679) (lf 1007679)) (node (lf 8389402717) (lf 116561923440716) (lf 8389402717) (lf 8389402717)) (node (lf 9298276040562678857908) (lf 1071971070926241872) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12148056197) (lf 1116988373153112110) (lf 12148056197) (lf 12148056197)) (node (lf 97926090784102505085681668) (lf 8855446056262632734764) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315726437) (lf 9298276029010826690656) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544902398014) (lf 7674737322161552801800) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 9002839848374808018958) (lf 13221601413)) (node (lf 61027123601455) (lf 963880284506996808) (lf 61027123601455) (lf 61027123601455)) (node (lf 130306155323589) (lf 8265060178308352278580) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792429645) (lf 1130504671472320532) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 95667109314694) (lf 3342697) (lf 9076734915458884042774) (lf 95667109314694)) (node (lf 93091568025198314593222676) (lf 1144030862041055299) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16577650899) (lf 1117024657037197366) (lf 16577650899) (lf 16577650899)) (node (lf 132507057856721) (lf 1044931880975925296) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3825393673) (lf 1135014318951071772) (lf 129754720993336) (lf 3825393673)) (node (lf 4362575901) (lf 138548935098396) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 9371909871923351961676) (lf 14832738461) (lf 14832738461)) (node (lf 140204310421719) (lf 1130538762373087342) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11879637157) (lf 1008905283517022260) (lf 11879637157) (lf 11879637157)) (node (lf 127008023044231) (lf 963865983540707374) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676901) (lf 891797947497889800) (lf 15906676901) (lf 15906676901)) (node (lf 3449251) (lf 7674485122781442850828) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134560903) (lf 3408201) (lf 7305649324896429572116) (lf 10134560903)) (node (lf 131403384938639) (lf 954875284275494988) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223437) (lf 9298122882434240004148) (lf 6510223437) (lf 6510223437)) (node (lf 139104396091565) (lf 828747553654112278) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1225005487863463944) (lf 3342711) (lf 101166076067876) (lf 1225005487863463944)) (node (lf 31339772698647) (lf 1117015865977405536) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711950549) (lf 139650862661696) (lf 16711950549) (lf 16711950549)) (node (lf 9224480056519836713138) (lf 1130538758749208632) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312397) (lf 954857684640227372) (lf 127556503011396) (lf 10537312397)) (node (lf 8523341879) (lf 8264952087519248678956) (lf 8523341879) (lf 8523341879)) (node (lf 193520556818524) (lf 139652204838996) (lf 193520556818524) (lf 193520556818524)) (node (lf 1693419988264484920) (lf 7305577260705321746440) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 15637881009) (lf 548918) (lf 15637881009) (lf 15637881009)) (node (lf 57729796874249) (lf 9298077843139431333934) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 1130485979237498892) (lf 16040927463) (lf 16040927463)) (node (lf 3490073) (lf 96766418878476) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 6789077437138304417806) (lf 1597573)) (node (lf 59926672416811) (lf 139651063988278) (lf 59926672416811) (lf 59926672416811)) (node (lf 15638077641) (lf 9150666020136072118318) (lf 15638077641) (lf 15638077641)) (node (lf 16175145191) (lf 747682759824424974) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624270987) (lf 3359063) (lf 130851816718356) (lf 13624270987)) (node (lf 12953460911) (lf 14362894422) (lf 12953460911) (lf 12953460911)) (node (lf 14430134419) (lf 1144024264971190326) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735783) (lf 882795697320525860) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516339626131) (lf 3506559) (lf 7305739412282139934768) (lf 99516339626131)) (node (lf 8120705081) (lf 1144052852273938499) (lf 8120705081) (lf 8120705081)) (node (lf 1810587) (lf 139651399532616) (lf 1810587) (lf 1810587)) (node (lf 139104933028053) (lf 1044943975603830854) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1400995) (lf 11677319203) (lf 130855843250256) (lf 1400995)) (node (lf 565315) (lf 117659287601196) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 9298239993616737894484) (lf 1876131) (lf 1876131)) (node (lf 2072701) (lf 96766150443016) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 6789194530728616263694) (lf 1409392645)) (node (lf 130303739076749) (lf 1135014321366990912) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 9150449850652492824628) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 1130537656418992142) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835717) (lf 3490145) (lf 9002839852772854530070) (lf 112711552835717)) (node (lf 1482805) (lf 963886874261880899) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 1008922871206674486) (lf 16443416773) (lf 16443416773)) (node (lf 62129722695761) (lf 1130534359494672422) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 712727) (lf 10469531676) (lf 134152230699056) (lf 712727)) (node (lf 1564843) (lf 109961632350236) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 136353133035596) (lf 6241820701) (lf 6241820701)) (node (lf 69827109511271) (lf 13959913552) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 8412526040113556504708) (lf 98966985687092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 9150666019036560490540) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 9372063014101892137072) (lf 7852630117) (lf 7852630117)) (node (lf 1148555360443678942) (lf 8560226073697495678984) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1105927) (lf 3547567) (lf 8707800029585975410702) (lf 1105927)) (node (lf 91276186993368266130636814) (lf 1117002666804314179) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121509793800333) (lf 116560312827956) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824881924623630630956) (lf 936833944576983060) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11678113926) (lf 3309933) (lf 130851950936086) (lf 11678113926)) (node (lf 99517816152213) (lf 1080981571400237142) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577650887) (lf 1144052852273938486) (lf 16577650887) (lf 16577650887)) (node (lf 1085498367919587504) (lf 1130534360165761072) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 153935386165268) (lf 783720904101576748) (lf 7674737355146901635140) (lf 153935386165268)) (node (lf 8389107765) (lf 9150593952646429409308) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 9371954907919625748556) (lf 8523620447) (lf 8523620447)) (node (lf 1144050661371822294) (lf 16846323828) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 12416589991) (lf 1116991674574110772) (lf 12416589991) (lf 12416589991)) (node (lf 8486466154191170060422) (lf 1135002771930923054) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 1044920334828765192) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3383707) (lf 7674512144379207122956) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 3539273) (lf 7674638249566820237332) (lf 11208351879)) (node (lf 8781505959783715651726) (lf 1080976071694614604) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7584096337) (lf 9298167918430513791028) (lf 7584096337) (lf 7584096337)) (node (lf 130307497500845) (lf 891797948437413910) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1225023082331209736) (lf 3473785) (lf 8560181053094384680996) (lf 1225023082331209736)) (node (lf 65424633258023) (lf 1144037459110920259) (lf 65424633258023) (lf 65424633258023)) (node (lf 136354475983060) (lf 9371909865326282195008) (lf 136354475983060) (lf 136354475983060)) (node (lf 68727329415253) (lf 1130512371275055172) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 157236471185422) (lf 1080958479508570156) (lf 8707800060372300988486) (lf 157236471185422)) (node (lf 12953575599) (lf 11543167020) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 138552827412566) (lf 1843423) (lf 1843423)) (node (lf 16712130793) (lf 6124994647185017716744) (lf 16712130793) (lf 16712130793))) (node (node (lf 1044936280432230564) (lf 117653515976739) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 114912455614661) (lf 131953073193006) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 882790748511567884) (lf 16577847527) (lf 16577847527)) (node (lf 3440925) (lf 7674737324360576057356) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 6125057700878335901710) (lf 1597575)) (node (lf 59926403915789) (lf 12886237248) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181279307) (lf 9372062977818008420398) (lf 7181279307) (lf 7181279307)) (node (lf 16175145189) (lf 828747553117241358) (lf 16175145189) (lf 16175145189))) (node (node (lf 3020005387) (lf 3539287) (lf 8560027923010472411158) (lf 3020005387)) (node (lf 16174686381) (lf 16107724912) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158341) (lf 1008918473160097846) (lf 64327135158341) (lf 64327135158341)) (node (lf 140203773452463) (lf 1130500274633703462) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136348821) (lf 774704902311346204) (lf 7674728336952530599984) (lf 117110136348821)) (node (lf 16711688377) (lf 95667980976156) (lf 16711688377) (lf 16711688377)) (node (lf 2056403) (lf 9150593976835685220424) (lf 2056403) (lf 2056403)) (node (lf 139104664461525) (lf 1130534361642156102) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 55528894341157) (lf 963865983540641827) (lf 135255500439656) (lf 55528894341157)) (node (lf 1614019) (lf 138550008840236) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 9150666042126304673878) (lf 1892515) (lf 1892515)) (node (lf 14020088513050138345532) (lf 8560117987306438590472) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 8560081961807954444302) (lf 4630683653)) (node (lf 1062944631225090188) (lf 918844288233209928) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947084) (lf 7822320306140008218676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 16845488142) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891447050372) (lf 3195235) (lf 7674728322658879438870) (lf 918828891447050372)) (node (lf 64325255864357) (lf 1080980471888609364) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 1080981565829988406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510795824) (lf 16845684774) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10134634630) (lf 954870333855924252) (lf 8560172056890246201400) (lf 10134634630)) (node (lf 1466523) (lf 7896125283639350624284) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 8265096220299510841420) (lf 15101305045) (lf 15101305045)) (node (lf 69826975031351) (lf 1130538761970434152) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10846928735012479320070) (lf 918833290969448500) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412634141899923931268) (lf 9372080991117006307372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 1130484879457419272) (lf 7852564517) (lf 7852564517)) (node (lf 9408965512754617893054) (lf 114358336749576) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 134149948997646) (lf 4764803079)) (node (lf 131403519221931) (lf 1135017070347386952) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707800064226900869260) (lf 136351522422836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873069) (lf 1130537656821645332) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5435940877) (lf 3408241) (lf 8560036937906308562980) (lf 5435940877)) (node (lf 134702591025301) (lf 1135024764781297750) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 7896125303430559924288) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1085497268139327664) (lf 16845766704) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1269907) (lf 864785697394393132) (lf 108864805060676) (lf 1269907)) (node (lf 95509714830349899516968988) (lf 95669054717996) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1040479) (lf 9298276018015710412876) (lf 1040479) (lf 1040479)) (node (lf 2039929) (lf 6789032397843495747592) (lf 2039929) (lf 2039929))) (node (node (lf 15637733513) (lf 1144013272338382900) (lf 15637733513) (lf 15637733513)) (node (lf 57729259987013) (lf 9371810776238875213870) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 1130537656016338952) (lf 7047274567) (lf 7047274567)) (node (lf 3440913) (lf 7305586270103599759372) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13356032135) (lf 3440973) (lf 101165002326036) (lf 13356032135)) (node (lf 3288719405) (lf 1117004870861127756) (lf 3288719405) (lf 3288719405)) (node (lf 132506252353741) (lf 9372062981116543303732) (lf 132506252353741) (lf 132506252353741)) (node (lf 8855504637150434525356) (lf 1044920335768289302) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013707411) (lf 3219847) (lf 7305703377987562766374) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1135039058432458864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 9372081002112122585152) (lf 778333) (lf 778333)) (node (lf 68727597867061) (lf 1130531062973005892) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1573020) (lf 1116999921515298860) (lf 9003056051943247773766) (lf 1573020)) (node (lf 1581121) (lf 1144008871808253996) (lf 1581121) (lf 1581121)) (node (lf 1843409) (lf 138553498501216) (lf 1843409) (lf 1843409)) (node (lf 16712114361) (lf 8559964864919107715080) (lf 16712114361) (lf 16712114361))) (node (node (lf 1044936280432214152) (lf 123156241842230) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14027399367) (lf 8265096203806836424750) (lf 14027399367) (lf 14027399367)) (node (lf 16577781927) (lf 1130517865075179532) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 8781587004781436207116) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335443) (lf 3359023) (lf 8560027918612425900046) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 954868679756505152) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 12080037940) (lf 13758980235) (lf 13758980235)) (node (lf 16712081641) (lf 891797947900542990) (lf 16712081641) (lf 16712081641))) (node (node (lf 5167620109) (lf 3473755) (lf 6789194535126662774806) (lf 5167620109)) (node (lf 1466419) (lf 16644595832) (lf 1466419) (lf 1466419)) (node (lf 12544200348022960848916) (lf 1144026463994478646) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1144046262788374702) (lf 891803996086911014) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 954862087049461892) (lf 810737553593761820) (lf 8560226095687728234544) (lf 954862087049461892)) (node (lf 499755) (lf 7527082315773431414812) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 9298239987019668127816) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9298276040563618513076) (lf 13288562758) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88255274414894044026257412) (lf 1080959579020197934) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 8855401020266358947884) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 9372081014206750490710) (lf 1990851) (lf 1990851)) (node (lf 139105000063196) (lf 7674728314962298044424) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 11074084997) (lf 3277117) (lf 7305739393590442262542) (lf 11074084997)) (node (lf 26941189349391) (lf 954873077803057219) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724082829) (lf 9371846808334429126708) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722662989) (lf 747682760227078164) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1171471) (lf 3178857) (lf 8560181045397803286550) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 1135023665269669972) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12617996332616565440534) (lf 1080987063388209206) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 132507192107185) (lf 891809493645049904) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14362534022) (lf 1116982328255512604) (lf 108863999754296) (lf 14362534022)) (node (lf 2056347) (lf 117658213859356) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 8265105227498765598796) (lf 14832804045) (lf 14832804045)) (node (lf 136905775538391) (lf 1130537662727225452) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 11745419399) (lf 954870335466537012) (lf 11745419399) (lf 11745419399)) (node (lf 12027736542807803314182) (lf 8264952088618760306734) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241477) (lf 792718755695558664) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 134149546344456) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617434119) (lf 3211591) (lf 7674521155976508391444) (lf 2617434119)) (node (lf 131403384971431) (lf 13690830915) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712209) (lf 9371900851529957670964) (lf 1712209) (lf 1712209)) (node (lf 139104396091621) (lf 738675561106538518) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3288440841) (lf 3277173) (lf 8560081973902582349860) (lf 3288440841)) (node (lf 1098979476296319124) (lf 1144031961552699459) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101255881) (lf 123158187999296) (lf 15101255881) (lf 15101255881)) (node (lf 16443662515) (lf 1130531062167699512) (lf 16443662515) (lf 16443662515))) (node (node (lf 1279072873654419468) (lf 918841537910636588) (lf 9002947964452679057476) (lf 1279072873654419468)) (node (lf 532543) (lf 9150368781461153497132) (lf 532543) (lf 532543)) (node (lf 139653010940118) (lf 123159530176596) (lf 139653010940118) (lf 139653010940118)) (node (lf 66528306077753) (lf 6493893499862860808200) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416491657) (lf 109964249595958) (lf 12416491657) (lf 12416491657)) (node (lf 57729259986953) (lf 9298059828740921819182) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 698136016963354636) (lf 7449927719) (lf 7449927719)) (node (lf 3277077) (lf 8560027917512914272268) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598025) (lf 3178833) (lf 9002893894868871446548) (lf 598025)) (node (lf 4362477613) (lf 1144026466477916236) (lf 4362477613) (lf 4362477613)) (node (lf 131956429430988) (lf 12885426230) (lf 131956429430988) (lf 131956429430988)) (node (lf 1957999) (lf 1130537656955863062) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7674728331454972461094) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 1144046255204073539) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 9298077857433082495048) (lf 778315) (lf 778315)) (node (lf 112434528969722038816768052) (lf 1130537660042870852) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15033958556) (lf 1144008874291871788) (lf 134153707094086) (lf 15033958556)) (node (lf 1441187619047702576) (lf 7527172396562072010796) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942183) (lf 139654083887216) (lf 942183) (lf 942183)) (node (lf 1024123) (lf 7305649318299359805448) (lf 1024123) (lf 1024123))) (node (node (lf 11745468587) (lf 136350381572150) (lf 11745468587) (lf 11745468587)) (node (lf 13490512009) (lf 8855401021365870575662) (lf 13490512009) (lf 13490512009)) (node (lf 66528037642341) (lf 1130538755796418572) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 129751768203276) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p33780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c560c285e305e206f2989c5eb07320ff41e6530f80964c3a988c1850bca06f2987c40907714c3612181baa61708ec068530990c24bf40dd40bd82ce010c05e52e5a5ca205a983c007002e172425783b8a60b059c00380130962046a981c85310bd4c0625982d7023d4bfe3a787510bde499297ec8a510294bee2cc869aa5f3169c30352f78bde1d54266c5990d45132626684c90a3d4bd630392f3877e4bc694288bea5df09140dd52ed8b321c72975c74d0d2a168a90fc077243d4ba62e484af251921361cb884ca55b010c0b392aca5cf0bc496952e59082231c30152e3871205da970c5e109760f0296fc5f500d60f3a96ec03b0ea549de0c19276a5a7061496952db830a0ba40de88f50c114b6626883cea5af002c0038136a5ab001c09c52d38bb2017c0de52d18db61db43a843c987320f22393c07107991c868d18170827f133c1e4413b827e004c09d467d8e4e162c39046798cfa162433c52cf88e614e422e52cd8efe14c4050926b0c96087c965c901103b236c40e4ceb8dee1be467552c98bae181a963c1fb04a54b162e681aea5871b6c38f52c18b921c7a95fc0a11fe94af623784691a55066e0c18031042e066a95dc0f5023d4ae608b82dea56f18ac33d52b58112031a3a9c089016d1d3e3a785930ea507160c685f7038910ee1b7843a9223244441ec32b109e20f2959c2f72563243441ac8ed10694abe2c98724a55b022405a52ab82b2055405a52a981120322953c18f0402008a952c2e903794a8e11d869ca54300542d1529f8bca0efe1c883bea53b0e4403183c0a537202446fc8d511bd4a66025811aa52f06342f985a2a52b18140dd88f58d3e22fa413c8f5104d21fe942887ea52707fc13452919dca0ad472b528f893a23fc444c8ed11114a361cb840b00820ee2945c5a30f161b8428f4c7b860e0c3c63d48fb830647d40cf47c591f61f14454856691d723fc3b187c78f8e23aa944c3490f250ea61c783a8a50f200c942c8f510b94a0e0c1819a8f271dfc3c9528180ce020a93fc77f069e1e4a93ec5e70c491b763c586dca4f70e3c2d583e1075149e68dc869c8dbb1b7428f5277856a16b401a819ca4eb1c6c3ce40bd81ea046a05cc0b9001202f2939c46701d549a69348566a4e314fc1d78454a4df0d940968170a4db0dc43c4873d0f6549261ae92488e2f1c5c38385a2a4d70d4c3258796a4d30dfc933c8af1162212a3cfc78906e2156c3d985ef0a761e7c315925aa4cb156c931443b83fe0a2c1374435886a13ec21d52638f120dc43da52618aaa04bc0b784c18982497e8fc87faa4bb15143cf525b8f0e1e743cf86db0b86168a091c2930d9d047608e800b0245496602583b48f7b006400980c88f7700143de87baa4af18c421043d180ea0f4292ac5690f52494e48388a68fcb23b43f243d1873213542fa83d08f6f0dcc3db52518d5a174c304524f8b5a066a917c399245d493625984ee8af71cec2bd8606a497012c08f524986920dfa923c8f5117d05ae0aa816aa48b03d409e47b78f121eda1e5c3990795490e1cb818b009a008a920c5c5089a0eca91fd23b0c0d48f67168e2b0a3d48ee40288c0a473173402683b690b3229442c5237826e48d600c80c6900b23dc40252338db61d421e5c4d107ee0f2a918c5eb244948be26883f7079d48b607b8340a45703d4406c04905b2047a3e1c7c31019024e0ac8092a453023c064522787320f2a912c3990799487e1cc921ea43347c470947f7a4321fda911c67f04dd1f3e3e787f68f231dfc3c852218192006409b521f8bf20f3290ec18d038903ee07d8136a43703d409b52199212229a088c1150222008a90bc15b02f148562cc871ea42707fc137521187320f42907d1fb0ad148361cc85f907a1482e0c685f9038947fe33491fea41319fc35b47df91aa1f7a466c8e31199481e36d871ca40b14e422a52038a7648063c3879e90a723dc429488f9212223a8ffc47508ad47f63ed88a8903723f440d47cf8f9e229c2b451fba35e22a244ac8b1112947e63e38892a3ef0a3c1c551f590b2229440547b18f121ec28f9c85311ee23028f8c15901911d863b482e90ec147be37b834f0f2947b63158674a3d71f1c41a82f6a3d307fc13551e78bd218928f2c1ff0cde069411951e38b0e1d328f0c5930b321a628efc5870b121a628eec3831205476e04a863923ad23662f7874c8f931f2446c51bb86a246ea8e8c34d23a147660c781910681475e0ff8234a3ab203c47a8850a3a71e1c33887a0916b1dfc45a51d18efe14d437b8794a39f46d41be51cd8f921f6407547ed908a1f6e47e87ec8f971f2c3ed51cb834208c28e4c2c1108a20b647e882ca38f0e6c1ce851ea38b10fc28f51c3890e12828e0c4870981235e46b86b8a37f0a141bf51bd8c86087a8ddc5350c861e5a8dcc1ff068146de29a8160a36b46bc42251b38f9e223c26048b58a6a1e52426c5c907711a86401869f91ea203a067c69f0b221a82066c0cd0022033a1bdc91106f61f363e6884c8f731ee445a85849047236c41151b180f607d240fc909103d235e46b91af91fa23ea8d6c28506be0dfc8d5c1732353210c8d3c9090fed46960b991a3921e1ffe45887fe920f242448351a18b0a22fc47a88b4a33f0c9410f43838f961fca1c0c38306360e022b6c41d08a515ae2b684f70ad54676181835b0701) (ReplayFast.packedGroup 6 0x408699c90eca03f0ffc7ee501d8b521d7c3035019806649f280bc5b50755402609883c0a00712c41dc4fdda70a42647ee8fdf825e34127eed0f31fba3f7c80b806923ca075c97e4fdfa70a3f7480490f31fbe4e2480e930f200607ac0a290189fbf4bf480f92db00d64b7c99985d925d24094810902305e21d6435585a925ca4b4a7eecfdf03ae3f72833c5bf076d3f7e86c8fdd03d6439c9c69385213201649cb90f09fbb4e348798fdd03ca03749704fdda1e64e348758041270a020c06b8fdd21c642548759305028a419a7eecfdf07b63f729cbc5e511462054430812f07854e56020939380d6020a9c8c3bf25e21822305c2e72599182630585790c114e3e078802f010a1eea426c4b510994e36035922692131d74484538980d646f284bc41f0125425684b83db21294e16033928126db002c09c501da03a0f5480d535fa3e64ce2875d0eb21de0f848745359a34e05c29a4c5d7077d4d1602d935ea67717640dd53398b561812999c5f1079d438e87283db21c54bf680f83db20394bae3ac8602a5c343741ed90dea5b7407c1f0901aa59b4a7c94ad2fd262149f6215927aa1d70f6c1ea90eaa0d341a494f52758b521d7c305526b8b8a0eda927c6190ede1dcc37385a2a46f4a7c2f2824320d148868f0874aa3df477c93e506990c6205c0dd5067a0d20f6c83351e58bf20f3a8dec5eb079d46ee2f792ea9213176496d48fd80864e12476c5d9252923962d3935891c717649b648c78bba231a46dc353259923560369236919301b491048bd86a646f245dc397271122e617493448d531aa499c48b18eee4cea457c063266522961c892e09147018c9a448a18306493a44fc77f24d522763c392748f3f1e7c93247998efe1e620cfc183033d06660c18198833b060c0ce43a7871e0e9a1d6c38f075906de0c281b687830e441e041bb830a06ea0dcc18503711e963c087a48f571e043d547a78f021e9a44dc28923c922663bf91ba909f1dfc8f747958efe1e521e1c39107851e5e3bf87968f531e043d44801909e20023fac84f0fe91fa642787e88fbb22c43ee40879162021a43dc8b1115d21b6458887a908322c443647e791621f9a3e0c8410f810016452800490c32294430487991b621e2435c8db10d51f6646d87d890d323b4434482f91da20ba3e8c8fd0fa11efe47e87be81e723f4079487591fa21d2414c909105120c6484883089132354244435791aa0d5a152c8d50549220e46a88e48837238c20d4629919218a22c2c8bd0b0921c645d8584907f22e42c245059146141241dc89d0a0920e644f85049053226428247dd914214123e8c89b0a0912264418488883721c420d4357907e0d5a195c83b06551efe41c832a854b20a415240f38fba03ca043c7d1010d00163df80048f831f04002538b8be20f22988c06326214b7e1cc92de8e4f0e6439352c583164b120cdc5b303354a7e031929ea4af0e6c92b525d8f0e497292cc39724b10f2e03a83caa4830e5c920522f80ea48ba07fc15701fd1b9e3c586e68413063c10447af8f121eba3d9c7890f651ed63c487b488430e6c21041af831606ba1dac39707690eee1cb83ba8c6f1e3431b479d8f0e1e723cdc7870f350f3e1cc83ce855b06441564493873a124a3d0c7870f4122d61aa88b4876f0e5c1db43b3872e0eca47bc5f511ed482e03b920aa4730e5c91c51d38a8a474a9c4c449076d4dae3528698837b17640c2936b03794e1e0359224a70b059c08c9383803202ca9c0c06b26ff17c4912537d8baa4dac973537b87fe0e6426792dea48f18ac339485d8bae217492392c8a663171499847f38fe60cac458883a902f210440b485d8722217498d83c0a6f300f49405377883e11629bac06501054dce00480caa52b061412286ad25294dc647a8604a6df17bc31585a2a6db1d74952936b91ea181a9b4d2f10c094d9e3b59232827f17d409f488791fa221a9b2c7ed06f14d8e2fb92d08af717542bd5351830a09340dd43ab871e0eaa9a6c77726a14cfe0c281bca61306142ec933e918f06149a6824d261115ee46388e70af54bbe0c292eea6c312c42784893897a141444988ed11394d7e2ec930ca6bb16ac2e986ad0c094d6e1138340a41b01dc90653598d62181296cc07525b14d5e254851e91ef0e6403a84d5079d22de344858511a223dc45b534580aa178c3ad9344a4ab153c92a535582b64d4e1bb8176919723dc46548d391c6234a99cc2150b6210bc99c5351895e13c2987c5bf261d238640b86ff10822382987c4b1261d20de484883706550fce2f583f2a61b0614986534f8162046a9a6c5dd077d4d2e2cc869ca6930b9c9885347807a020a1e6c3990bd610041e65345a54a1b64994c73b2652205a9a1c4b309e90ee61cb83b8904f162434e480f904e203a9a0c03b01054cfe17381bca6630e5c0239330a67b134c09d533b85ae12cc39152a5830a4a9299cc6270ca14cde0b38176a5b317ac1cc92d8a66b15d425684f4a5b30ff496c533387220bc4970931125fb4bf4430533188a20eda227c44f0886147a1f9c5bf07e54cbe0b3804301694cb639e85a2a6571aec98f53299082239a993c8f7116e1612992c18500aa4a962f192a4a64718ac33b43f387e61892990c38f005a0eaa98fc62b0d394c7635d85e70d394c6e25c813ca61f0e5c98753198fb61fe298bc2070681)) (q (ReplayFast.packedGroup 6 0x52ee17489aea973164433d54b78b761b1c2078624a6ff0fdc9bf4dc787aa371aa5ac155296715dc0bc54b18b7a1dcc3124e0181be38029ebc42f07ca0ea274fce1f27ae3a7aa57c15927ad233e4678859075152b696b8e6aa9031544a4054ab80aa4bbaa54d4a90492090c75654a98a3a144c28785191c1e091491e40d182b20342a53c35f06f95296a52842d085237baa52cdf5085e3bc2a51d1f104d14e669cc88a082df04bc0b7489d8a822272a50c0a302c5195632a86610b45527e29391cf0f2d52762a4879d24021c04a48549b8f1a18c428f54998a52501aa4bc2d928e95256102826ea9270e5c1cd8452a923197c32985a2a91f1c2438c85a2a91b153c9f692530acd522e2c985870e455226332845aa7db0d9c9f654878fee15aaa42c16b109a115aa41c5c9109a0ee4056816aa90305cc111c7f70acd0876111831f043951fe1a8809d02c53ebe8ac8faf07b245b2991c6bd264551f62a1947b8e1e1e723eec77f0fb951e69df851ea8ef152490054758b9606ba212c503084a127aa39c37328e31d0c138c55d0f6509b6138832f04d9227e292920f113d51be3328452a8db1a4ca3347dd8fba1e5a60dd46d187a0c1460d546d86160bf4645546b8f9a1412a34c55b28cf0dcc3da54658326086aa31c527109d50dea1b88fea8c30db42ab87a8a8bf1574931545d812a08629e5c5c3279619da97dc59325f5516e2988796a8b31e0439982a112221e9aa2bc6e109255156039921aa8a71b8c9ed545191d622d29fcc76327f21e9a958d2b10f55488e05f9222a89f513412948338f7e20cc179544d8ffe2092a25c1b103dd51262e585c70f414fb62a793eca88f07ec13c821ea88b192ca21c5310f315106298889ea877206c416943aa87f0ca410682bea87b187c0fb543b843e0ca416054398e221e72a1bc889094150d60028584a867198c32b85a2a8630d84a08c553282150be1b087a6a85b24149fe542b869e1bf43ca48f190f623c2a14c6850f51509e2e283b88fbb1f7448154258aae4fba9f5c52d0ec64fac3ca5423a36a1e5aa10c53b0f394f969f28430a83f06c417a541d85ee506e41a87faa83314eca065417920e1ea2a0ac7f51119504e3e688f2a8231cc43d3540f83420b72a06c66724014fee39993ef0dea4fea8d2c36d234a1e9aa05c5f50791502639987371b2d501e0828160a80b46bc4275403866a08caa00c32f04654ffe29686f50f2913fe27f8436a7fb1bd445a53fb8ec64fe63e3890ca7ef222424e53f5894e147a9f9c7370f4d4fc609882f6a7df0d9c9f6c7330f4d0ac61588836a7cf4f9c2194165869614ac051810b02c94fae3e388fea7d34f7c0a553e790f21fc244ac895121d4f964368902a7c723fc3e38768a7c3108428f53df8fb61f8a939c4b30cf9426e03a92269f030284062827702e649cc7b7c7d90ff9014e0298f8100c601847b74f8180a63e0402f8f7280a7014c02a805721354e262dc8030880310049c453dd8bca06ea9edc0f7055948d63ab8608828301b491a8140a7b301b409c53d784ce0342981c46926054f562ad87b2a7a701c49bf50178936405a9e8c5cd080622ea9e7c82b05814f36157819ca7971664391413382661eea9a5c59326954c0e1d49303253d132e2e684caa423134490853c986824f1e36f82aca78b011c1da500387e2400a9e1c5ad00614f062e6804d07754efe0469256a77b16b42e986ad273200c2265c04d0771131626584c50a3d4eee1f788baa6d3174c3559368a77315dc23d53b78b7e101445d484d8096213245dc047117520e643c8838a5df177c97753b1856e4ec29dac07524614ece2dc83a887f317ac1fc53b18b6e06729d7c06d018d0fe61fc8726a6e74dcc04153ad8d6a0f6c30253ab87aa408a9d4c05b0d424c329d3c4b90aee13ca9b4d369077d4e961d491f30c0900c6018821125054e8e01b82b503394e8602f82e7267d4e7e268938ca73b222441d539b80720f5c0ce923b25914e6640288c10c094e5e42d87c303394df603185e525dd4d9e0b38178a6bf01949a05357807e020a999c5b9250647d41d5530b865e08d21e6c06b07994c2600c811ea5fb0974065445d90660bda22bc4570a16117297ad27d25cb006409e50698bca018c1229068a4fb1794031869f261606ea86fc5f3243943769af9018a1b7175c97950d7a50a0efa256c4ad26ad42562fb93669fbb1c042d14059a04e01640eb8fdca043089c317927ca03f159c3e888a89fbb43cc7ee83d3203e435c20590f500ba175c1df9285117e408435a9094a03f435c879901f01ba4372103c2070b45435e0e88058a12b437c86d85d7077e425494290d6a5c3092434444b5896a0eea96fc5d70b564bd296dc5910ce54b4e319927d81160822910c5ef244148de2b0817aa1df10a493d50ed8ac205e2875c12d194543a629d87a0a1cf15840be50e58b8a19ca871c5f12421436602f9308a1ab16ac9be40599fba0f4c02c840103d2436481390e1204643c202cc05921e9408e02d923680b3409c8798fdd00b20ffc8118fdd07a643cc2ec90e1268a1ad440a869f10c222fc94f90d4a1af22fc99c50d588164ce487450958d6a4382811c0dd21a901667ee83d303ca408c02c90d721ca182c1ff90eea04b059c08e4059a04e408c7ee90d903ca439c02c83d326122054430929f07fe43c2811c13b2131) (ReplayFast.packedGroup 6 0x36fc6f192a91c463b526f1ced500e2388a028c5eb265500a60128e91004e00a40288def261e378a028cf4101a23a44015802d23ea014474751f59e82034474fc15502b23822748c0d11e8236fca838e911b7e3b5474f8e2323ab01bc9544e9f86760cc413580cd1c453a466df8ed51e8200942dd862b0d763a443398675089608bc74f8f410896179c35d862b0d3a08ec8ea82671c47039471151d59e82112c211805701ca3a8ca8d93dd23aa4eca74fc0e521e53a467a08dbf01a205540ac80b50ce202ca715c0172541385e7a0815502b202d40598423041608bc74585b91c0b0ea48fa9282880b1014a6440d19daa00940688e2b03aa385c0a48007297a010c7024e1781b2385a715c007255252f2068ce2b000e52f47a080250b763a4400380d101b2383a721c51306621ed2715ce43000e52f47a080250b763a7c7158e918c561aec2f38e910c560034007850f2a2a1a62715c1b1000e034406c8e1f20d238aa74fc007297a011c1e98e9f1d9b3b341ec83e31e153b3677683dd1de13a7e363844b08f93a4633980af0ce9390e72180249c9316e49d14e43800e4c4a012c07b1e8236fc01283d32662390c1ef83e529b63bb486b80070086531a012c0251c8736fc7638e43000e03649548e269c873d0407295071e45014622892aa804b01440128dbf1c863a44724920b1d220e641de94f9008e53647784e499b7e009472183991d3e53e402380431c913a7e6df802500a2390c7488f4102ae056490c92431d3e43cc7938ec31d4616b47665219a3e23aec06c8e1a9d3f17149dd4e919e82546c00392aa9c8701440128dbf1e823a4400380712a0e390a748ce9f00a20094748920ba432482c8f88e22a4173d0419d8331241548667a0833b06623b0c905d4a32a213a4674f85ab00a236fc03d8e911d86435c02281f0a1af541c7a04e91a3e203647078e911d9b01544764e9f80a2009474f807706760cc48f8826f24153a7e03b94af26fe390e7618e2381b2388a702ce4301b23812748c51d0a26143c28c94e69c9339240a194ac80a3014400380e501b64862028c0511b7e3a447a0815502b2039405994c323ea53fa748d2ab1b7d01466df8f4101ca4e62012cdbf1d223b340288025005a0394a8e8f4080a33d040aa815900a2039405a950701663a7c105822f10b6435c8794e9f8846544ca8d4e09845e02ca028cf41000e010c704951908460144429951301ca546a704c0450086001c1058051100a228406c94d480a301440ab885f01b23a7c2eb83c1097247c409c8e050286382274fd1f11c3d01460ac805700aa014474f551982aa02e2a85c10903393b367668ebea9ff108c22584511d8649ec75d54c39e82082c11788a11d154e660aa81592a313b3602b8f4102aa0564a8c8f4102aa056476680b52a0e02cc21184511d86082c1178ebb24f63a2c42d90d78f862282766c5d702aa01147459399008e3aeca6185d708460ea486b88509d2336fc03d8f411d223afc76680572a160094a7f550b9d9a05540ac80b52a0e02cc2288ec3082a19a4a8554ff8bae3d040aa804529863a2c9b48ec308964e6605c820b1142435c4014e919e821474289850f0a3203640728e91273248f479395172a0d4e662eb8f4102aa1ab4a7f951b255602e40128047008a082c74785ad273153fe2eb805725e64d72748cf4102aa3c54785844b2a0e53fc05c8025008a3bb41058e9126ba48ec450551da556546e22584511de15466012802d00563aec7458451045e02eaa8bc00723e1402634f928520124c42a8ad25b0a260cc43d955138b560ea21f7c3ef299154361f7950caa2318ac2f886bd0d39543e9078796aa1b111c91c425b8d7e096aa84c15502b25422a85c6ab1a11096e2f9825b263d3bd677a8f22aa1308b4059550788964aaa77acef51e1d541636485bb0ced4b8e0aa92e2aa0717bc34e5501807a046aa6bc5c929ad53fe0238449255553f619d815502b202d405c8045046553ee1ec83bea9f3055c0ac818d00ee008aa7bc51d02aa143c0ac80b90166011c22954f58aae05caa79c5a70c0953c67618f2725de3a8aa77c53506aa1e5aa59d1a906f9377e71383db1c3d36d629a87969b6736d46d980d301ae372a6d9cdb301b637d26dacdb51bbe03847114e0182aa05da6f5c557284a468c9374dbf9bd636fca598e011b6552ce6f58dbf02aa038c06f94b31b9537ae6df94bd00ca52d46f58ddf01c6388a6f5c0d501ba37d26dfd4bd1bd636fc70980d7296a3b0aa60c0c5178d36fe03294c11b7d53a601c85b929de4e22a5ec15502f215dca7444078b8a010420394bca9df47d41d454ed87b60f8477654eb87ea4f4a98ec62b263953a6a748ed523e253ac06e8ddea9d753a40718ed49deb0f5477a40d186760cc406854e99bea3b5406a91f11c45539e8f8923ca9cb05540bd54e39d460f8c74d54e18e021e72a6bc40329ad034613580d09bdf009c0168deea9bf05540bc5215a42a19d2a6ec6a10375525e0249496a9b7536c1f283e71de1536e6e583e11b8553669bf8eeca647171499154d7895e0ecaa6ad1f11c19531e72494c7028639aaa69c5990cf5534603188eca647111c99154cf80ae0f02a66c62b252d532e1c58176a9931714a5e54c782ae53162688138a98716ac2d68ebb009a3a2aa60c15501c252cc76154bf8b8a100ca5ec447076d))) (q (q (ReplayFast.packedGroup 6 0x50945b955478fb609fcaa3555983225492911d461244653d2aabc7972aab477475d5553865a0b6aaa8c78d04060d02aa7c1ad0e260b72176d1a7103e0bb441b5425a84a2ea2a83c5572a0d51763bf881b0f7e501c14f945d1a91553632181fb0435552e4118254aa930314603552181625482aa3c84506fd517616d8547032651740b551cda39a1ff2aa2c61f052e06840f7554386d205caaa0c157054e46e2a9fc32905f14fae37a93eaaa7b07bc03481f6a9ab03141b494d4aa7720743f852b5a56a001c3a9547982d202c4a3c55398e3a0b7a089c10f0226008aa9bd1a902d91fb63f6837eaa6b46a41bf553386be0c3ca598f00aa6318ac119552f853a40ea413c587104d4d3e3398043269d54b619a833b040d54ae0978cb4aa530aa43734ae38fce212a570cae115c6168aa93c45b08061162a92c2a700450bb612782ed02d9548e37a8762aa43151c0b5551f8fca0542a8ec7cb1095546e20e841f0411081e8ec8207068154663748792aa2b187436a521386e6484aa88c2a90681541e0628172a9ff162c2c38750a87f50fc17054fb818a2fb2a7cc047077553ce225847ea9e3035c7f354ed875e114a164c23305920d02a73c11702d5538e34b85a2a49309ec92454078c96501aa6dc16708b553663e6837ca9ab15540b954cba34e53261af8172a98f1f6c75354c3816208d2a57c0c5295b04b40b654a9832607baa51c3492882236c48283250f9a0dfaa50c1350aaa05c246bc64108d2235ca2d549f8a2a114aa44c117016205aaa2dc64128b552160d481f6a8ff14d4a3f548385224f1c3675445913214d48ee947ea87f0cd411b542b859e08daa14c78d0c5e0d02a03c0a1043d500e0c9829f05b94fce0d081f6a7bb0a340d681ff04654f1e34686910b454eee2a394849f030da47c0530388da4c0a86dc3d521b549563c092549c1b0f6c70644fb8bb253ca212c4fb08494ece1a4949ea75b0d2ca1f536987b64da29cdc5b927354eae2eb93aca1bb0f8486e52df87ae4b7a86bc5c921ad3c8e1b594289deb0a347914e138b52384a707c5b71c1d00a60148ef4a747015ca7d416f8aaa05ba9ccc545291146962ab91a4a71f0d34a03533380724cca986c05b261912261ca84888c531e1431442a583120a9220dc39308354a8e14492a2a6e30d4495052438aae490a905c36724153aee1aa8ebaa6df00e49d9533b80c64f72996c52d2855405e01b9016a12b0d4ca22500389a64252748c04b200504fe1cc813e914b01844524e4f8b8e3a42168c2d11c9d12d62e484b4a65715243ce51e580ee4792962c04d25894c4e1b8926326de1eca951c3730d2e07048f452a18a6652828fec529069a159c8fe9498a4a748e49988230822b04540b5524386da1e9a90cc52d020e0d540b0520b8aa64fca8fac34504fe0de286bc3b30a8e520a811c52f28fd3a9e2998ea69e4f3c8c2d1878b055246e2791c1c10d2247a278ac54d0a52159a787c30f0701130626081709e1705cc7b780ec9e03155409781709df7159c92987a69de31c443cd4eed866a06841194ec7a806503a75fc34927fd3aee29a81628fab11a407544ff8a66027c07587d30faa469c43a84ff02e53ab6338925c9d4f027c0b14ea386e61a4c3d84e9f8e824cb274dc32906b60de4172c2e5049d3a46022822f035d1136220844d0a3d3a3e2e194cc9d170dcc0664e4f81ee4f1a713c055267512d602584b49c47019c9224e1f899e1d3a70dc62b1c2f17c434c4e138baa1d643034e0f85760672706c06326d1382642995129c0b4c1c9124def83b20b7a6efd3710375373e17381bc8663111c33940d18b723812012cdef004a01ac1ff8e08804b37bc06880251c1100a6a768f0b07ae3bc2012d4b5004a0344032802906623c2c06e8e1e8663019471980d1004a52d4014806900ce013c7068f4102aa05641988dbf01ba4cc405980b51d3e3bc4105842321e616ac702433187223d041eb83db1de23a8c73985c5251a4cc40c29345096237d4408938f1c9d00a61988069067601941348ebf1d86384c1ed80c517b10096a5a80291e1e00946e78ec701a23c8c70480651c1e03746ef4e09a68252f2068c02907a603446f7840b082238347048ec71e1e3c8c70791f101ba389a707c06900ca3a9c8118e269c1b001c01d94bc9c1338347a0815502b238247474e0d9d1e0f4c7a0833b02aa144c198851902b202cc05a820b0846197470b8e0d009e01a403280671c1e09a4a8184d700b216b47028eed1d36408c70d4e0d82aa056405a84230166082c71185ab1c0a47c47064e23a3e2388a702c0391c09385e7458ebb0072385a463c063118d03460128ddb01a23a3e04094bc81a33d0401d80d09cd71794031869f254606ea707ce6b1e8205540ac80b3045e383a735c51d0a26143c28c8ead1df63c9c78a93ab2479383e7068e231bc6200c34f92ef29e203747074e239de2037470d4e0da1e603747064def804a376a6f1c0390b724a0a068c15502b202cc028c669016900a60128ddb066205540f594ca804b3d04014802507a652d476693311b7d00966df802500e24aa2012cf4107320344a7c802506760cc4134805100520f4c01293b507320344a7c8ed529520cc419d826900520f4c7a093311bc6538c09f8f2f07c639ac78082f11785378e7a080d12a0d00a6068802921ae36fa014c0291e3a) (ReplayFast.packedGroup 6 0x190c6b95095818a0da40fd82770f961ff44118253212a36ac3428da2a12b0da43e580c503f609dc3bf83532b3a04b417283872b6135366058c0d180e0d4c321879311f2469c69bd58317913466af78b5a81cf581c07342218ffe0caa073cd190c720864073822105360e2c196835905ba0b7c0c981011a6e07ec3e587f91036086c1a98d769a6f302c6068bc92b8a155c096926f0c3e1dec3fc87fb0ffe1ca440d87e5121e1eac84a814d0cfe2f9403f86d508ea2f72110cd190c720864073827304ee0e2c6058c0d065a0d641a995f90aae0b7416f8bc90c3e1dec0c98101025a49bc39487f90ff6206c3f28835029a01ec06f81f5044206c4a9f4d1982f2039c10c8d4d1a6e07ec1b480c505360e2c19692b90f961fe43fe91af0fb2208c129867f0d9e1b4c30f862108be03b403f8d191a22345c8f5c35327fd34de0738c0d0aae0db414d838b1a6e57e284ac0a10c9608726a6c27304ee0e2c60683592bf2155c69bcbc90c3e1dec93786cf0e521ffc33f890f0f550866aeb8b9081cf581c0bc8bed2bae086431c909503f609dc1b486e9018a039c04a80a129ce0a6c3e587f90ffa46bc411824f036234dc2a3816b292e07bc30f862109e934de69b8d4d0a5a0d4c3cc40e7818a07ec13b836923d636aca83829b0ff21ff440d87d910460874073824f032606c4ac251eb86a6087c40c881d234e24040b984f70f31140e1d0849d0a0610c28d1c1ef03ee01a490e509597da0da4aeb8bad2aee1fe48d78bab043218e437491a30e2a572c5cd4219ac0e086212ad51b0681086614d8bed018a086412a81fb23d605e41b480952bae4eec3e587fd1046093c12981b10cfe1b4c22f90950fb255b407694972b094256062836903f61f2c3fe8823049e06c43748353212a55842a387d302d6525c0f6807b01d94eee06281fb06d2187c36787cb0cfe513a12ad1eb17da0da4aeb8bad2346575cabb87ff121e1ff441180c50536155c5b9861f0d9e19fc3d58255019a0ba481751ebac122fb210cc29b04311f2ea838d7884332fb4ad5838b065a1f2c1b493bb198655fc6d58da7043204b43fd8733060e0c748f553bbabae0da48d183530433575c374960d06d2468c0fd827702f20314ab087d3103203ac10c845f03261b5c16d862102ce4eeab06c369234607ec13b90951986369c06283071fc64ad48175095a12a582e6a78c971bd6352a3e5c3692bae5824b0581fb0c3e1b5c367845f0cfe53ec3e5560b86d22eb406295070ffa1f64075845f2bd55826aeb82771721581e14d95aaac0b3dbc073486d90da10dab01c90f0ffe3c02b00c907248557fea9d821eab5f0da41b8877f06a607ec40f9263103219fcaa6825303262084ad782dcabfb0d841bf41b5836a06cca1a55fb80da04daafcc3712b8957de8da837eabeb1c446ba55a78a5e569aaf9cda91b420dac3428252ab4f041c2515407820e569a84ac353212a4b2ca03559986c60dac662481f86d2469c40f817304a6152cacc5561a34e5584a838cc4abe317dc3a65597ab2e36aaaf7cbad104a2e9aaf6c27d04ee2e9aad5c371071550966d595ab1b4d468e5d6957723465092af5c61f0dad0b963fc87fd0f7e208c17255e98fd60dac8d39506aa7b0294116953d0045579e3339476abcb17dc3bd55e38e6a578624384c18aaa1302aefc1ff051208ca3e5c0eb0f96094a9efd3df02a5576e29795da9e170d9478555dd8a5e0d1caedc10702c15766032806904d1575e0be9367852a0c441c581a106220a549b354018cce50041c5535b8f0e1524995947705ae0b349ad816aabab041c8e155d386de0a2c1c555d18b2a166c34c55cf801e008408d55c3ab86303227fc46909fd573604f815eab9714b43c855c986aa3a9aae3c67f28c1547ea8f87faa36f0d548db55c5981a2f24ae1cdeb18111c861b685570e425182ae0d1a702d956fe1eb8fa69d8f0db476355bd86220e2aaddc1431cb956e67c79071028642a2adbd1a72b05555e1aa85352aad55ceab98f8e80a3014411855ad825a56b27e1cf5f1f86038481a4f559ebe3d5406b8f8cab6b1c7416e5567a9f6559aad9c12d060e56c681788d5213d56be14f87beab5b0c1c80755ab8e664692a44c543291156a62f4874cab4f0d548db942d8fea50b2ad2c0c52b4704bc80a559dab3a2f22ad0cbc917fa3034acfc55506da482c09a8720ab3b32fc662882586d256323e5c7cb10494fa61aa93e9236d566e44391c2ab3319fc3da52fb8bde4bec3a6554b818a541c342954b0ff9562e1b7838a9d8f07fc13491e9017e19fcac594f4835b06b47635597ab1a368a9b3c32d065e0b6c9b391caab2b0f4c303559383ee07bc03481c4ab2307dc0f790df80d2437aac7c37702f9563634295072b17468ca3053dd8cc64f72ac4c0ab0461561e09682f6ab0b01ec03f81f10c423462a73c54329cd560e2ab926e885b14c42168796ab030d6c181837ca5374a6c37f557f981652bc66142a7854e0b72abec3490f2955ee388932aaaf31a14a275577aa0e2d6aabac843070155ce7f380d3207555c618f8378aadf1a5c3db556d812a02840b585471a991c4e38981a905c555ae14b81a12ad319a411c4d3f88d234faab3c0cd205d5596066903aaac7031481d5561a34e0314176850102e51fb63f68ea6aabf471c92d555d8cca4972aadc3471d4d537602f94dca84b)) (q (ReplayFast.packedGroup 6 0x2efa8a3cd190c86451c8f696211af147b68f6862b2c790bbe6d28c0706da07ec177959cab63031413e812d05fe56c2b38c2a1025a0bfc3fc87fb0f7e20d4179823d2b6159be0e48230815f068c057564bac960d0220ec41d2a0559b6118862b0b8e19cab35c01b002a031ab21c08f084149fe00c801301950afe1a7882b11f20afcb21927eacd314fc28f8443096d599e37c8d88accb18e411c56638dbe1c7ab0bc3552c2d59860218118815f02bc118565f86e258d2b2ec6e5091e0ab2b11c28b06de588aac2c36d2b0954fe118953f03e1596e24886e6a5630d9c95882f8acb3594c7c78fe701c2449ab29d65301c603947ad5657a0a2449c06c8fb6a7774eec0f65655a24e594e7fd80df1f6d59467db908b02864322b27c4e9010559363c582ab0681592e2cf80210559592600c800b0169591e00c80b4a447469c4839222ac8b507c6ba56438c72064caef42bd85fe0af23eac27d0fa935264128d48a08b09f482247ed868e1fb2b20c70f23a547760b091dd265958fe0c5818d03dd51ee2a0947aa26331b46388c230e662efc635827d0d0a44c2b1ec5870d354bee17f8cc2a41704c49055131a25a4bec8985625ac4a210aa0fc733283d052e069814aac7704bc0a75399872e0e6caf793988cd71514335562d83de58b40fa541f86ce0c04150855724864694a2c890d017e07e441a941f04d158e666283011b5158de1b7828f2c6b0c5c1c5466b8cd63f7638687a08cb3151492e879d0cb219ac7ee55ed850657b460352a18bd6168a3f9c2a10fe64a82accd59917920d9c606563386ca20c48d382f302da06c405f82689abf357c3f7563186b647d2b17c20d106d58b601f9474ac3b5874b0d544b8326512a959c07f0299482e1b387372566482ab15c2ff061a3302b14c9050f2548562e19214ac4f0d7c1bc5625a34e53d2b11c1ff23b6242c3fc9222ac431a148a4561f8b8208e2b0ec7f5120a4742b0dc535271d05861a6852f02160582b0cc35b06f9476e1aa85350fb646bc8ed522386da488ab0bd5c923ba516aa50c3652941476e75d91db0f2d585609a855505ee506c0b856138526562ab08c5bd0e3d583e0738c71104a31aab06c01b001a02d2b00d5831b49538eb0088429bdf37bc17046958d2a538a9b6d5f326da02dab04d2a900e2019420a55f9800e046aafac2df00920b7295ed2bd1ae557ce0088007016d57be00e800f016557962ab836d02e1575e38d85410f4153d61b694f4ab9714fc22d8515096d56ce6b9846d1a0d56be1e9936eab434b5c940558586fa46a4ac140e781ce05f2965c0952b09039e965828f01cd565e3e487fca5974b2c0be5585820205aa965c311259555fe33f80bf04d955e665f8deb1b4955de7b7816caadb16642c88750aa9b1f943fd54658c1a5792965d46502f922f61a982830c8622f49658792a3ab09bc8ea826aaa7f0194954551b96e62eb46f58ba8aa33171c33a5511838209b298bc78d262d5196ac580e6a84b5094661545d8c3612027e1c78b2a213d567aa8fc301a6036c7f240e781ce0c440be544f8db6478c38e53f18e6a4fc2a14c34506fd207e1b4881ea777188c04150958ff6357e3f2814e9a9b23e43cb4d3786d2565a177c0c52a0e46943fc87fd0f7e208c177824e933b34dc606476591f21e52388c2db0b960b7a10cc0750279039e0be817902aa039c99582190f0e0dc48ec95d728ee0e2c06682730e222e440fd95f5018a0da4652812d295e0c1c3fe900f104604ec129855d0ec319fc93147118e121c442e1889d133a4c4c172c55d09dd0866aeb821905ca57b4073817926561c4437494770c721524af7836903f6207c06287cb2b3a1fe43fe87fb025a0c1c40d87d910461f9441a87c704a6093c0d887651b4a053c080816b012a03ac35587608ecb0c1c09681fb0e661d9417b81510bfa0c7403d946503e5207e0628da92be65134a8342e582f20864073932b0e121c44aeb955d17220b9414d838a85cb07ec13b836928ee03143e587f90ffa206c411824f03620e1c06282770c72207cad989f913ee0b9464b481f8c722b9c5728d4b05cb5244050860f2952087210cc0e702f24cac38895c481cf35dc0738d4d1abe08645f68371071609cca7d83530efe07ec1b4881f0ff21efc14f82e4903f0da484a81730a9656ba172c21917da07ec1a981791abe0dc41c5827301ce3534a7d881f10320da43bf878902aa4eec3219095197e0b940669048a8071d6417b53bb85ba0d040c981f90435357e07395d71a32357c6058dab1b464ae613b81fb208b0da406292b89abf039c6a68d5f06d2575c68c81fb04ee0d4c3bf8d730f961fe440d87bf280655326afd5d701ce34641a98c0d180e155c3218bc92b8a568493787f9235e1e5c29684dd17ed35366bb817901ce353410c904503f60d4c1b8838b04e61ba4062881f103223e49dd8643288e1e6404a852d29ce357a9ddc371071609cc0fd80c5103e22141b48353212a1fe43fe945d1046040408b82531b0e19fc2969263238615746c8509586d252bc65f504586a6301c321904506ca2f22822d51911f2469ca7d816d025a2f226a6d5d701ce34643748d4d04ee07ec1b480c5212a41146d58da3257355e4a835045abae05e40aa8d1906a61dfc062836903f609dc3e5959d0ff204b417287bf053e41142e194290ce9411685988d5208a) (q (ReplayFast.packedGroup 6 0x129e39f87452865128e3a28654863f134c3aa42f9847a0bca04cc5f52515025e04b809902f90bbe01f92808587118c07742bdab061ccc120c7fb020720d415e409982f20264073912b020607161b2836d1989040e04c8ca51af2560c3fd883502060af20dac1fb06961efa0d9c6f70f25064e33494c281330a6c0739637062e187c04c955d0a924caca3b8667036605aca4b81f703de00f486f8069032506ce30f8e4f2be607dc0f7803b21be064e04184110da9026614d83172c6e5664073809918e236ac6068cc50efe0d3c0629671295d02660da829b062e187cb1a832f2c6e566407380990ef61ca4ac98193036618e43348e4f038a05ac2908543063e1fe43fd882d235e20d462984a304820af615082ff2b0d090666186fd195d07160da829b2c6e187c18b9635065e02643bd9593036619a431c81a303261ca4acc80e70202155c18f87f90ff61ffc3f28835121e1eac33f86d5038a004c08f84e90482308c61c812d256509068d7882d04820b0a0e2c1c503ea0ace208934684831374274824100f607d40d882b3054204b417c42b380fe3222120c241057a0acc0a942bd854220b415e4241996a04bc0a641b3a9861b3c36b847b09c64bda04cc1b505360c5c30f9635065e58dc35280e70dd2026412086390cd20c7c3fc882d110e46bc17785930db61c0c8d181931c9e06cc0b5852118a6128e16184a302123622251c34f0f3106ce0c986e9020220341618019002603d45df8c6f1846311c62e80c7243a031409685310946404c805900f20220e840d9890885df039c14d9637062e187cb1a832f01321c942a182ef1c9e0b16259816a8587129c16282c3069e4bea253c31d0542330ca218c9685df08c40fb81ef015601a4b274241a9861b3c36b8241094d06d6b1b959901ce06d45d68c711b563034662835303f61dfc110d4af054208820dac29b062e58dcacc861f01ce155c18f87ff121e06d43bd87290f5619fc36782ef2b2606bc003803f038a07d2177c5870b8e468a0dac29b2c6e0c5c30f80e701320bbc0da867b0b32164439291a30a8613320dac29b2c6e0c5c30f80990a8e06d4392859323461336727949702d506d62a3861f062e58dc14d81b50daa12cc0b58e4f2b2106d614d9635066606d218fd5992a0e2672177c61f05361b5c3679637062e58d419980e701320c7c266854305dd133614d9637062e187c04c86d701ce129c2c991a3292e51d4022816a894f039c39284e908f50c7e07381b505df1c94120c593099906d62a3815509ba12cc253855f238a05aa04cc5870b96468a04bc24119be05e4a3b932b0dd215243c380e7012e0a54756865b036a026415fc2950b8605541b781ff23b2592c1a086df05a2168c0b581c11c9e47a413485e72a7d026607395992b3a44c4b1580991b4a30346a780c5025a1f2c3fe87fb0fb21f943ea809502d6086e080814e813358acace82a12b32039c04c95c31a9203148229507063e1fe43fe882d0fb20b0496587d4836b05e404b829528ee196c75686392656170c374854901ce58dc18b947b29c256640da821b18e23034ad88cc48437566418b80e7043627244e38bbf1846311c2d1855704fa0314aa584690c2606c48d88f0a84370c5cacc883d0aae0afc13e8685208a541caa5821b063e1fe43ff81b1105a243c3d582e913f227dc65785a30212184ca5482c4857f2f945fb899d05de11a429587f910ea221c271850317b9086e18b9566836b31ac65f960115c2361c15082ff025a1fe43fd8613021220b441a82c328960bca04bc81f012e0dbc147838b05f635e40738d19194a0a841b6812d2b061fec41a82f702071ccc6ba409998d632fc6d0960105420db4399812d2839025e40f94770c724cac374959d2b32039c15f8bad18e22bac5778da5181a58e4141834b03f60a8406294af2ac21fe43fe881910561efc411944704360b043c18785049e026404b8197020606d215fd59d057e2094ae14b5b86da580ca08481fa65658dca3d95990dd2039c40f8bad18e236946068cc51b160a0c1a581fb05420bfc0849561279d207eacc86e9057e207c41e8d3717922d6c5fb899d0696042417f87f9105a0b0269bd0452a0e0c7c0fd87f917362dcc416810917570bfc1604ba780124c2241ec329054241145e442bf81ce31ac65f82a1057d207e0738b6725722efa177cbf717fa2f941b68f010a560424acd87f8857f1e040738ba7180e5524635834b03f60da411094f48483337c0bc80e705de0a541208dab1a6e31bc6618c0b0aae0a841b796371d8e50946d381b1017e1ccc096843b0cfe4ac2120c29501ce09041b796370716207c89582fb03fe20f46d48cc50dee0a840969633057d20f61a781ff1d8e488c0e488f90462516c058960a848347b4ace8241107a0c5cae2827d018a04b481d88d5215120f617f911504fa2fb2120d1ed2b3a0a841a795990efe3694603954929ea46943fc87ff0e661efc4878da128c20c5c12082ff22290bbe07382ef175636ac69b8c6f18160d2c1b7828f2c6e330ca0f8da685df039c177828f2c6e20f4895cc711a3331b46f58c22907b546c40f828301ce190c8959215225e1bdc6d4951b06a60dbcb228ca4903f55e46d042efab3256745f691ed054234643bf95ed06a60bbc32181fb228e0c5c40f883d0dee58a28a3d1ed05fe451a8f6c0e72c1e) (ReplayFast.packedGroup 6 0x586294ec3710f654256096926f05fe425247dc5b911f5233e40782868d53179494e4033885e00cc46786a8a9f314fc22d4cfd88d6119c67e5147a28e0e2a47dc8fb0759534e8799191056e450aa5cc0132bf152be197838aa95304b41b28222a94b14f40b5543f834250faa4cc5350ac647ec45a5319a36e4c640b8520b8542482aa3ad62507010a061409428a8b355f43ad837ca89723acabe544786920a0432194232851510e35b87c9115950ee1b987b0a86f17ac1e4542586da5042488c78103f62444791541f8a9a159aa0ec4e102f1506e99686fd286d505e29995cca7eb0c54aa24e0f806a383a9e7c34d29314dce155965aa6270cec012863904694c2601590f290bb018c42e52f580da4bd23eec3490fb94bee1a5943a86cf0d9ca2c524f8c26493a976c5272a1d4b960ab964c835b16f40d651a58a9e46942b351c589a24712968c2dd109a0b6a965c3530f294af600c811aa573149c2948946a5670d440b150578b7e415a958c7db24314a8e25782de8fab03143ea528b86be3c02919c0c52a85484e7aa80d901aa03747ac51ed86ea0d028e7d32f05b53d4e07280e31ea5471603a83cea363004400380b28fef1fdc2b451ad8bf2168a8d5c36d24a932262288c88a34b505c4535147865a0b72898c019001602da07cc0f9023541160c59044a25f15243d0512b882a0e5c1d885a2a14f01fc0a85057808e0ee2822c18f04654046293852315853d5e1a495fc9e17220c39d4efb8c720092763c06f03e938ae2e192ed0cf536d62d594d09b5716fc1dc4ced8e661cdc6764da99eae3e240718f949b4b153c77d4da38b16534a6d0c54708a536260c5818d03e5330e0c58cc29b0f161ca5c4d73827603fa69dc35f06fd2cee29385290a4a2cea255c4ab27e9330e0c681ec997f52947a04caf8b8a0eca644c5c529f131be19682e096ff10bc5bf47f78fee05c2111c551044605c2635c35f2355302e8d39574980f0d141a4897897ab09dc5ea4bfda34e49ba5eec15523b254941a04b9d8b26161c38e4aeb831606445754b91869257dcabe4aeb8b42163cada48319d7e0d248e748218ad21fdc0b947d586d25202388c5270a4a148c69d46db85be1b6c38895388f5b004497247ab8b3e16543a8424b86d2092a1bdc36106f650423c1c59f0b1a1c8a17ac5410e2e1e7215fc3550fb646bc75d8db5012a599213cc12f212a3c02125d1a7106220dc0b6824b05e50946342855705420d9c3c08279036a07ec48587f910421eac3c1825084c30a840da422182aa2baa04bc17d0faa09cc0bc80970f120dc41c5965f05f60c441108549265651dc17a87b30f6215743158bdd050609f413082bf172109865e48bfd04c21cd460442f582f2088499594770b8615243ea8273012e0dc41c5831105f61e240aa91d90e521b6c6b98d87050609f43d6855d26c6098417a826c84c32efc5e4883d17f908863ea8273012e0dc40bc838b0622597c0aa878904421ecc3d8855d0276369c5ce8bdd050635d46bb90d3180e1bdc8688261172240540ff80d904d2074c7bd42618f7a09849e44c0798461cd46304bdd9b42322465f87351b212e7604b837104421ecc2ae8cae84431f54139809706e205e41c5831105f6597c0aa8789044235cc14182f517224a8c0ff921306821eb43718751071605541a082691a6e07242478c6f17210bd639483710f121ef44ce834104c207fc9318b7316ce1574150882b1739088604b87d504e6597c1b8838b06221ca46ba82fb019a53ec6d2822104fa2efc60586f720ad08866038cbf18d6088411e8363295e0a84a0d82f48443301c6d18cbf18d60d8c3bf834f04411f560be8d891986025c1b887d50f6615745ee4da7825a54aa5eec13b1aea329409690a70e6a35a23eacd8902f2025c1b8838b0622330c3ea8bdd06220dc40aa8789017e53ec21d92a303fe1eb41a082690dc626740e48751091e31bea3c823097bb025c1b8817902aa1e24ab281ff0682267400c801301ee0324a9092bd08fe40d2575c5492abd1f566c48179012e0dc41c583110f1205548ec8cc30faa152499594770db6170c6c387ad0aba2bac9b185e918de53ec5ee4c6f84da09ac10280c9000e0194a3a81f097bb04ec0668ca5025a40323eacd89012e0dc41c58311198635d45ee867d0faa44ba5eeccc31b12025c1b8838b062235d46298bdd225e1bdc6bb4bdd9b12330c04b837107160c4463784db17b909061b282409b4b31bc961855d0e92162434e92629b13039c0be8cc3051e0e246c44d8b860e05426c4d4fb019a35d4824830d18a5361e3c491c72625353e1a491ac9a93172c38f4c6f8db61c7c2c392d08fab1f54b338c6e8fab1bdc3ea4d3786220ab2570d66b15c2168a68cc06526e5330e04b8cc32cbe05f266fc5c7035d330e0be809706e20a3ca388caf819a04eca7d9015025a3292644cc6b197e364415082ff10551c4e18a87129873068cac44be5828a422a5eec4812b66449a004c009000e0322575c5070aba48cc3ce44ff86d2031427f4ae19c56007406349f98cda1c343cd499d8dc60ab241ec2a110570d94b0a481f825a58ca08ac5430156045240cc36b2a0d1f5637a8c5c8f97469c78041b38c8606ca3ccc24d21f10b061a182c08f0b0124118478385e205c2381c22d0539140e72781f6812f563c04b44cd86921e5a251c73f0945))))) (q (q (q (ReplayFast.packedGroup 6 0x18c4518e6525de39f239dcf2107ae3c221fdc4b30e390ede1fd860285df01841f7805d07a6077c0e585110a2e0bbcada84d7076e382c4708f2107a60f5c7368e9d1db2436417384bb0eba15dc409814509da220c725873b09661b6477f48e19e360f5c78143b78a22145c26b803f0672173426583b725d2125425882df035e54844708ee71d06051472c48e186720b7c4708e991cd23b6c72382f1097630840828b2891c356d44708e631d42390475882eb09760ae461048e18eba0ba474b8e7f1c7639c42d482b90db223849884e978eba436440988831d2e12ec754c1451c993a5e1748787028a32ec610873b0de2395a718c245178d38a62e68e909c473bac70ac75d1ea133c61fd8baf181e09d46784e0b9c160f6c1f08eee9c173c341eb8ef29bd322ec11a48e58b4e16a4abc8f2b080e3cfa1fdc6ad1e910fbe0f18f3a85df017403583d326ad06e63c687892b11018602e83d305dd01760f1805d00c206e4788406180ba078c903869f03be3b7c0e58ea903b63b240308e79250a1e2403185e526761aa4977930d0476388c25c92f71e6906e602e81e3240e1a7c0ef8edf03963aa40ed8ec900c239e43c58789037238a402d930d254a174474b8f368373078c0e581db03be017476492070d3e3b7c7548061119239e2030c78d0f12017c9d082e725de17440db88e51e69017690392850d3e077c0ed81cb1c2a017403093450bb20fbc7348e0b07f63a0c1749311037239c412283ff27a639f21fdc78926f639c4031933b0d524bbc11d84b925ee39f21f7c5d90f1a1e2402f93a125ce06ec9778ee31dce08ec93a40618396017490392851cc60fbcada8ea100c20efa1f7c03f00d60ffc041405d8396076c0ef92071c2a0fbc460885300ba17442ec83fb2b6901760e581db03be481c70a869f0f161e2402e8de9268a06ec11d8e231c623a962fa8e9789aa1d52718d2850d3e4bbc0dd823b268a146c3c585110a1a1e2428b8e310eaa17bc46a923c9c6312e41e088d51c41388e0ef8e2311aa3862711d2070d3e4a9446a8e309bd301740e59207250a4e7c75083c10972072c7118e4103be076c9038e1507de2304429803f0f5a0bbc20584111d3a3a9401b901921de544c6f48eab084608bc05b4e1189a2426a1fdc1cb07321e343c5818b2442168c74e85cb1d62405c72084d11c4501761fd937b07f6072c0ed81df240e385434f805d1d2e235419e878b06661e2413585ef063d01760e581df07f600040ed92071c2a0fbc4608853067a0ccca75826b0bde488474e95130bde488474e8ea100ba3844033878d0f161e240c592a901921a646f4801d278e10bc2e38eaaa9d73a8402e80cd1c210fee0e581db03be481c70a869f07f6232474b8ea100ba384274bd34500c63882716cedb00c63a621fdc8c91c5a072c0ed81df240e385434f803f07f64d1471882e91c310fee70880dd1d4a0fec9404e2d8666072c0ef800103b6481c70a869f0f1a0cf43c48e9704d253acacd9345048a5624716559b8f1a1e2470882492b123abaa75c1b9178238441fd80dd1d493a5e1cc83330396077c0ed92071c2a0fbc46088530d3e1e3419e878b03163a5c0dc88d504d617c49e994eb0b460fec74e85c71d4a43bc75555898be21a8a74bc23b11a9385634f8e971d7243647328e151da60ba49888ec1273f0ffc9cf4e158d3e3ae486c8e650d3e1e249bd84d31d824cec11d92f71d9e231c97a8e14a40f077c0ed81cb03c61e1c42888bf2b123b2474b8eb90bb2407476885cb2b363b4c974876b1d7a481c2d58495075612cc01b8e44ab37176480e8ed10eba181c2d592e91d7956663558ec10be23b3aac4c1e30396077c45f83ef1e7549d62f786a2a4431e343c5818b072e17342d148e584761a8a1f7c03f0f1a146c3c5833f0a2214340c59221073249d42e680990b4617442f8959d11ca40741f7875d25d23d2a1f7c60924a21ad479e83ef1e5149d63c6878924ea3a6476c85d926ba4ce477186a51c2d49d61cc878d0a361e2c19f85110a1a062c93a80990b4617442f895891dfa3c0c3ae9250ab1316ac9ae86070eba3d1a93ac5c70b964dac2ec8eab1d621ac493a536b91ca407479f52218f1a1e24ac495992b6a56c411d8eeb24423a74acd93390bde4daa910cf212676205443086a909723c2403187890b564ce4a9f88e30d4a1d5c9108f50ab6356d43c495b31db256c499c55b58bae176475055b38f1a1e24ad985ef0d361a9499c8f08ab673d443c4875d0c1256c635280ceab373a8474e8eb30eba54faaccc03f0f1a1e2c0c583970b9a168c2e885ef2b323a6475988e50eba3aac30484070d6a3a92accd59900c6566cacecee725d2384c772559b91ca407420592e9076e3cfc7a5844712121ad479555999db64074acc5589ab123b6c7508f170bbe4d7480e8eef2b334ba478c55899e92175c356935d0c0a16a478490692b11564677084071db956269748eb0ab0f3c4477b83d91ba155e62d585a91dfd55d62f2930d0d42378aab3c0631bbd55862c58492aa97084c941554980221082aa2c3132c25550e232864125d954fe2d583d725910b3e16793daaa731764303552b80c212ec1e14ddf8bb2377a125c35f06860a841bc824b108554960838d5f2bb5546e3429254aa0f11bc0629506aa1f0d4c32192ecaa0f15442938820a9f714eca1c4305860a) (ReplayFast.packedGroup 6 0xf7c47188bf203a3d1435580e109f637f42288f3e91c74a1494f43ef8db630941de922100ba17f40fa8eeb0bf63d441ef80570f12238c48485a70b521a946dd80cf1e7e0a24a4b83ee984b01746ee46dba44217341cb805d0bfa07d4775878d0a360cfc288850d03161b6c6de8dc9013217c46ec8dd505d2374c02e83391c520fc46db84cb095e375c6f782b9258a0a5c61246db9e423bac02e85fd03ea1b6c2e683970f1a146c19f85110a1a062c04c8eb71ea2015403f89089b8312bc78c46dba4421a946dd86db1d423c4c02a85a70d4e3c5c2f78f1b11c60f4c26584b10292393236dd2210be21b6c71488838292395236dc6a71c520fbe0a48e52876f1e1c3ab87591dca12bc5ce42298f125742029c05d0f161e241db81dd00a6370474c8edf1cd217641148ee707de1b6c76c8883178206f476d48838b561e2c3c493390c0e1a943ab8dbb11b2220c7704bc18bb201545e046db80ba37040ee8edf07de176402a878d0a360cfc288850d03160e5c2e680991db61b6c5e0d009117d1b6e91085ef1dc614440c583970a1a1e3428d833f0b9a026476d804d00ba37040ee8edf07de17643c5878717823b9436d81a104563524770875725f12f062ec85a91c1a181476e86a7297e3b8236dd2c50f0e0ce4a4b876b095e1b6a1f7c3e507be3b6476d85f5244108a602e80531b823a6473483b703ba3b7c19c92e70d3e22fc11483ef07a60f941ef8ed91db638a496292a309950fbe7098ee5292e050c7234229876e07740298edf1d3239a4973869f117e204442985d900ba370414b822b04523b846f680271db20fbc1e983df09963b6c2578bc11dca3b8c3ac88e487df169c74c8e6925ce1a7c45f87290bb20fbc3028bc111071a9c7714027804e169c9eb4053876e077402988831ba23942705c4af0e3937461db8053110637447188e0b1b761d742ea8883264a1a7c45f88e51c59382e3ae88830d4a385c30483d307ca3c2426581471c15385e45f869f264a38c26e8c053076e220c75b8e171ba2015448483e7028e39f43628e749c2f37446dd8e170b4e38b60a38e7a9c2f1d742ea8603117e1a7c70b93251c5a3aba70bce3100aa238a6e8c75d0baa1a946dd8dd11d56398c75785a71c5a181c45f9285114a385a716c3df1c2f2f047504dd18d4a36ec3ae85d500aa4a9434f88bf028e39f473d92f907be2f047384dbb8f1a1e1c7164bc18f1a1e2470b488383ba01746e88dbd1b761d744418e651ba637542f88dc9178222ba732d2e70d3e22fc02f875d0bb20174484860307a616ac2d48dc51bae12bc2654dd38f1a1e1c35286a71ba638b6115951891074b9c34f88bf0bb201743c6878b0f12062c9108dc50b5654fc3018dc90d4a0e642d185c71ba61a9c34c8dd480a70edc0ee805d0f161e2402988831bb206f62fa81bc910738c444185f51c59220e02a83990f1a1e2c3c4818b2442168c2d285cb110639440de8e831e961d7c6e74e51828e39e2441c78b0f12220c0de8f3691071e2c3c483e51e0606f6267875480a70edc0ee805d110648840299587037a39161ef83e51ddd06f602e8bc11b91014e029878b0f1239147288dd11b7a37646e282e70e9a16ac3ab81bc9ca3051c722c78b0f1239e47418e711cda56d43aa874d09721d5c1e092f12a7d220e02e88831b7a38c60a38e629107017444185ef1bb238b60a38e829107017402983b703ba17ec44182e71d0d382e0a484b11c75220e2e881dd00ba4cfc40a8861110612e47058e71028e3722705c05d07820f4c5e083df1cf2561c0a284cb096239425e0c3d300ba37446dd83d7028a37146db84b10995220e2e8933f0d3e22fc2c381dd00ba1e343c387890e9e1d5c7908e8711060a241488675028e37446ea8dd311cb169c353860291071e243a787570ba24cfc34f88bf03ba017474388830d4a23940a38dd12a7e0f6c3018dc51b9a169c02694bf1ba5239602e8609028e3742441c88307a6182a441c8e51106051c6ea48838f122f044418c8e97831a1465348e59782220e79d83df1bb90ede02e85110a2e07d417783b70ba2184c30785e70bd6135c7a88053110623946f4c33d066609ac3c48ec11d423c5c174824511c1239619e833304d61e244728e631d5e0bac25d88e1197a1a1465b48e58f124a94174881510c254ac73e88e1048a3992470cbcd178e1cc45e84883867a0ccc1358eb91d3239a476d8ee305e212ec71848139e421cee78483d91bb90ede0c5805d03ea1704177878d0f16144428b92210b460e6426b873b0ee6188c1db888311c23c8440983d91cda3b6477f84bb1171204e6e08dbb05d212ec4fa473b8a22145c1cc84d710260edc441873b11c3376478d83d91e051cee3c4873b05d20bc473448839b7a3a841ec8e9c90270e641e983ef1d6e144428b839909ae1e247a882e90e77283c4fa873114050fbe74c8e691db622bc77343b78a22145c1cc84d70f12277c5238a5d0e6e3b9c75982e71d050bbe3c5878900c317a43b7874c80bb072c0ed81df00ba0fbc03082ef07a600fc19c937b0e76173491084cb25d212c416f81af076e3b6c7548e70876f4dec39d84b125d20f4c19e83db11ca0edc40995911dba18e46f448138ebe395c0a28e7e876f17bc1db8eb91c8a051473243b7ab6a204c34f88bf076d204e44188131cc6051472048839d323b8c71692ee9027)) (q (ReplayFast.packedGroup 6 0x3bca0d3c5d90c0a1a9402a8789005a544c2348ec51e1a23b427d8f291c363c92079c0530112021c34f88bf1022214c1e885d903b21e343c380f307a60fdc7608eef01be13ec01695131be63c4c21185c7026708bc33d40f3aaf23c241f293210c0e12543ab857709e9021e02a83d100a607840ec808707a60f9c1f283df01120a8c0d381a9062a068418880f31d7a3bbc977823c81e7015409980f3080904ce762934525de04ca202c39700aa389c11d818b297e4f4419592ef06ae184c06f8df286af1e3428d833f0a2214347a28f170d9e026467887591e8d0cae2ec81850f1a146c19f85110a1a3b047688ecb0132184c7698ecf0d9e1b643ac86a711ca189c57991a085470a8c75e81411d890a8e9a292ef02660504777823d8c263bf20a0c129258904ce7948f0d27a63892094c04d067a1012079c5a70b523cfc795950d1e3102263c5878705aa1ddc6a4408787a2014c0a080871e1200b4311408780aa014c0ec83d102823b5c97793451c4e08ec4418089010e3d1471781b91e3223545e08e7e8113015402981d907a2050476b80df117e4bbc9a28e2704763bf470e8df1011203cc9738e6d00da06e493e8eee81e73bf43c6878924ea3c0a043c05500a607641e881411dae220c06f88c110a6232c46195791c4e08f49a285d9267e0d8c0c282fb0efa0e3c01695132642405c24c849701ca09f413d827702664c9c15186d90dde1bcc327808708321eec09480f308b9021e0438437065621f41ab87f502bd04ce02981d907a2050476b8883005a0394460885300aa55e499084992a2604cc06f8e27047a4bbc314863b07a2389c02981d91dae09ec3c386db062e339236dc7871b0104ce02a888301be230442988bf2af2389c11e92ef268a176499f8363030a0bec3c387890eae1d64409838f005a544c99090170df21bd4376827b0f72105c043890f0f4a1b6a043c7e7010e04cc0a74629882e21b43144883aaf21764302827d1c4d204e3c587891e06236477e46db99ee0c4463c46238b561e2c3c382d50b961c946a484950eae0eac8f995388283014c0ec8ed700aa4bbc311814101ca3ca20a0c62307a24884029878b0f0e17bc06f8813028213ec70982751106393c6fb86db1bf9220e3c587871e4a3cfc36dc6b5246a352213ac5cd0f1a1e1c16a81a11e7e37f4228867a82830f4402985d900aa4cfc9a28623244217bc36d8e270476204c97380df0f1222fc94286a909721cd439b80cf02820c540d08311176a09d467a414180a607840ec88b90282220c6f048b99bce220e72786d69027039479646dba44217c40728f0c8c47015497783d1268a4884713823b01be1b6c2f885ef0c46388478d8df325ce02249d78e708c4748841e885d900aa4bbc31188bf01be1b6c2f79285267e389c11d805303b20cf43c486a9019e1af420193d11bfe08d439a8737258a0c5469146dba7a237ea311c05525de488402683d100a6078427d86230bde52fc79e462389f6015497792210db617c431146dba44217eca868f3c89f71ac427d4623a442389c11d87890bf6033c35286bd09f63d0a309c78d067a0ccc3c485f127a609a43514405a7a252fc11a43d180a6078479d42298f161e243a642198f7a4f62029c2191e763094775805d0666077402986130bd218542f38229071631ec645830319a50f063988f508453062c2e083c11026132c1148ea11e3637a425c88b91b8108a61ee804d067a0ce4798930f095e10149db82df046a4b12029c18b0b820f040ee8c251dd6014c3c6878b2442168c7908f0907b20f4411486db0c46277c1748eb68db71e2475b82e9141e280c39883ee84533b4c75986db1106188411490691e8d220e528830713bd1b6e7598ed3067a0ccc30f8623045209ac7a3824513150f463b7878b0f120f421f7d2950d510f46269874a87831e343c583992541086661283ef00ba17f40fa8eeb00a6220c10c805725be0f7c02b85d71d3a0f4478183c10db618221e0c3df00ae175c3c488bf0d3e4a140dd83c1047612e497b8efd118e050470e43d1a64a23d4471421991060fbc02e85fd03ea3bac02982191d3a3bbc02a83d1264a1a7c45f88e307ce0f2c77948e38bb2242436dd2f90d4a36ec77c43d19dde1e2c3c48ea51e0508664418eeb00a616ac1f286db11c6086442988c10c0e54e4ada83d11d6508660298eeb11061b6c47182191b6e1e2c3c481491d4a393210cc5ab005a0f941d4842326421254029878d0f0e012407a811f023606a40d0867b04323c4c0b380271be50866268821891c70f942d585d50c0e230445f88530d3e4c947508eb100ea405c72084d124891b6e1f285ab0f161e1c2e588e30baa181c46088bf10a61a7c9909325092a1c9416c86da91c7172c1f285ab0f1a146c3c5833f0a2214343c3818b11c60e642d180990ba2181c4608853264236dc24a82d90e49238e1f285ab0f161e1c7508f1b2a7223044299321092a238a441ceeb00a61e2c3c387890eae1d743af8f4f1a920b644418db782923962441c4d30e9d0fbe1f78eb68db7052472043ef984a1b6c91085cd1dd6014c3c5878707de17bc2698883095e238e3b5871c910748842e888e311060f7c4638db7203a22fc97a81491c0d36de0a48e5691c70f7c91085d10b9a013407a84b10776132c20188e31e523cac46385a90ebe3894036885c91c7) (q (ReplayFast.packedGroup 6 0xfde1aa87db235e10b475d43d1885610a4aab43b78fb646bc8db849b11690d5e3c4855b238d0cfea6388a8865715cc195433187360e5ca4984550c720254aab432b872e3c147848571238d0b663ba871e85a7161c2c88676854716b43024275991212d40b5423d86a6190c293879683b310aca7441c78b66552a0dec039075506e62338d508357136c9e041a984ba06e202ec78d0f1217c402e4077a43e01da0a0c42b14c104ce3c587892be104a679d87591e9d03ce07983dd07b23bca079cdcd07aa371205ec77909e902267228dc907ae3712043c6270d4e194203bc78d0f1217c4309805d8d8a1a62026c78b0f1206f2013c04d004e0f4c90f8027011201340e6805d1b923c441f383e51e1a0504777402781123c840c5804d030a06a42e585c70bf202f40438c250392071c0e680771d923ae47688ecb1d8a03cc917802681e71e343c486a50d4e1a647674077831601340c281a9035606942e585c700ee17e405e8087184a07243c68789242204cc0ec80f30251076602681cd039230942fc80772422394476f412980ee04a40ec8e2c825304a49ae937f1dc5076601381471cfd009e3af86091182214c04c9017004e051c24a8e3b204a379a099cedd028e39d2079c6a50d621ab434c8f3c817b02f40438c25011201340e48eef1de63b642fc8147245e39b205ec087011201340c585cd030a050478640878316013404385cb030a02240e38ec101ca3092043cc25009a07240e381cd0316021c07980bd0bf2061491085a503b208f435786051182214c0998ed9028e39b211ec0e51d91076603b85f9242102f60798639010e3094044804d0392071c0e68edb1e223b049b588c110a6051c73881491c9a02f47778133805a43ba05ec51b0a1a12c49e084cb017a549a079cc25011201340e4818b01e61734910818503863b6c0a38e710292486c72640f381e6021c612804d0392071c09985c7035606a47708ef91d963cfc9b588c110a6026480b8147092a394c95d8e7a826703cc0438c25011201340e481c70f1a1e1c0c581851db63b0478c8eef0d6a407401690dd118237cc429927b084604cc78941858f1a1e2c1cc91ac81e7022402681cd0f1a1e2c0c58f111e660e642fc8184810f3094044804d0392071c0e6805d0f1a1e2c0c585d12442021c0798f111e660e640c2c5c70b4503ce02681cd038e07240448c250ba2488402e818b010e1e343c585d501e6171c2d183991e4103ce7709199028e061473d4087810e1acc3578ec8810f146c22f850d0c72114c2e8878d0f1603cc2148087290a168c1cc8415146d03ce76c8ef71dde175478181471cda135407940878a36117c286863908a617442bc857d005a10a41d4885510ae214c46688df1182193411e85d50c121d5c0ec8f191e96133c04341d98dea1bdc0ec423d9dbe3c4403b8147242239e20ecc57f0af21e2437f8c4d188630cc3ab872f09b6021c79b875f1dcd061626980f2811301740448ddc828301340e481c70672100c26584af09620b7c0a04089811201340e68f3a811301340e3878d0f16175c1ef8089072e173491092970bee06140d38e150f1a1e1c97c86090d4a076411e92511e520cc479e423d8f1a1e1c76583311d89076635a86ab1d9d069e1ef85d700ae4bca0c2c04d011248842fb878d0f1617341cb929707be175c02b81c9038e3ae47718ee70d5a0edc9c84089809a07240448eea825300b446088532a26108c06f80d91bda1d4c70c40898112015c0268129030a051c73f92df0eae1d747a584d3010d0616026818505b2015c0a481471c76400c72c875d25bd06162e5878b0f0e35243928757092a54fc8f980988253022477f8149028e392c73684b3245503ce3c587890bee1d52044c04d03920f7c2eb805725e60222043c78b0f12021a044c5d7203a3baa043c5f70e9501360268eb680a71e2c3c4877100a5013602e804d1bb9014e2fa84cf0e9501361e88053010e2044429808901e60f44043869f117e01341ef805303b2022476b84fb01be17643c687872af2181435281851c2637f40948f3e830b0f44043869f117e01341ef85d90c0a1a94964875700a6076476b84fb102a037c43086a909721e243a7878d0f0e46646ff8129845e5462044c05303b23b5c02983d1010e205434f88bf009a0f7c04488610d5212e406f84fb07a2014c0ec8129030a1d5c91083bd07a2014c0f08789034209d43a785a90eb217ec9d5919926463cb20c2c141030a4eac2d48dfd1c9e3cfa0c2cf251c9e37da094c3d100a6076496486090b521ad413a81411e5503ce3c5878705aa172c39284951e1202662d583e526410136043869f117e20441e885d900a607840ec82fb0a1a062c04480f3072e01342e69221047a069c0a08403025252fc9e8831505a60c440b5832b01321ac430181850c2617bc78c87591e35061635885d9030a0cf419987870f1209ac3678357048a189c4d08c13163230445e593270e661baca2840998f1a0cf428d833f0a220ccc2868f3f1e26184c04c826b1e7a1b3c8cc86ad048a1d64607423d8b4e16a47688f191e7e037c1f893311bf9069e0d383e70c0a1ad4acc41a78f1a146c19f85110a1a3b147868f2b013217c47968f290eb21ab430140f380a60224043869f117e204442983d103b255e407981a707ce0f9477941a78bb218140d38ebd0d6a) (ReplayFast.packedGroup 6 0x5c2ca921d001e4eec8d148df8b2a163400b88df243a468c0f688e38826189246fc0210b3e0e1469b8340916351dc2a4816b045e0554406838526b52036aa9838a8ddb21b4a3b859b0b1a19dc14a932b02ce1634010859f096622c440686ec90db0a6c99594770cce1524436816b292e165446f961311c618848d148fb82e603144c948e38042003c25993432af6047a46fd32b0a9221b40b5858d0b3e22c246ac66528ed232e08c84b6918f199c3cd477d8a8a1df2461c161282a128245cc30906f91eee1cd83970cd21eea441d1b5294d21b6007801d2aba579c05b4857869254ca42ac545287120ae2a084b6902752c40f9430185420c0439a882a8fef1e1c0aa8549238d1bbe8b0842f1ff5194649689470b3616340078397003a02ec33d89192882192c48191691ffe21ec215856a8bc30d24ac043b7865629f42cd858d001e0e5c00e80bb0cf625f405193711fda3ffc3ed8429076d0e364948a370146256a09ec021001e0e5c09e91c702aa3c143ce85e102360e3472d45e182aa537c2bc84e50ca10e3624d819f95860cac49b413d872e3c2401387870f120ce42ca8021001e167c42a84950936397408f82dd033e0c543a58f51027a1bd4588873115b504f63c4859f0b2a1d2c7a883991e42008400b8ad5097604f20cfc855092a008400783971e12126c72e811f102612e4013833910aa1254010800f072e3c2424d8e5d023e0b743fb85b507323c843c3885707a621b458386ef11063d442f0819f10be1aa4a678eb703a637720cfc3971e12009c74a803903061e1c2cd858d071a214c402932726de067c31e8423041619ec7a148838f1216542cf874c90db1e242ca859f0dea1d343c3878916223d443998a0890af1e1c42b8a570dea294242ac3971e1216d442a87f710da0f4c42b486d872e3c240138e95007222e242ac855072e3c240138e95007216d419c839d096e21b415782dd022e220c1e988b9a72e06f2441c7870ca20e6479083971e120f5c39d81eb1e7521b6436888309b6215c4da48838f12276c4e885950b3e1d2c1e089c490db009c74a83971e1216d41cc8f210f12165401080170b3e21b41e984db037a1d2c4288f51250a229409ec13d1d0d21b63c3885714ae1bdc5284855804e3a543c4885509d21374409885714ba291c4da82b72416277a42bc3991e420e5c00b800f01061cea409c0270672204a42ac02706721fdc4df8813862a0b723fbc0271d2a008400782af0576047c72e47e787360e747a68f4f0a3d1eee2a380b108b51e9623385688efb0e6c1cb946e8eeb28dc525859b0b1a0e6c1ce8a570ce619047a08f430a3d1d4e1a295328dff005c00792ab29791bb6a5782308db7055429e83568d8b0a2c8eb46b3950651044c0464d8c9e1932328ca57065624a2326cafb0c9a29f2327c64f14e6192c4b9464f8c82190c4af464d8c822a9231dc36f252518a61098de28c4711f4240853906ad184e24a83ac8c13157428f4605807223ea2e6c55106ca1fda2e5c61f05221b3a2bfc10707360e5caed815f06a202548ff897c8afb14e4a49432b8656485c2bcc57307320e6c1ce83f70ade15d41ea8f1d1e42147a2b9c3970ade15d47848f05238d15c61ec8fb689f70f94adf449987aa3eb222ec3e307ba455a216c2850701106614a965e880b005c0078082876f22a42b5433186d2541a195c32b06620edc55991dd08310cc619883f78aee15bc2ba8f2f1e62471a1dbc32b14761394549432b866215ac1fb8a6106560e5c45487db235e0edc8db8ebb116a53bc08080950dd218e4ae58a8687ef0cac1fb88a90fb646bc75d842f29dd0fde198856a86570fdc51d84e906550cfe04f93e68657101424c83f706620cac51d83550a6a2acc533845d067e15a2202c405147611d424c83f706620d5429a815b0042003c27484fb0ad6046c55b845d1152511497694990fb625a431c86e91d764e3c04a842c89330fdc198832b147614d48ee841908ba15a495888a8880b0cc4202445d8a9a138c54743f786620fdc202442da87e26fa1fbc39706620cac1fb8a3b02b61044207856b1f4a459c45487db235e3aec45a94ef085a1d7c89c817f0712037c88c442d802e0e5c00e842d01a6037c23a904b22322bd497e86a722d510b60ad800f072e007405a8a77013e3fb2202c39722c10fde198878f0b1a167c1958ae70832039c37b871f02b600840078397020a046483f43d190f210c2195c39706564582198ca3b06aa14d41e883f709f61174198849908590cc629a835507ee13ec22e845f080a0cc227dc4e309d613a456584fb156511761fb84050ae21174559457187ee10142b8835509ca15cc48183831d4d15ce29a884f083115c657384e5157910161fb840506aa14d4a038ad509f7121caed810709ab1fbc444849e880b137c26d8ae7280e2aca1fbc53509aa0fdc20244d58a6a13ec202c8a90ae2101427184d489f7117c2b943d194760f4422f84fb085a0cc429a8571115215ce8d794ef072e1f6c75d80950c72115c5304571880a136c543442d88be13942168a6686632acc536853f066113ee1e88a3b0a6a47741db88a909321354271840508311356a038a9e880b10142b3449988be13ac216940714ed125e1b0837c88bb003c0ad801d08be10b405a839714ce027c1e88fec885b14e4198441981ce2722202c54d151d)))) (q (q (ReplayFast.packedGroup 6 0x57bc22a432b8efa24dc19589430efa05dc12f8a930052166c2c6800f072e00742ba856f016a24b433d8cbf238e027c1cb86ed1bf210a46f849438efa05dc12f8a930052003c00e89370aea15bc05a8943125b0a644964943928e166c2c683970cf6246465f864b014237e48e3493784be15dc549492d802e52f48e3833d004e08c23bec25f152615bc2ba8029002e003c00e87872832471c05d94bd0dff1afc900432b925a0cac53e4425890e041c21288288ddb15dc6fa8df70aea188e2b791c684bf188c12f86ed0a4a24dc50a46ed8cfe1bfc3be91aa8c47188c014836f0dda1df4798856129be1bfc2a7825f0f5619fc561886d136a584c2b48c2523722bd249bc77d0dfe19fc2a783610f5220ae487887b0ad51df612f88de8eeb119c2358a3687f70fec16d4571a2c215c48ba475d880a29b237fc0290f562aaa359ca830d662604588937128ee2532376c25f00521af437f89b528ee1bb237fc45f0f5619fc2b588a7120e52a4a308a0e8c4700a43d5859b0b2a1a8a1abc31706221e0a12fc357084600a43d586a50b3616541cc83970dfe291c12f916122ea462441585d70b56188c87993a5005a3edc0e586a3221608ecab3425f8dfe00a4523835708ea00a435e94770f5619fc2a884050eba149c12f8a568ebb15a4453890704be518452e425f87320e5c12f46ff805227344e4425f80fe3e9412f8fac8c4716ac01c93a486af00a41cd839708be1df41ab8da113910ede062827720190d5e01486690c72117c3be87ab15562a94ae3890b235e149c3cb835312c500a61ab8a932ba22adc01443578052117cae883b7001e0e6c1cb85390afa0d5c22a86392a1200921dbc029152e11a45304029876e1bfcae8800f003a00a436d92030166188a327c35f050100a6014817c895b12b432791970eb64512327c7590ebe4532256d14b23361d748ca43b7aba200a44e286ff0b36163433b84ad076e2a4a256c029246d097e1eb8fb884af166c2c68acb0ced00a601482570dfe57442cd858d095a097c90183b70ced12b6af78623152627a449b819f0ad6250c45487db235e12b419586f525962462311c7890ab615d42cd858d0cea0e6c1cb91c708b619347a044ad92fa408c4a340298c9e57443c4859b0b2a00a42568541240218e43118024876f15dc56740298c9e095c37f95d10b3616542c68399072e19d4af789f5076e2a4c29b84e709ca1dd41ab86250aee00a24fac39b072e53e2327d5d10ab6097e0bc8257aba21bfc3c4859b0b2a16341cd83970db62a4c4f4825f04ae36842a3898b0cea4cac162869c84af574436d8a9313d2095c27a86db152627a40aa87890a86471c2ae84f284af095cae886ff04be1b6c54989e909de15743fb840f8b36163433b8aa50c9e463212bd5d10db62a4c00e859b0dfe1e240aa8371081e0d04104855104ae003c05b858d0cee150c26d816b02020e2ca3b82fb136a159445587e513ea053a207c40f0b361654311c28f0d39103eae883710042167c609425f8b36165434e828f2ba2166c2ca869d02aa0dc437f87890b1a003c1c586230822103c612834104be0c440d781f0984b00842cf8d368dff57443c4859b0b2a00842cf86ff02aa31341b8869d03fe0a2c6124c799cd6200c3144c4daba21bfc4e2c6db02f924c62a885648dff24c41fb95d10b36165434e89c502fe07fc1b987890042167c14586ff184b0d04609cd370715271675689c497830b241c54b19a88615aa580c3250636087a57dc2830d6d03ce0798e708ca3009c11943b7876e1942415c399072e45848ba83d7231112b61cd8397073a12b4255882a81130224ac34af5914e22a448391af28c21acc5884ae7804e0cf4145823293572b6ca6a89aa95ab0a2c31d4acf8b3616341cd83972bde115422b8acb8a8a19d2561c6ed23552af61af8347237d2a3e1a4926894374a2c8d494a693eb04b409789f493d32adc4ef8a1b06e251c454789e9290e528255bc7ab156711bc54b49378a52148c49b4a8788de33f2536c399072e29b47d783d714ef0f7c7cf4a6d87320e5c8a784fb22d9291e1cd83970d821aec6d04a09abb6041c9ef4a03825e088a4fed28b15b51eae3d589df86ee439a4edc3d309e92746933837c939b3ab49cc494392860cac58349c9926227161958aa492d3501445447ab8f560a6c50d47ab92d21eac87349bf8c42020a3d5c3710f121584010859f2cbe56ac69b94df06821eac34985611342166c00e820902f21eec2a88987136b149c2928a7c8f570dc493187b10aba1eaa4c3c565114e469c93788fb06d2261a4d1c109212926864368178931705542a391c692d327a446f955d154a24a629394a892130c4c1c548df88ce2982376c5290a4a24b2162c36f051e0e2c18882c513fa2bd44e6836506020af4567855d16010b16237854b0f06521c93789550506449c22582c4859b21b43fb854b15261bb475682cd11be261c237948724dd237e43686ed1d5a2a4c16688df0fed0b3600b801d018e166c10487f70a9605543c3802113fa268c4b98365018a05cc3fc89092af60b3409b95ad15e924264fe80210b3e0ab44e6834105420dc40da87811601237e237854b116315ac45391a724650b3699581550f0e0b341c283408ddb21b4a3b854902aa1e1c2cd858d0042167c33b82950dda05ac810822f1162237c1568341070a) (ReplayFast.packedGroup 6 0x3c8a0cfd03b0f3244b20a0c36f051647a2018c031139200c40a0808915261eac00787bb0aa2067c12bc8a7234e003c0148017003a032421d8aab1032264a0cfc8df0ad105060078089152626d43dd92b88247153c3d2403181122682010c08902f1003e04481790246022443683970246152490080310896048c0078337004215240b5811f2af60224436825682470504091890310f602245498337202200c422f8930828305040cf8337006216540108017001e151c23a8083058a112c36386cb02d6047caa28313243a07d2162c14100520b1414d86ce858b050430f819e8247166c2c6867b0282067c0448a930f560cdc808803108be00a42a88569114e22a48d387db0d660db423d861d024623ea0cfc0891526050419b803108be276c2b588a9235e067c23a8a9f12c62a941a9944127fe299a0cfc95b14ae29448f58a4082830e640a0898b066e0e6c04482e501122a4c19b901102820e644c5854b0062117c2b488a7120e0e6c1628a9f033e26021cdc3990062022454989e90282262c24084e30abd0e66044839788fe00c219bc33702aa05042a191c701122a4c018847f0f5611ec26d855e871b0db47804337866e51ec1c68256866f00c422f8089066e2a4a1c6c03108be0224549886d066f0cdc4b1435785360c5ca1e43378ad622a48d78aa50a860e6c1cb839d0a4e0d4c96587970dd218e4a6d84b6858b2a5ca878aa484af1fdc2a480891526166c2c682cd0f3a48041628676847b0dac488421586e21ec2019d20f047900c6018859b0b1a0e6c1cb8033159e0cdc6d0419f81122a4c9f68954806700c40cf803301122a4caae87ab12fa2604293838d12ee52344aa419f806600c40448a9307360e5c1ab845508ae49c412b85210a8e151431c8551033e159c45487db235e08542bf8946871b00a430e829b0da90d5e1ab8089152600c4aae839b072e003c00e80b31b4218e40a0898b0a960fdc55243578062003c00e80b307360e5c6d0859b0b1a0cde33a8337073600c41cb8da10b36163433a81411316151c0448a9326560b141664337811258dc166425787360e5c22a825708ad08563cb94ef06a62462019ca3b01122a4c235840507320e5c2b8403181122a4c0198775072e08541c6915b073245bc1ab80330062075c19b4031842a0e341cb915b081e43cc2dc802923160e648b783572212018c2b181e9224209149778811100a00c47fa92dd04da264a2b1c397042a0e348ad839922de00cc19b440f842a0e341cc916f072e456c1ab803303c60cde7d883d9066d0e361ab80330112166c2c6800f0cf619dc30f838d081e06bc44e84f4871b02242cd858d0cee19ec1ab95050c3e00cc436838d042a00940a08021001e0e6c0f5831113b613cc08c854109925942207c59b0b1a19dc2ca83572a0a00cc00b9613243a10140f6438d801e007405d838d1ff50d5e2cd858d06ae158c33b4357842a00cc1cc839722de456c8c183d7066f28dc4ad800f003a02dc95f4215806600a431c83370d9a1d7410a43378c7200a419b86d30c7200cc2ca858d0c9a18943b9879a866f18e414d864d03ba0cdc879421592b628dc3228a4a8067166c2c68399001e0e5c00e83d30ae615f433b8357082a103c87981cb03b602dc37682150b4e45647f98033223d08560148ff72246085436d45a78b4e003c00e80b707321a9c539897301423fbc7f294d11fc11bb60148399072e45bc8c5915b230644246da9120881f166c2c6857d0cee15cc19b840e8db700a41cb915d001e00744af842f016e3fda207c57d0ae6103a19bc00f072e0074a3b918d01761bbc19b8ffa86af166c2c6857d0cee15cc00b800f003a104c05b840f0f3648042a083570b62032c328cffb1f6e034c82845b186de47da2b1c29b0ac500ce2d880328afb0a6c31085628ae7022446f8a928ac700a436a41418a22050422f850d0f0e1e240448a9315562a944b1854f0a4e158c45491af25961ba409e41418f0e14341cb839b0282114c31c878901122a4c5558aa512c6153c1fbc52706a60cae3e2879682831e1c2cd858d001e0e5c00e867b016e0cac77c8f25028237e2195c78706550cde10b895e86572a94530864b12c5097e19e8650811315d42b7808881e70f6c1f38f9c811315dc07992030c7250843c38175002e003c8e38337011200948f892e309ca13aca8495cf0f060b6c0ed8db281e705d44e44089880a28ec1cc83971d9a372c6e38dc28053097c549832b02ea00a41fb825f15260cac29e81550dda471c079878f0b1a0e642cf8397027a3c247908f3107aa15cc508402987ee097c549832b0a7a055437691c7005211e40448a1087ef0fdc37680f30f1e097c549832b0a7a1b6c2c6859f0af2297409e857389ca13ac38e43f781e61bb412f8a93065614f433f85770af20fdc2b9813d0dd215f447c890728c115f61a487932afa18e4214852d0afa28dc2728a668ddb097c2b78a9281e70cac12f8a930efa097c54986ed09c213ac2b78adb14ae097c549832b0a7a05541cc8021002e003c1cb91c7011204e4041812f01e502260148399002e003c1cb86c101060222376c25f15260cac36d86ed0fce28bc5888b0714ae0d8426f8adb2822243c3ff89fc8fcf097c549832b0efb15bc3fb46ed84be15e4549413d827a1f9a195c25f15260cac29c802908ee15f433483970736)) (q (ReplayFast.packedGroup 6 0x9c74a91c509a2161c9a68e911e9e3974709923b1c1d01860398ddd07963a1cadd80531d2212c42c392590e4e112471b80d31c05014e0268f5100163c2403080531bba02f40d48f3b037a0f2c74341bd8baa009c74a85b9007215dc0a18e5d037a1d5c30388c110a620141d48de3033a028410582af11fa380a0dec0271d2a16e427a9343092a3d3c0de91f31c2506a61fc81e71c6e036476b40bd80a6377479880bd01ca3b5a05ecf3100a6377405e8e0300a6377403080271d2a3c242dc8039009a3d4400581cf03ce3adc79d85e303b2108c06d93a51c6e1aac0d48f4883b301347a8800b039e3adc2f181e71e760184784878d0f0e07642148f43045a361c33d91c50b863a1c09490d483b3009c74a85b900721e1c0688cff274a082c35286430cf23d0a05ec0e11e61014e030805300e63cea03ac0271d2a07649a08e0280e701ac00580271d2a4e049a081e51e92380c9de8ed680c33c24005833d0666018479d83e51bba01ac9c093411c064e1c2fc81e51dae09ac06a840480c3009c74a8f090b7200e4005833d0bd64b643bc8e8700a637741f18f31296e079c7a182331dae18a44058859028639742bb80bd092a0eb4211842f1c06059c05c405383d6002a027c04125010136029800b9dd6002c6ee806100e63cec026804f1e4223dc18f404f804e3a542d6802b07be4b244608805009d01360138e9500e63cec2d68061009a3bac0058ddd1ea2175403a921f1e420f7c9648147029222fc7438e5d250a03d498d94ce80eb01cc013800b03e501ce03982ef1ea101ce0078eeb004e3a540058ddd00561e3419c851700e61dcc7a793b110061a7c9928eb7031a493a039c00f1dd6128c030800b004e1e343c5833907f60b7461e8c27139e0ba41758eb71d0e17b48e285a31e4216fc39d40619dd61d5c030845b1ea21d6c1fd8f4e80c31d5c77580270f161e1c3c483391e761d7c7118f4f0e9a513c2c3855e809f152c0ce404d9dd6002c6ee804d00e60c7a026c04f1ea201840268f2080c3013c7a88eb71dd61e343c485e500c2205499d93a104763a1c0368e37049a49d47a440619d6e17940278f511dd6009c74a800b1bba00ac3c5878910b201847a793b110061a7c99d93a11d0e01b42698e370eaa09342f78f4880c31e1c3c4876b289e4c1c22d84951e12026479d404f9d6e013c77580271d2a002c6ee802b254a204440a880510c24ec47a7840f00ea3c84030929e881f3bac0058ddd063f051c7434061a60e1cea005ceeb067a1444199851700163b5c18f806500d201ac0338e3704d23adc7908e8704860b9c0308f5109ae12ec5e3431f9dd60c7c251840e87f7009c3c5878706720fea251c0271d2a1e2c3c382af056e3d3c3b99610881f0c7c013878b0f0e0ce420784a307f716f41fd96108947116c7a88eeb004e0ce47a782dd03ae3adc24bc75b05d2309a22dc78b0f1256a2207c31f004e3bac19c877305ba003c3b78f510f1a0ce428b81d7249e52ec75b431f801e009c74a8eeb00163b5c3c5878906723cec207937b1e42175c2a584970eae1dac22d939b05ba3cc478486b507b60c7c0208c3b13663adca3286d70eaa128c93544979dd6103c2a580270f161e1c3c483390e9a125c2c38b9d0abf4b0c25982da8a97009c74a8787055e0adc15a8f4f1cba1dac93944979e76103c9bd8f210bae002c76b8eeb004e0ce47a782dd0ebe116c61e83db1e61103e79d8eeb00160ccc1c58f511c46103c3bd849725d23c240138e951dae0cf43c587870abe397401e84b30a960abc392811f0b8603d47a182331d0e084c175830916d5152e013854b1d29157e0138e95056a152e9cd921f1e41125e013800b03dd103e013800b03de3cec7a885d51c46002c76b8eeb243e3c84207845b804e3a542d6845b100a2304301953f0d623c242038f4288b7009c74a9277268e3972207c00f1e76009c7758ed706660e2c3c583391e621ad41ed8d1d19a61b5c36a8c1b1d1e0b72202c0cd1c6d0186013878b0f120184ac9400b881e07a479d81d11d6e101477580271d2a4d1c72e927710061a7c86c8e872502002c0208f0907ae5314790440f83d23cec0e88eb7080a3bac0138e950672004c003806b00ce3c8474383d711463c244089307100a0b7493b8e5d0962047a202c405081e07a479d440f8bb2009c74a85ad1dd61e2c3c387890672103c72e82db24ee200c402869f1182436480e95391d0e3d3c3ab8e2309a64b0c2c3874a881f3bac01e9347250201ac743860b1e4110160e88eb6863f009c74a85ad0f161e249bd8f2100c638347a485ef04521d5c6e7831f1d0d0fde7848f43004e3a5419e851b0a1a380c11b845b042e2dfa1cec3091435057e083815e873749248d488188733002c96a4397830616e401c9434866f09fca1442cd868e0c1209ec88910ed003e1668a930af228ec1668a93001e055429e877d09ca13ac2c6859f0e3a188c288813c801f003c0bb42e5850a1ae2166c561001e05f212bc3610a9e149c547408988de15aa018c343117100a62ad87ae80431874368401d868e125a00bc36d290e3c02007c02105ca022454985270a420554018800f0052005c00e8ab3019210ec12b8789238e15742b588a7234e0b344d5425781122a4c0188ab304ae15aa172c031001e02245498029002e007455980c90aa210ec4c342c58a9e) (q (ReplayFast.packedGroup 6 0x26cc37b8a528c9b210c27b93588c6f01fc0a9462392ea254437b89788c3b15442ab8d788c1731ac1c0460793a60c245154603927e02744ba45d985fa20f2285c6530a161ed428392008a170cbc900850b0c6d175e3a484d28bab3d549098f531ec2037c7e345a98b523dd4856814920bd16a62d48f69028e41ca2d4c14502863e52137c26f05de09a22d3c011000e02d22d1d4b302e1167e33894c28b371dfc29687d08b2b0d7c13d953524651636235856a8aff05240a39064885f10bc3d9457d8a9a101a2bcc7490e8e04a22b9c5512465158e1a4942306fd157e1a3809d2a8e4aca22cd1c308b23c022a5c3410dbe1e72288c55b25391436a8e80ee89a715743d744b1864e3c02253c55b0a761ecc21787b4894714bc08588c288b704bcaf0445991121fea112c225068111261ed847110fe4d22223d4e113f2480432d8128885f17bc900862b026510a60389226881f18ac2f88128880f148c2b344058c3e1b521fdc34927fe46d42f043f9808e32241dd85c90f410fde316808d0841003e007955887df003c5ee42f5801e0bd2089c00f02250f2e00784a68783003c32c43b5801e1a521d4c00f2a79081e00782068667003ca96432b801e3c9a18fc00f1d3d0bbe00794cc85d7003c74742d9801e50ca15cc00f278d0a8e00794828453003ca4e420d801e52420ecc00f0ca906f6007948e8223003c08841bb801e493a0d4c00f2375069e00792a68337003c94b4199801e1c5a0c2c00f0f3d04ce007925a8253003c2d14023801e008a07ac55d0e861eba069c5d50b524baa05ec5e500c64c0c86d82a2810f12c492540778a4e153c19540758a5a506a039c041076901863c687870b7619ca02ec3032b09014e01380531d1a3a4c15c8e3c80a74a4415b82bb1c8d013e3c587870b92382a026cd7117d61a146b5400b80160134790804f1e76075475b85e5009a3c840318053009e3cec00580271d2a1e240f581e71bba1cec76b802b07ba16fc9878f3111763974701821100ba200c34f81bb25de08ec7a486c1019d01760138e950f161e1c70781991e9e0abc16c4053809e3cec005805d001e002c0268f21009e3cec02987790f1a1e2c3c480611e92179c0f38ed700e6168c52c84b90f161e243a583c1149901ce2f380271d2a1e342df85bb0c2e3c2463c8f4280c3013c79d804d1e42002c0f390691dad014e0278f3b009a3c8400580531e920184431881703aa3adc03192ef03ce3b5a030c6a900bb075475b4053809e3cec0268f210016179c3c6878903aa07ac0f38eb71bba3b5c2f280630d52218c40b81bb0476039434d86c11e61013e0268f210bfa002c3c58789009e1dc409980531bba01741eb83db1e123cc40f284071dae3d0c35888d9004e3a5476b8f4304260cf41198eb706663d2413586cf048a2d7202ec0531bba002c027877102663adc0138e950b5a013479082290bde3d24a6881e51dad014e005804f0ee204cc75b804d1e42175c0138e950b5a00ac1ef82290b0e17bc7a48e0d1e62014c9d394ce80a7009c74a878d0f0e217c4308805118a2284151820b0d4a1a9c33a8f42809f013479085d70016009c74a85110f0e145c7a8804f1bba00ac1ef80531d0e135c25d88a5115e345442f88611d6e073c40288c51dae4f0c4508e130546083445e4053809a3c840278ddd07be009c74a8f510b5a014c75b81a72592013479083df004e3a5401585d70b5a1e2402e80730e6a0184a679287250501ce1f78731191d018610585fd02521d5c1ef80271d2a00ac2eb85ad0722060c3c387350e5a533c42f8861100a4c9c462819d0c7a0a8c1578f430d4a485202ec7870f1234943998c8c80a70134790800b00a6073c76b4053801e0f7c2eb80271d2a16b42fe878b00a64b2415181290d5a1ac47a48e8f1e85014e1ef80271d2a037c701802b0bae230445f8805250a2284a67820b042612e40728f430f5a4db42258f30809f3d44005805300ba074c027405d83ca002a027c04d1e423adc03180670016009c74a85ad0f1a0cf476b804f11da3d2402e8f0900ea3cc49a08e0304620fdca7493890d7a108c40182d31cd5017603380271d2a16b42fe92e91e9e04a4709885d118203d440280bd1cb9013e0268f2107ae013c78440539ea20134790800b004e3a5419e85110a2e3a1c26b84bb00a63adc45782f107ae0f6c7848f3103ca101c76b82331e86084c5b8405383a6002a026c00b00a6013479d92d9261e3a1c72e81eb02863772026c053009a3d4400580271d2a17f42d685d500c2017472e80bd100a23040398f3107ce3774974812903ca180c35a8ed680e7002c02980271d2a16b402e8e5d017a20144608807119a01347a880771e92021c22480731c05021e2ea80271d2a16b42fe878d0f0e535c094860311ca1a948728f4280e7009c74a85ad0846111c7a18217010d01760138e950b5a014c28d850d1d2212c42c385c524b23d0c21180731c06116410b819b0e4e201c71b88cd010e03547a4805d1dad01ce02984b124b201842248f3107ce3774035934080c3009c74a85ad00a601347a8800b0a36143403080731d0e034c05e8e5d1d2212c42e2925908b24c149a081671bba047401593cc81a7200c402869f11824b9c7098eb71e9e06342e48184817b009c74a80350f161e1c0ce8e0f055e3d3c3bb92c080e7014c0268f510016) (ReplayFast.packedGroup 6 0xdc41ac85970b421d34081895313fe26bc13b80c5061a0e148174103831a03140c08277020625420c0d02920720bc48064121929e0dbc4c289830f02005400f8137025a04843fc95e482430dbc4c282ff05420d2c1ac882d0f7e4eb41c2909e82070af44ba40bb8f3e0dbc1b883590176040c4bc8b0d13a628141b389a8820704843cf836f06e20d643bf85510206275c4bf8a0b135a0d3c0fd82a10f7e1fe493741038f3e0dbc081816593060dbc4c28015003e04dc09682ff070a42ca081c1210aa2149c08187570f3e0d640c08015003e05943d394610db2176c33f8687047a1bec09b82b1122621c45018f0a8563063415890f905e242a2158c18d048a04b484e42518cfe067c1248245205908f63cf836f031a005400d8951018e09dc0cf4165921e1ffc40c412182060b743cf836f06e20d644b68aed13ee266c1b389c681771ba4081932b001a006c3cf879d0a8a02ec290801f28f604841b7837106b2094411e89d7141626b453f8949158a0d2c15081fb02ca028c08587eb1bca20da11ec01f001a048415889af136e247c051823d25650ac61a58781056224cc4ca89eb14c607ec3f942b186961e040c58383130a278449081fb02ca028c08587eb05623f2a1c1c34b0f02062c1508367123626340b0810b01461fac7e5962f1f9909463cf837112fe25444a98965122a058411ed5b70fd5040e374879f06e20d6411e942104a225fc4a8897512a625b439993ed02062432128c23d0f3e0dc41b7835904a2273c58489ff134a0d9e3c082a1036a1fe440c42518dd250841b7837106b209443ce85210a820e0c2a78367135e1ccc6d2436786961be44ca836713d50e0e4eb86f91589094657689f71336201c4e3423d8f3e0dbc1b88623102608f431c837106a6192c12886f713ae155c9f7890b235e1e5ca778527123e05d439d4251907a273a11ec5a106e2165c3a6836f07061d2c12883530c96190c8cc885d139e2c244d282a10aae08f2128cb0d13a6281412889a887070dc41b783590706204c29f873b0c960ebc4eb86f71611192e4ff86f7135d14fe2ce859708ee14de35186d2875f149c41e948d139d0e0e1c183af0caa1e0c29b873b09b22a842d085970e9a1eb4325919910ba2c244ff873715a114de2d085970e9a14dc3d6864b08c2466444f885d0a9e2c2229bcb0d160637ac50243838f0614fc29b85430e760e0c5868b0313a628144d4854f06960d9a1c1c5a10b2e1d343d6864b28824664481885d07064dc449f43af8f061ba43f38475075e1fdc22b8515096e059c3cc47e78b42165c3a688130efe0d4c3d685310c96466442e89cf13fe269415081fb0fcd217637b89d70e6626ba3d6c7ad136d204e5868b0313a628144d488078696155c1b3c1fb06cd1fde23a94ec8f3f1e7c00587f72c6a56f43c38789100e1e0c409883d8dee2a6a409c9cf13ae2d6c26d89c0900f56f42c785a10f3e1e1cb1a871f1e9d1fde3cf878715411f9e41b8d4c8f771ccc50247b1862258fa3d6c6f714e91eae3d58af70c8a29e23d5c64b0c8629ba3d2ca050c8627ea3cfc18f03221d7c1a047838f062c0c4e986f9157d1e66006801f0a7e0ebc229851511951e0e3c189bd0dea273a3c6c3e127491e0e37b86fd15711df600680150826020a3bac9bf2c7d1d7e00680150036055405994bc8ebb063c0c890451df60d023a5c9cb15e21bdc57b473b95ca271c37b8ae88ce319c482240d381a623d49734051801a063c0c5801b05320144822472d820a24ca392c67320891bb613f828512dd176617e8380894703144cf42dd8946163c006818f003e16840c885d902ea046427387250dda0e241c382dd06821e2402989d7137a274c48f836d0aae1b6c98c812d135d1bb62ec86df862e1b460c6800d002a062c9dd963e8d2b11e4a8a45d989c217621cec3430739181e4e089d72b3e26ba2ecc4a30bb2181c4d889c12516469c42189b10bc226ba303c6070d2a139c50e4607894617641a786d08bb3274c3038a2b15ae0d0c1af928b234e210c1bc827b050a26a457b8a050bb21ca439b8ea316191a5636f800d003e125408f858f0b42128c39289bb0d2a28ac37e8015003e04dc37689dc8d2b1a54550471786120d0cac28a048d2b0d7c34a932c8ddb04b483146df821226ea36dc1070212247a251c57709d6003400a80830db6165c27083cf09ce163c1dc801f023e128c4d986df020e1bb448f44a389d61384273858f001a0ee400a8597079e020c2bb81090dbe290c24386ed124a128c377c6e928411bb6275800d002a020c29d8597031a062c995816b0d8e1ddc40946df8dbe1bb484183e320f11bb61ec83dd20f51b7e7b38f6507aa3da236dc4e709c213ac55680150b2e0f3c00f812f027228f42c7800d07720054041807f1ee23dcc1ea85771ee91b461ce8a8a8d8f003400d94192aba02da359c00d003602cc756960c8d530494af24695920a00c63e680308cf30bfc18189b085bb06340068015003e055416e8119026e19e434a891f025a399c7308e3905d205240838e811b7226f49bd94b50ede13a47378e731cee0f6c4d94695803e005409b8ee9031a062c34a82b51cbe0b9c74446959c7e0b9c71c4679803e005409b800d02aa0b7408c8921135e041471c812f283a27c216ec00d003e06440c582dd05b61c5408d465982aa1e1c8ec4655949a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ec36480c704e641140c7818b04621b6c058877504e618e4012875d031a005400f8175026e59ac3f387b1141627844fb836b04a11ec61b187b1031a2c3453c8ae904a3149412847b18c7204b41b187f70a4e15440b887f9235e1ec43f989b68fef063457680c50e42091480547f3869e1e5a3f3c9a9131a261443f899b0a621ec623385cc8eeb09cc822818f031608c436d80b10c7200943ae87b10eea09cc0c7818b046202c40c6801b265e59ac3cc838501763adc1218e368f6306440c5801b0626473a3bac985135a37ac4d2475d831e06443c4837106811b6e36d89a900a209f457b46db84e6063c0c58231012a411431c95571236014413e893a8d93196413990450c76196450b86db06b21b24139818b0c72063400680150cce19a413d89a9131a0d242988797120a1f341be82fb0eea07b236dc6db0d9309ec364899e8e5b1e1c1a046db8c72199c33486db04f6263236dc273004a063c0c8834104e61e24005883d04f626a41a485310c421e5cb1f890505f65362368c0c520290946139846704a24952338c0950162555c491463b8cb206340c78015031609cc338863b255208c2338ca170cb209cc33880c726a60bec18783090da206440c589cf15d6045c16d467184e616742c780c726a641140c7818b046202c4339819f0c720634338834906862c3450289d31bd64fd458146c786e60d02338c18d294e19c44228a7f161a46bc29884cc8ce31b6ca53465984e6052a1dbd4f50492518218ac31505b902ee3ae80ba849b1fdc3d8419f831a063c1db4165818a2642063c0c70f0e19640b291d929ca0a543ae41658d8e19642ce8597031a005400f818b0036067c1c2838706de50043f386712cd61a6c9978799026e0594128824d219e0514847416586de0592363c0c7033e0dc436346c9850a09f44c44659801a006c36480b30cb2067c1c380ba8d93067c06387e7070e1b1e32c81788d6715447c044a3869a3a9a0cfc17d018f1acc0cf955d0a765064a3b932b0d8e05ac431865902aa1fcc3c3818d001a007c0c584a30ab6031c3648813260207ca251c01f002a04dc1bb83750946282c4bf8a7f025a09fc05082911fa1128e39684a313c2254c13f80a105223f9a251cdeb2b0a0d144ba419f8d6619643f9819f05af0dcc55389e51bd62a6a0cfc01f002a04dcb35819f194e04b42519014833f1acca3b88630fe621dc29d859d0b2e0a1434e801f002a04dc396966b06ee0634126831905ae05ac38190a9033e21fa126c18d21f6452482490b3049a21fe09689848c1709ec305419f84f6067a43bd32b0d6521b616b831890c71acc0ba8a1690bb37ac4ee46b3a6a61acc50b47f786d22622359c8630d661f9c42e886d0fe6165c2c7800d002a1fdc239862501063622436c18f0f0e064435987e7070e0d0428e942110c614ec3fb828f08aa59ac9748db290c71acc431829b0fcd218e9a98a1690bb0e243f3483d86c20d744d648138b3a003400a801f0b42006c04184df09ca201e24993e08fef16742c79203052a19da3f9d4fb05b91f9e0c7818b046202ea3ddc46f2a351ec64c48a252b1a28c23d3c573018a47323d2c0c50c151e7e0c683871d6e3ad48ec43b786e60eda3ccc19103160b6a3bec7db11523c52396c30f0e591bb658686ed24851d7e297855e8e9b03144c6473b8322062c170472d860627fa376c7bb16051b7e2ad946c8db7210c8d3890707f51a1e29686f5289519e61a4830b1106213a311d1fb283d180e2a8926e8a7f04b4af143fba9ea55fca3043b78d2609aa1b3c5510303149c2b3414b86ce02ec063831505ba05f2063c36705f602ec1db80c703020b5c0a58177022e14fc4a9896507f64cac4bc453f85f604044f29631108e1f94096814e860b02740ae414b820225d44ff834504fe58c41ad8843108a211c8d387db0fca0c140b389ff002a007c09b812d1fa2052c0b643058c06057449f4181818e0d9c17d80bb030225d44ff96311086211c8d387e513fe05f409694a1214e2b4426f8a4c830327943af8305076e06440c582e10dd2031c1b382fb0176003400d853f0a9205ac05b81810c461ca439a87330f0e47642ce859702fa19e42ad83730f5e557434e467995ba137caae83ee830355740c046238ec6504c1c0453f817605da182c36705f6031c1828a0512f258c442387c7076e2c0c29f80bb031a003400a819103160b8437487690bfa07c404184e502f90c161b382fb076e031c0c8818b060a25d44ff9631108621148d391af0c450c160638349076e0d9c17d819103160c144a9827f29460e044f08845108e46bc3e382e10dd255f43c987690a4e18e43d285fd01ce195623b86d6860b031c1a48305108a46bc42191a7076e06440c5862385c21ba4abe84f724dd14fe2c785a10322062c38e82e087df165c2c7818d001a00540c580830c4a07c2063c3b7017627744ab8a29001a063c00a801f003605dc09b812d1bd628c43c483ef06e6031c4c443b786ce02ec18c43af84ee40ea1c1c6db0e5a26f21b3ccc30efa58fa158c54902d508f6a71801c83031bb4512828312ad040e33c81028243255c1818952820726bc18489dc817702ec1888cc301761df43d840bb81761e7c1b8836f12fe282c00a801f026e04b44d680150036031e06383b6817702ec3cf836f02421b7c00f879f002a04dc1b7801b018e) (ReplayFast.packedGroup 6 0x40e320810284af095c08281091661095e58e8107186d06de121805b036d094615d929b03390036006842e849b003436d4229801a1dd2110c00d081d085e0068578841b003422341d9801a129a0dec00d225506ee00682f48227003408941a9801a08820cfc00d0795066600683c0832300341da418f801a0ea20c6c00d10ed062e006832a830b003418f414b801a0b62099c00d057104a600682a28223003411440d1801a0832063c00d03b102ee00681bc816b0034088405f801a06ea029c00d035101460068198809f00340c24023801a04ca00fc00d0251006e0068022802b017c98a400d801a05e4027818b031e052c1188167001a094400a801f02fa3b5c8388137070e42a41c2814522290036063804f029602ec006817500a100362c785a1001a0b7438f8251009e006c5148a2b1362093418683192225006e00682dd0176013c0a5935305da411431c819f00a6006c586405384a202d48da8052816b133494485310f59006e38b89d2801b02ec128804f029606340c7819103164fd411986390cd2034417d821705c21ba4006801b0702210c4228907235e4a24376401b862228a442e8a30801b013c0a580bb0316063c11986692396006c00680b501a20c440c693f5033d085e027814b0176062c0c782330cd2472c00d932e81a3063c027814b2396006c99787988177095c027814b0416165c2c7818d001a007c2d0818b05ae0c5406881ed03e218941e982170e3e02ea10bc18d0316013c06881ed02960b5c18a9353042d0346027814b05ae0c549a982c501a2085e1888216862b013c2ce858f01621c92068c58f0b42095c38f804f05ae0fbc1e982c50296082c006801f0177006c05a93530232108c29c8217070a411405d84510a2e12dc06842d7809e052c0c7818b04610b1612b804f0b2e163c0c6818b11c607ba12bc04f029616742c7818f003e06440c582dd062a503c119879923961c549a7419f858a28a4027819f13121e240a5818f03160e1c822823106b203140b389dd04ae04b4183807b2a3e05b2162c55b009e1e240a5818f03164d4c0aa853d05da411411881671026095e2ad804f0b2e163c0c685a10322062c0f681f106321aec17087af0e3a13643a8424d94521bdc4d84217818e248c10b8a25018e28ac491804f031e062c1269617239608cc50986390ce1085e51582dd119626c2068c58f0b421c7c006801f0232062c1c1878320d6034483f4121a4de46a48ce41038a62158a02ac649116d013e0818291009e031c550404f80aa0484027810305120a3c4ab81658aa222fa090c103051e289202ac9df009d014e1c08f570612275a027c103009e0a3c08183730f12040c50b85970b1e16840c8935302aa081a027c09702060a240638165020608ec2ce85970b1e063433a804f03ca079c18a8053001621fc75b8f431bba3cec1e985b300aa377c35386991e91014e16b824d02aa163c2cb85a10322081a027c0c702ca09340aa858f0206165c2d081911186081c2c7859d0cea3d0c43f8eeb0016146c126853d0322062c09087ab042e11cc701845302ce137c275804f05b6014c303424da6a6248c4ab8a25288a28aa0b2c28f0207059414a873b118a05940638273049a27745058a05130a27ec9248103108627dc48382c4849b031c462873b0b3a165c34d8273049a025c325874b04ae26a45868af70d0a0c0c8a4425784ae2a9a3a5c73b118a093406380970c9620f40b2827305f60e044218845120e46bc3a68349276618e412b8afd28b629fc3a5817e8c97231439d8a310c9628944c4836b0a4e1eea3a6c9a9161a0b1457b424d818e231439d816504e6040c126473b919a23140b280c704e6040c39d8165052a277239dc273018e059446288cd0206285c00a801f07121d743cf81371dd20b9c742464b82ca031c14a8a2a82070d7c08189a9140a03142cad19d025a54da081d35306be0ddc1a4837f108621148d391af0e7613dc298852d0206192ca4485951329192e537874d1a9d040e2d0858f0b3a165c57082dd02061c7c18c864b208e1e4c3a686390e9702c445d464ba4de192a39dc34906fe21148d793530ac62e4431c86e91176059c058873b05ba1d2ca2d87ac919b05f414a81649197587451448c5852e05921c3c15523b10bb60588669117505962d0858f0b3a165c57082ed070e05947198e3723b10bb650b80c7180e16842c7859d0b2e2b84139835f06fe210c0b289911c6a03144b081fb05da2792461c8c3018e09cc4628a1706b2301c1bf884302ca2a844c889e512c21dfc0fd82ec918b0dcc55348c3942e031c603805d13c922fe237950e9177063c0c5823691730694aef48af8daa18ac36b443f83ea00fc0f742d585aa393a046c08d087e495a452c28d23ad228e29386f711d6213a0d9c30d0dee4f8c0d948a18b7a16ec3d0464d86be0a0432694468efb1df49e74225804e089229fc3650a7d057e297815e89f70f8427d488385fe482a199c32f06650fde22283f690ff009c74a43a981560ea2176c36305d921de3c3955e86574f7419542218f0e0882431c15528f11fde18e8e9a83670d2c0d942bd86ca0af23f9c30727e11f9e0aa935a835b16ec0d647b1853658d2199c33d06651dd62ae85790f651b6e2ae8371085f10bc931433786be0cda364c37128e119660ff81928c7727442b342518cb2)) (q (ReplayFast.packedGroup 6 0xe4c90194210c721ba4338413d88e60c7c09e8315146a11a4524431588c611b4538413d863e1364239857908a61a942cd813d08c629ec0ba94191256257425e9415204504f6239831f071e0e541c98a3514aa0c5429592032842028431c86e9027a10e22cdc31f09b211cc2bc84530b3614162828175124d166e18f84d908e615e422984630a0a165e0ba892a8af3165c532447389b22a142bc85050af212f444687f5111621ac18f847314aa0e1c23681612046057c57c89d512f6163e04a956a88e722343fa888b10d615e418f955d1d5a408c4ac8473070d12f629784bc87070e3c1ca83828af324bc0ba845288e725c4236895881db0d8c09680c501d9114e00e8a1887e7118c2ab8533071e0e541c9809f08a507ce0f9838903e10ea61ca83910af1007618f801d14710bd62bb83f2803b11cc18f838f003a4d5449782f5151a15dc26c8a8507522a8c995947721ae199454a846d22c1007600e8a5e87e70e3c1c8917522c20fcc8c444d5a4be12fa239c47309c22a72239c2f5151911462ab812085b321ac1c340edaaee03b2018c3c9281611ca00ec01d05b200c417a8ade8063114401844738d1e00a2228c55b28da0b6418f835f05ea29144cc89f308c60e1c062812d2b8221921c3c38f072201fc1f5433f896612ac1fb82b080630b6401882f515990b6626c84e1003a0c7c1c7839107260b6452d8b0b158e01fc231852b09aa0ea41f5894b161e219c239947685b30e1c26c84e10ab20c7ca36858f08a20b6419f84d50b2f118c51f42d9863e24d4493891d0752118c13d859b05b2506405089168b1f0e1c2ac946d09b21384211831f071e0e441f4858f149e2c1450089a700fe118c1a4835b060609ec1f5860706f1163e26c8423070e0fa42c7831f071e0e44187859700fe118c1f5886f0fd218dc08094a48b2f29541d48a3e8b1f136429e81550f120c7c1c78391278a165c9df858e8b2f0e3c1c88029099e455a2c7c4c522ad0fa629e81550ab24caca3b85c30ca6085c014868f01a202ec36e83f708422e9c158438789b21384018831f071e0e541c88a49156a0fa41c3807f0a564cac23186e907d61274443886688a3165c4a04387870e24f21f4caf3156a0ea457c43cba73a127a1c3c4d515690c5618f8a4914aa50644ac42d980fe0e3c1c880ef07d621a43eb401d8796155c3c083950726163c27082d9062a14cc2cb88291086007218ac55706c21e040188395072624f449a89410a560c5418788290b36210ca0c837d068a245a16cc3cb0aae1e041ca839305b2210c8d388292b0614ac4f642d98796163c270836100620b642958531156a2aec560830f28320df41a2896685b30f2c2c784e10aae0d843c08031072a0e4c41482d908a223e4485924307d22ad455d830f070e0df456083452832259a1f4c393072a20a444288730a7a0c7c1c7849d093e1ba40808145294a0fa404a879d0866118c52a458f85ea155c1b08781155e14ac228812d13e50f2e2ab878109ce136417a8ad3061e0fa41e58ad887d30e541c9853128d610ba1e5c2f515a60c3c18f8a4500622b341b0838f072250644b591f500fe118c424886b07d500c601883cb09ce136417a8ad31bd627ca1e5c031079614ac17a8aaf09c22aec6f589ec87970e3c018878107260e542ab882910e611a421886390796480c55143cb872a0e4c1e5403188d2163c551864f08d24d4c018932b0dd22a741c783910c020fa443588ef061e1da2018d35308d20d7c18f838f072253eca3e932b0e0251dc86b85c30c72455c1108031005203d4a054031871e0e4c4ec8ac70a5610c4018887c8ce310c409ec13d0939193e18f8a388b1f0e3c1c9858e8c97270ca1c8ad285eb155417a925f2515181e420884a8b670d1c1849365271d11ce31c84728b430a143f6459d86e607622cdc94509aa2b022c7c3490a62163a2cbcabb09ab0e3c1ca852f020e1354aee458f8c824f94a2d457985b2224425f45058a6a0e3c1ca810709aa486227ed4152bb512f61c78395081d0cfe1c783932ab614cc19f44b18f9a193a253c15b02ed111e2238f0088e721d4218401d861e0072229c83908650c563bf8395072620a43f59219062a2502228c395072614144008170888f1fec8fc82f4885f0d24a5343ef861e20c2081c28502050f2e29886410fb9058e1ca83930a0a20043fa817301ae058a1d4c38f072a1bd4296928f1d7d04d639a8365026a130216bc2d7112a50921c3c34906be516218fc4df063e221c546855505ea225c400928b070e0ea41e083ef0795103e083849e87df155417a8897100207641ac8f0087970e3c51994210dd2569c0ba894a8783155417a889710020e321d4c38709be1394546855505ea225c400928b025e287c02795e5158d0e1e26f84e5063e2a342aa82f5112e2004945838707522b0450f8535076b05d449a43a9872a0e4c2cd852f145a05d44a243878aaa0bd444b880109620b621c1c6f50a5a127218fc4df063e1554546432b82ea24e218fc8910ff20bd493789f2862b0e3c1ca83930efe1bd49fb883a85eb0e541c8812f097d0bb60628bee85c3059c3c2811e85bb469c48383b6824714c409142d987260e543e842d789f213dc39884bc80eb4cb403a890309fa21ec20342c58eee1e7215cc2ff060630ba08dc0432c8e046a151c525024500361b885450019) (q (ReplayFast.packedGroup 6 0xb7660188251b31015614d8054841f04b465c405580aa083c17d9612841f0bec1c5813b06b2083c29382dd215204b4a60948085bb52a4193420f82762e8c6018cbb018a09dc09680cd20190156001820f2c6e08ec352838706da04ec15282dd0a4e0d4c854812d13de32e48d28da500ee1cac397863d00a90e1e35282a505ba149ca54800306a6149c1b689ef197252048d28da500ee176c395863d0c924c9c46892e086cf149c65c8367062222a4a028c2085bb36746f58cba854b2dc46f58ba08447149c4b48366841f0e1c1078c011bd62f1a107c387041e04ec8548819025a469c1c78cba841f000c3c0836d05ba265c6008c0316b20d9c2938353114e22a411191a51b4a01dc8d781270bb61cac31e820f0c92213c43888371bd60a9216ec27705ba2e8c1c7c8a706cd0e1e09d8387062e44521c3c327025a0e0e18b90b2864f2dc413b8bc686430c1c9fd431fa8ee044435f874100510be63fc87fb0f7e20d417c42f784da1a542144241848249ba16bc7c5109d05fe9ff91fb080d058e189958a821707fc1b98693051a3a8c8f491d50dc617dc0a588a481eb0c442d8401d83fe0a242cf40038006058c2948551003a03d42b3877f114e469c9378a06803b058c2a882f7000614a42b388a7234e00749378a0c803b042c00e80030a8209340ad817e803b042c0b1855105ee000c294815b003a0e4407a8567063e0c8478f88a907e21f6c0bd84f50d92576c563410b8706058c2a880030a52159c45487db0216150416b93cf0c95042e00181630a5203d42a883270706280c00181630a520e440858ad328723bc418f8f1f07e249021c1c7570706007427743838006058c29480f50a820e3c3ce84af1e0d0bde0b1854f000614a41ca83930f02407a085caaf1386058c001816102161fbc44482f6831b1e24721818d0a3e18b490043158d16142a174c35f10610806101820127c1022617490d701120ac216cc0a7015a006a001c00302c60b643c0838285b3000c0b18aa3062a55742a782d90ad6229c8d3926f13cd0c5652f87810a4a03d217bc38f072a148c24f42e980962134a13912e8443122c2a184db0e36575c08b94e7266212da044cc89225d000e0b1800301122a720c0d4772656194c028868f0bad02260c082210a42022455182e9062908860448aa3030224bc2a4822105d30934554422194320c3c2a882f683030b5c54640898302058a001c92f05ae0074001808904420ba40c08ac90d92288a1c1c52701e90ba656c86c9145908861bb831481130b5c497800301122c3a07ac3950726154480f4089803a0604577400381ea00741c7839528ee4caca3d86e900062bbc5408ac70a46199424e8aff110e22a400e808915dd000e99586e928f603d400e838f072a08840018ac9155e29a4291849d1d5a5574446896b09622b32001d32b28ee51ec2a494390f0e0554001855d027a322422682b1091e492a110d47b01ea00741c383a90442148c1c18ac905d2288a110c22126561ba41ca838f28f60e1c24e888711520074564846f12610ea607a83a9159a235453443a9a8f64caca3b854900061b2409e955d144d0e1e5328aaf143e0ba62ae800c84431b2450c40f5870e108c2a4801d28ee4caca3d86390dd209d41c180f500062b242a8831e81eb108c1c1801d071e0e541c98aef158e2bfc24e846507a2222a001c7010b861d5c2c1838f000616041c8874301ea0884175915521fa1ce416288e72266205c174933e870f108c00e838f072a0e4ca3b947d2656044431c83830dd20ed424e888b10f210c41d48ac9070e2bba1dacaaf070e2b1a1d4c461151a0e1c2718a5a870f1a3c07a41818aa206020bfc01d02fd0e0e00e8383156214ac53543838a461494532418187260e543bf85270fa222a40c042d7825e0b5a17bc3950726159c17b88a7064220a2195c5270c46213a18fc38f072a0e4c783901e862b00740be42f7872a0e4c31d8327203d08d614a823485eb1fdc17b42d785ae058a16cc46f15290b5e1c883950a9a12fc44b88012942279a0b1c01d152104f62a483f90562012c25a83bb0b8a44ba00ec13d08a605d416b801d12720f044a5401d82c6007429782d9071e0e541c9878110522214207416385b20b5c09e8adf025e058a16cc2d7027a155c2aa8ade85af114c0ba82d682c70074297838f072a0e4425f83a911221dfc4438b0f0dde127200ec01d1432058c0ba8aa905af013c551813d151a144439485550efe0e541c88393025e130c44887d10a6a24ba0b1c13d003a0e541c881631442154c1b6812f09aa3c020b1c36d02c6155c223416382c604f4195416382c604f416c82d707822aba16cc13d07822b4a16bd47b05ae14d455142d78f0204f41ca83930aae1f443fc836d1e022a320b1c16307220b5c18a416385b204f4534813d063e29143ab87810aae0db403f816315b25574566860108da0bd20b1c38f072a0e441c9853506aa1f440b1886707d50b6629982d9062b1e041ca83910726154c398889285b31e0409e831f07e6291209ec45309b211cc09e843905b229941c38867110e12f42cb42d9887204f422984d905b20e1c4338875076a0e3c1c9809f0a6610ca16cc13d08a6138418a82d9111605d425e89450706250216cc439027a0b6221cc13d08e6114c26c831f146a28fc18a850514a90c56295838f072a) (ReplayFast.packedGroup 6 0xc8c1b08b4d18d2556c08283090fde20bc37782c080fb03b40be8cdd04560a140638c9506b601f2063c17d01da337411580c70a76167ca7d81970b2a065c14284b106f221143ed955b167d1656142832506b62ca45b8955b2a76087a207c5a1167d031e14294fb081e065c25880c684573374076817d0456167414281219ae2155c090422b9a5203b40be8447019a51f409e947719ba0a1429d84690455031e063837889630c0c1848c2084571d5c825903b20a20a7423e820b041a08ac1e986110ba2409c82985b9247e378a04dc343061204241bc8ae30c6d01f6a7d8c45166e16cc2978d350e1e5082002c55708d20c3c78794751086212406180c1234e241c3ec87c92bca1ea49218595024e1a0c340872b0962001403e809b01dd142e349850b28da141c75187410e7a17840688fdc8bc30614a1d45d7a8520e041878ba08b37148c2928d3485a309ec3d240ab8156006a0cbc34706862c8a0cac195032e150a103c59f06e605543c3957b0b364caca3b87010e1a0b4c10382d1055a44c4158459ba65619ac0cc87010b35167e4fc820d29c2166e0c887412875087e0508645043d165e336865b003d16562ff863f0d7115e66778ced19010d9e1b385788b0b366ca048cb68b07366c1418ba48b0316045ff828316b1160613e8277173d15e65ac827b16f5103e1ae840e8ac715cc5f54543800a12c22a0c0cd088e40ea29acba10e662dc2299cc0117421acc6a1452b980a300439988e08a0b57a4ae444f58aa21f3c2b942f588de34fa129c2f502da1ca43fe91a70052208c421867f04a50bd61af8303025a05b43fe87fb234e208c41a884305e90a7e1af859481db35bc14f80ed009a015427a835f171e09fc167942889eb1b7c6b58349171e09fc69d8845235e190c29584cc8867189c2ed86d90c8e1a2446984b4872f0c3c1848c64853f015402680ed072e0a7c9a9835f08620d2427a837f059f1414421429f86ee0b3c0bb815503fe0dcc3c48341053e1b7c1a483d106be0df4421843304e60a1440f8ca6886710cc31c835f0ac614ae27b81218242328a167c3730ab61e240ff837727aa519c39e81910cde05dc0aa80b12a420d041678236872f013402a80ed072e141442185e1194513d61428d9b00ba329a1cbc6df072e0d7c1a4837f108a46bc6b5945b1a510e5e1428d6a81db03b4026400380060e5a25ec0030f8112d6001883e8963000c2c2447780064c9a229c00310e1113600187b8800b000c00243f38e66328a1e8c30f060632e2076cbeb2492031e25e8842809b1134229804d00aa031c36f84b508ee2cfc07683d10a5651fc152c2a517490f4602a84b5009a031c23b80ed0dbe2cfcaa2852b07a104e69c1813887a314d49c7947f16c903b614986692ba607fc36b81e10465031e25a8055009a2cfc06383d107e612c423b82990cd21b4c36b85e7019a1a8c319823303c604ec07643f3818e11dc28880cd07e6111c828829b2076038c0728fc91ec6130e8d8934087e71ca414c86692b561b5c17d85fd03c20afc47487671ad9031e23b80c707e612c622384c30ff21f6ca3f8b8e87e70a6433495ea818f11dc2ad92650a2249b4347876f018e0a6c36b40ed888e12c2026c055167e013407683f307a313941e843f39ad603b427a92650a221a5c1f9836f051607fc00594ff0ea218943718341004a3b543588f3889eb0fcc14591db0ff213d21e8cd6d280e3572076c4e707a235740b191dd18a1013659f805501da033402684d5a4ca1444ab6950281db03b4066804d819e01342239054898753d46b840ed89d603b42618eba81db027420c8b9f16b22dc40768b84896b34a425a8055167e135436f95c90a571fac282d1a709eb35c4ac18ca289ab34a4ae484c38fd612f68d3844717d6328c1b494ac896f48cc9378bc6896b2cfc69496171ad512c680a8f6300fe3f7a24fc0a1093b07ec13b821e88e70a64ad54465a3aa59ba230c27d052a40ea161c07f0585114e0bb844d80aa05d466e4447818a2faa074d4f51ede03a221cc0e31f9110ce0ff8289298503b613e807f08da03b2218c28d0cb1103e1ad8bc687f302c4ab44253aae2094a1f9c3d1167d058e145816287d747ec2b543d19ad651145c743c1861a228a1dacfc30ea10ea623784671a810e561a7954287230a64484405580aa05f21c7c00306a60db4293856924aa229c4548907235e490c96587970db2176c2d7863d116d0d9e13f8bd485bb02c436240559ad2015416e838f07220e54147965f0a4e0dbc1b343958aa2149c6cd846f0ad2229c8d38393a4de32f21c8cd9908de15442b588a7234e49bc65d438f85ba01546b7838f07260a5429383910faa2ffa1c8c551066222fc5ac4367a9520d9c1c5438f980a0cc46cd42dd80aa0b741c7829307220e4ead585272cbe52a41b343918a4e52a465e438f8526367c2a895ab1d461ca41888cbb0482319a16ecd6f17d6048e29387d480ab35a402a812305ba0a2c0ff836f1ade488c453838e85bb0b741c788a7234e0e421c7c5270a9e15a4151c46f1ad5048e02a817905320e3c0ff836f0cb20a8c91188a7024634a2151c2990cb20dbc0ff8d452446229c151438f9ade0e448d3838e87232064ac18bc6870f06848e58167101901566b480551ade149c1c8854f070d0e462a78b9f08de15a445391a72b062dc21c3c8bf1ad5)))) (q (q (ReplayFast.packedGroup 6 0x574c1c5832f1872070c93f8d191d8e0b020e1c0cf0386020c0fb8e4f0ba9058e27190e702c60a641b3831307220cbc1c3436789ba15848738163053217ec1c5832f032611ecb0986c90c3e15041b386d5115e067c35192af0ef517ee18b90e68b3f15ac45391a70aa249bc5dc8bc500ea2f3a1cad573072a3d8c06f8fc8872b55cc06c80d51eb5058e8738561072a058c303859f0162138c24084a10bfd167e873839502c6181c26e85610e220ccc23f80cd0b3e16ca1cad0e72c6e0e54a9080b10ac2033430384dd024217ea303c29521cd0e5687396370ac20ccc23f80cd072a41422ffd1272ca60d5c68c90508bf7138c9a384810ba9175e28b965d06810e5617680c50aa22fcc5de839517c5174600d80ab012516d6293852517cd16ce2a885690b43229c8d385948b3f0ccc06284f5206a149c292827d1aa516569378bc28b07229c8d385728b030a840828baa86cf198c2c48587052e22e41b3456381f2113a2afc55d28d91426284949e8a830a5caf544d3842e134a1aecd671ac64fb4650435b86b60d745e1448d818a2f4a146c509091a1e7414692008a6b170431242f7a24e40ec06d8f8e81530bdc054801a8a67132ca1382368a571e240ff86c689db1d1c3c484ed055a554410b44ed8b0e162c2c482ad24f112de2a88820896303145f444a188de11ac684440fa30e46148449159093616d436c8250878f18c4b2142b9881e0ae41e38c828897540c3da41b988de06e2207c2b9081d111e0d082970465103e1878309184d0f461818ca8878f0c3460c43a9875230bc67986fd19d10ea66758c310dea30b21cbc5490e8a083215cc30705710cd619a942a872719bc32e801e85ef0bdc00d4385886203321b3c6a30d9d08c60ff828904610d5e1ab80dd01aa3fea1abd4f1224d0cfe37a84a0866711bc2338d2c864f3ebc27d8a77229d01d60848074864711bc6bf42f7834e425a17ac46b08ce33e216ac1ff051230e2169c03d0561070e1e381c30bf50b0608f801b014a0ac2152c019091e4f82151cd8127da32aa055c0a501550a3633687228457199c45240b78a4602da0c2c1ff051a08c205bc5251a79026e2338d2e811715840bc807d81da01f400285492402194c995940d2aba05d40aa87870136584c05b913105aa022a05bc00501da02dc0c2932a813703b4002807d013609cc09d80b70a924804995940d2aba05d40aa8787064e08ac183812d030a44c481092b5044e403cad580c50e9e14ac858418582ea031e92682b0816f01f4076809b04e60014abd8549240205d406382b11c9e02da063c07d01da026c139800526561524a068175292e02deb1b80c6813703b4002807d2656152490081850136584c16a955d281a44c4329817502aa1e1c045c227011602dc01d9637052613bc27981bb0c4207040f8422b8a66364a113c38506224f220c2c0ed056200149958175249a001403e809b06de1ec2090c013000e047a075c1850d1e085204dc09b0a81031ea3d83170c3e0d5c0f790df0daa1044276409b800a0a6c03ec00502ea01f407680050a924804075932b02ea025c09080c705620b3c17a82a301360dbc11582270549026e0ba809b01621602151c0970b860b04277912706de1c1c22582a30666089c16942f5818e03b415880eb024200140ba80970a924804a799127059e393c87995ab05f64cac2e182f50ad623c437484ef09e612bc24a870707a645840c89333042a0a0c39487631b2d0bd622380cd20a10b3e44e84ee845720ac11542c18e9e025404d87a7089614ac8924121800a05d4b1b809700fa04820cbc14320ed03ae002828f01da031c1588175012e09cc04a807d088e03ac3e991a70ac5031e00280ed032e05d4063422b8b0608ac29a924285470a8c152c5510ad6229c8d3922307250a8e6ca8d9318c20af465a422b8b060a0c2c29242832f0014b1b8196840f15241034197820200140ba80ed012e4cac92685512af604842378c63212a32da090c5510241026e2a8809b0243521c25b40c78a9249343ce409b85ea0ea46c8407d854635a2002c0ed000a55740bb80ed02fa0014a0c8cdd00fa026c090827f0549026e076817d000a506436f8367088e03342ad807d19ba51dc329932b02aa1e1c04d8397063240bc35f87af03520cfca45409b81da05f400286df088e03342ad807d19ba51dc329932b0e3602ec09e868f0f5e17d42fb85e901da05f409d94190dbe0d9c1e8809b0daa13c41e9841503b6079402c903f207a40ac8219041017b00e42dc80bc813711e4365900d206240dc81983d71fbd01f666e80ed02fa0014995941929f60444306807d04e60d9c34881c12c5a0bdc3b685fa80fb03b4a3e94fb26561ba4a3b863928320d7c5c78c51061247d46948d5d108a028408492fa800b35ac66e800502fa03b4142809b00fa0d7c75680c7167e0d1c6b68b8f1ae20dfc2af884309ee241c1f9942e818f2cfc5c780c709ce3572063c35f0ebd026e66e80ed02fa0a1403e800501360d7c06382cf0bad031e75680ec81370d7c275947d29f60a146288d050136357203eccdd050a03b4002817d0b3a3ab406684472a5d00166b581771a52031c03e8cdd1ae235b41af828515120012063c0ed19ba0a1403e817d0b3a4caca3b80cd088e40ec38182b110da0f44824407d9ad603b40be8cdd045601f469494fb081e) (ReplayFast.packedGroup 6 0xb0c2bd8183007212f220bc0610a4a15441fdc569114e469c9378b6e800713b411c80030787229c8d3855124de32b2001c8a7120e0184a3092430bb6229c8d394f501825794093812b0aa249bc45485210d02119c43a881b1952000c5b7435d972e19045c94239847210ec2b0963702f908e6276856102fa119c87688a7234e1544937843b0b3e32b42a492010ca618e414988a7234e154493788a910ea241c03085252bca53d41fd9461248604ac09380c10376176c1ae8ca90786278c39580a1086e10d420b82388b3f22a48d7806108711606667889f16ed06ee0e081ba8a6b15444d14521914e469c9378ca689db15442928566849304b41b2824881474dc405195fe86d72c7c4d18b2484c30dac3c0826088f71524126443b88762f8c3ea85270a4210ec873847b0a6a13b423784f7116114d64128d2c88f7439c21d87d50a4e148c290847b1a4e34c413b84dd113a03346978c41018a0c3481d8389209113d627685491aa513b66a9824d1aa911ee698940d17151196697948d192110ee233852509e910e629283f528820f0a1fad4a919550f0ea548b6e874b360c62d94631b090e1e1c3842087470bec0a84397850619140508b00848f03342b084e320a211fc36586bd207641542d98247096d0e5604f80a11625000e39580a10506191410e800308690e1e31a8340869b52a45e841a7834e1742146c48b0519087e141821e85fb0d342c042078a16081a075c59101d501363c7804c85eb018404542d387ea4e52125c2fd04950a1e2d5878c84e30d7c2d1418f845e063a0c5c291031509260829318817702ec3ce4239874a0e8c2a14225825a148c2e641af83724e4a024c113056101160d78049008a0ac20dcc03b05a506ae0f7935703e9068e012863f2625058e91c92530465018603081630ac2068c21881788347439c0b195d305160dbc2b080611dea157c352823b06ee082c0bc95e703262b5405f81a30c4208940d5845f0c9d06ae0dc81aa844b07fcaec81df255206120dcc071255208c40ef96588347158423d82f50e4e449c8ba910b050e203c99d41939dea07fc0e481bf030a577c05592e50295018603090e702c6574c1b7828b03fe158444d831129be05e4a9080b1298608c432e8027044a08e40e18464815f0a2c0ff80af11360dbc21d8ad50c9217cc0e492e5072e007a030c56108fe439c0b1828b0c8e064c0d1836f03fe1ef40dc931706821cb40138ae700c219cc11885c52c1106e6ae9831106de267413884648347439c0b1836f051607fc0d1816321ce158423f81930516232419983c283270a2c32381ff06de574c18885d708762b542f981d3039217541cb86990f1215740c988632c91065e345823882d3065c85941638ac205e40b190e702d203340588295072a10441ab41938f6613b43da416982c605a406690e70ac205e414a819301620fe4197838b03be0e520b4d0e7052a058c2b081790ac2120406680b106ad058e2b081790c0e439c0b18311295e0e1a0b1c6070ac205e40b4843902c6579c31086d508be136c388859f1261058e06681630ac2439c0b4945f0c0e06e423f9127231e414412484e309072f0c6f58bf0887303342b090e70872181c0b48377041611ec35286d505ee07ac0eb95a105ea41448939143221616d486444398c0e15840bc816909062a1c2ff81672116033454385610906463c89382f720a2568486482ed028a1ab48a181eb23110916893918f21923fec8c4910b21e64f0c2e9824529b90f0eb2a92ad2ca108a60628bf082d303340b441ab882a06ac0f84217a0f6050c85b41918bca0f0a0b4c1690bce4c7430390e70ac2064436082170d46080c11442c984be2f02114c23303c60bda10bc3710d16185c114419184be191c067869d06e20644101838b08720b2410b423986e208a20b4c56102d205e210bc647019e11fc2ae83710f661754b2484ec82d3181c323816321ce158410b81912bce05a404d856b114e469c29a41698f1215741b895ab0f661a3c34581df0e8e052c36b823908f605a404082a5015506460678371071606440ef8396842f439c30381630ac210e4af382170cb2198a27ac5510aca13d42d046638ac2026c17b847b0ad6136c2cfc8a7234e15cc2cf465986224fca10bd0e70ac2181c21c87890aba0dc43d9868f0d161d1c10b814b034a08e426388628873191c067847f0f1215741b885d50716064443183112cba55421cbc2032a610bdeb2b82f701ca03747b1435786ae0e5c21c903a837311bc23381b9194e37ac6aa4191819e540c13840a983fe02bc0ff889b037e064497280a888cb0dbc14581ff055a478423281408c9f193c1b684b70a4e1494698464f9b0a24a4656464b83fe06fc45c80ab25ca066a324cad5037e02a207dc06d01f5191e0128dbf0c7f18e4a7e46098f12182231ec5250a4634e231dc5bb2c3d18de82080d51fd118cea548c9e8c47162c8f1461197ea52345e145b584860b9c46781b68a6b15cc2da85b283db487c0f685eb03e907b60fa853503d9026e2338d33013617ee6f58c90826f4b5c2d381368a8303145f944e3818a2fd209bd647026d0e5e1ab905082c7058c876439188de354a0d1d5d901064d040d1823086cf161c96d41c382ae48b20b1c4e321ce058c3038549041a4cac1cb94771d5a55eca3d95e70d92158424187770ee6)) (q (ReplayFast.packedGroup 6 0xd44051409b820a053c075809b0fc10e4609683072a490e0ea2692c682e305c48d388430501066633581990b221a5c2f04315908614045fe415f861247240af40458a9251240224023862a3a8ca368507004507de81093c8831318640d281f6830f061c0c4883686d70a0c1a988d6867f121c19f43338f6a1ecc9a585ef2a061d44263949a8583480ca10870101a21834329865f29f60c5c14d962d033615dc202400980124dd2124c70901a108ae12483c8830306041f4422783fe1e1caf3940d0456231cb09850f2c92089a137d4212406170c29d878706de0a2c0ff95d303461cb42a5826f0f7a34da11bd3c1046d0926214820684731ef416042078be2487c136410b82aa14aa075c207271d026e27c91b280a3026c02880030ac22274876957b09dd026e2b0817d016e0dc42b0800300aa031c648809b29421ec48d388a70721026e09794a909f2149c1da8d5680a302dc0018561013601f40858051027604bc0be80eb066611fc86440518216000c04d80b7018e15841b5854900fa1e243ce813b025e51dc27784f3249a125425783d30562419485d8e4f006e0e9c84c885b0f86014472490b280a351dc72784950b860554999820b2262089c810862f00a219da085d0e70006026c03e80c7027604bc11c810b19220bfc1c1410b8472092418094a90a4e355a04dc09b02150dae063800305720dac097839d183a31241d2c3b509f252a21cec39d18fa0c0466c436b992a311466b812d0aa20d0c138409b800604ec063809b07961534097947b023a41941d2836a8797026c64a8c450a6a51ec69a409b8796153404d83f5212a47f4592409b983a026c58f43f5820a2c941808b3887972cdc622855123f909462db8250847330744948c4a8217031c0018b3b0216507c45487db295208e2085cd45192a2cdc0858c448723507c2b5852707210e96082810718850de61b487ca816f031c1d290ed06f2149c6ad80b728fa35640018d4709f204bc64f83b586ca1cd426043a5874a0de429184f921da031c00183b528fa166c097836d09821cdc64943b5a1da000c063807d2b3e2d6c64d43a586f2149c27c8003018e3514097836d09821cdc64e437986f2031c3194379897a43b2124cc9b06563272123c2470fd5057e184834306f10126024815f0856109c1e54247911e4702024c7eb00921fba103c1051abd044e089816a8217154412440499112109200cc4930032004c898804880a351dc32980512655031e2b0817d0a4a081c233854d0aca229c8d3824700061584063810b074a05e499594770b8619dc31582150ed655b21d2c179265653540b780bf0b2a1a4c75182932c264d8c13642078006022a085c0c7000603b429284670a9a159445491af0871031e12384670ac2042c1cb80c708fe05e42a4932b28ee081c3b582c50c72033410a95ab20a219fc1398b1905d9031e2b0839704160dc4233800302f2031c99594770fce11fc27784f3249a12bc24a83d305624584727933321e50e5eaf381788217091c87681550216149417a84670a9a159445391a72942329c1cb83f482171584085841926ce0e92085c10b0a550e9629282f508ce15342b288a7234e0e9429284670a9a159445491af114e469ca6a8bbd28c62fc21d2d4d517e50e5e292854d2a860c6c5014111825e4322075d4770a921e742e180eb0221031e00185610a9256ac3ce9477045a031a1a6c5ef07690b3e0d08230848f439c23290ed059e000c03e84f508ce14941cb94772c6e091a167c34d000643b403e84f50ac20b3c23383978a4a1534a548580869b000c876807d09ea0e9429284670a9a159445391a7072e10ec09d94d50a420a3c1a643978a4a153423385651152206c5b48c75072e280a21dc5250a9a119c2b288a910362ed46d782830c8a02841a5919f14050e96876800300fa13d41d285250ac24caca3b86530cbe011421d805109dd14a60978150874b14942a684670aca22a48d783a489eb000c876807d09ea149414a963506b2280a27ac4f50ac24d9a27ac00321da01f429284f502760a54290c54d0ace22ac3f288a7234e04bca54816f18520c340a880d9215113d629294a9199913b6080963a88cb119487644bd80060b0c03e4465800601f429282c2887706ec1a6443799da1cc464142c386da280a0ddc3691405000e2b0800302f9026e29494a8800710ecb1b80030136018421b90ed08ca1544199856b114e469c93782c3193e22fc0dd446589ea149ca548c98886f000c20bc5fb1a5d06ee23d8c9c813710ecb1b81bb0876157c04d436b86d62cd20ddc43b06de1ec40dd42c3a4de2db211ccc1d279e2c920ddc43b0abe000c0dd85510ad6229c8d3926f193d06ee21d90ed00c2000c0dd852304724caca3b86530cbe0b0c31e8deb19250b0e110804500a108e62938d571bd632720ddc00308c902d62e285c90f350146149836f00a206ec348860f03e209b4135806525ba081405a82b0800715840be85510a4a119c2b488ad0f92000c2ae843b04720b0c32282830ec21ada161c06105850fee23d817885871544292846707f508e62ae946d0a4a154423385210ad1000e11c8333000614942a883c30ad1000e00182390a4a15442b488a7234e53d406089072bca049c095924324de22b43e487d9115221d440d87570972105c05085210c8a0a0c21a86b9043a) (q (ReplayFast.packedGroup 6 0x48c0b58be900aa01d45f9416b867e048e028955d0117022c5f7812306da022c0b582f5033210fc23784b70a8205945ab41998332048c045947b0905066604580550aa22fa44d18bc282d711bc00b8123811602360018bf48117048c2b9808b104a1f5404691a7114e15ac6b584db0941048e04588250faa149c6be80510ae61ffc487808b104a1f5404683692822048cb208d7a8247022cacf88250faa023427c947b0ae6469c453858d0ffe243c3fd91f90ffa208c06283690aa2000c244812f04ee07ec0b984be811b148c6b0408b82d6000c6bf400d825e0012001d0e707ea003400184270ad6229c8d380338c06307a006c051006600340cc80030116114c2b588a7234e180c654408b80a200cc876847b00fa04bc7568003061a0e9409d8ca716de0a0c12740338066106401982f50efa003402881ff05160234293834f283e22a48d787970c72530c045408d80660bd43be854d00a22d1ca908101212a32aa019c00d2c6e00cc23781f3011a149c237855102ca15a445391a7024507ce019846f0ad6229c8d384468247180c5ba403380060ebc1e0400d8246015401980030ac201441fa800d02f2157403e84270ad60de4453412383e611bc0198051001a03342ae856102f201f475682af008a048c2b588a7234e52845e141f38066014475682af0ac205e4022800d0aba01f4066800317de048e097803300a215143ce800d0aba497400181bb06d213e478084c10ff6469c39487e5114e08542b5934b263a0bac22f81f300f6016429482b50299022e1118b44806700cc02a808b0006048c0b58c72806700cc20c803300c203b4001825506560ebc1988bf084ab0184076877d00a20954237856b114e22ac8d387e50efa15cc60a8b1b061a13b4a90425596a230446d683692a420c3405fc10104f100ce05f86c901da095429383eb0a4e1534019833116ad0fae001941f114e469c2b98bee8783000c6be40bf800609541d7846f011a059405f43af844635ea12ac0031afa2fcc0b5c46f0b0615aa05fc33116bd02361f5946280070dc43d88243000643b4030847305321584028866907f2078427786d6800743b41fa856100061a4c2af82932c2601f4046805118b2149ca0f88a7234e13cc05f816e811b43b4001855f00fa0a4c349856100a20234293834f283e22a48d787970c7213bc369408d80063a8c394855109b9000e87683f500060154046945f0cfe141c5b1408d80fa146c62c4003a1da0dc41d7945f0aba19fc3d9872900060f042a8808d04822f32046c5510a0e09045ba4003a1da0ebc1b8855d0f661ca40468541000502362a882411995000e87680030a8e517c0cb86610b160dc42ae87b307ea03340aa830d2092131c1c486090c2e095436b93db011a05aa1d7c0cd00fa0ebc5f8832b17e50ebe1d78d810a37149c0dd43af861a0cac062904907120ebc5cb450784ee141a287c8a7234e528465345078ae603141b4838289eb528465444f384da075436a84ef88ea13ca26ec241195512f63018c28886f10dc67a8735190912d634786d4801f003c16d43cb8f460f2a11bd3c5046d10de25c8436830323540c044958a5e5752160d4190581119e1af8466844f5574113442980aa2efa045c2af01150e3e07e842885c3155c1c7426784ca192a054c26701510a96170811c84a3055c152418d831a1eba01ac03504a112265d79425176111fe5d99425176d02d6aae80b50765119e1b6836917ad00ce237803284ab147412a40238562008caf992a888cb1524a3b86530175008e34980232875114e2378d7a888f180c655402b805606721fac56102fa0abc07a808a831707fc2238657031505a60b483f48877432421ccbe522850f4618783d08117022c02a812f097204ec06686d0849f42a41c490b282e74b3412740c78846031a045c17301150cce8118b9882e7439c02a817300aa0ccc001955d0aa248cc8d388a708571f54293858d09b63432199c0550006557419f4173866605ca19fc33f0fa905ce066856102e6136c2508481018a4142199c56102f2088419987d50a4635844128d668667000c2b081790a8e537c2ae86c906e20cca0b9c1730a4e0da419882ed290105ce1b48551018a05cc8d388a7080e359219fc5270a463592121d55d00a101565de805500a210ac2a88855067e229c203824317f61374601433fa34e180c5e74055a1ce014402a833f0857149ca548bc2867f55745f9424d8622581a02ac05121da093402a8c0f182a154423788bf0a4e15a45af88a705ea469ca508bcc80ab015417a94892a42153421c81010ace229c45491a7110e52845e7833f178901562b0843b00aa0e94215443f8a4e2fca1d2c12f074910ee21d84db08561284a438602887710e4a54842a8873149c2918bfa88572f3c5aa8165179509365f8889d0aa20934203856b08de2fe2126c8a7234e180c1268523178909362b086110a8a093427744298dca0ab2213c46f18a905a62bf8168884b07bc21f8cde883711ac61a43f59ef63e6c0a28f6c848f091caed43e986220b7a1e5c4370af10ede39a8cac876b2d149f78b2684ab146c12a42f988a612d4244841b203d090e2c6857d17be13a45fd423f825a0be40b68243047e20ca08cc007023108de65782368047008c2fb826c874f0db4398845a873b242c3fc83b6829f18c40cd40a383f6) (ReplayFast.packedGroup 6 0xc44b0983170046155c3d181b502f20c8c02282d6836b018403bc2bd0429008e0da817900460c1403a8077058d008e0bc932b0526089caae850b0abe493401141b5853601d41d28205041a597c0e2830503f607e41638179008a05b415095e70a021fe40da81f2874b04b41d283fb060908161028060870703141124205853603340108225018a01d40bc95e708f601f409d8301201a10a413b82ea83f303140fd414f86ca20dc0fc881e81270814a4a809304d2477c8f0814e840f081c9c3437b9b5e5024663433b8dee1be46c743278bbe4d42075cc55020a03aa036c06d0ae212647d2431588c611b469642f9a0f6051485b42f3a1963ee40a1908c84d70ffc9c640f384d60c9c27d80f282cb059491c426b864e09ac1f183d51f5109ae7d083dd22a1080619d820084970c3413c42038ab60cbc0ff820308964f52075cc5502122d2a04dc09b09ee03aa120c48b091e047a119c685195907861e5843719dd06ee39883f283630c3c1bd4195825a176418a824a82b30da4062838329a9055e84690cb00df05148a2406d80f615dc22e857080a70a3c6df836f06760a3c0ac81572a2e006c037826b00e201b4012863902aa144c28c91b10b4e08cc44d81792406562c18b81e10caa065426b80530e8e47820cac0ed025e3a1203bc61d008b0bfc0968365054249bc12087fb0fca20d417981b11346429c0a8807b00ee06ec3998045032906ee02281ba80ef51ec17c80458a92023403b8621053601140f843c380c20bfc10a43c18b7e171436b43af881a01041dc4003800611221d2c0031b4d071600181c4870b000c69543798006352a1a5c00317910cfe0018b2a8663000c611432b8006325a191c00319810c160018cc485f3000c68842f580062fda175c00316cd0b860018c4685bb000c62e42d7800631b2163c00318e10b0e0018b72855f000c5cd42a380062ea212ac003169d094e0018470849f000c6bb424380062d02112c00317d9088e0018c08842b000c629420d800635d20fdc003181907ce0018bac8377000c68d41998006341a0cac0031a2d061e1a8830482ff0c0c096835f04f6031412941738ade147a0b5cb3308c62cba0b2c4e52781048e0ff966d23ad039e3a4956e8093041c29784870aaa0122068c45b08b21d6c13c40c78b76491a061c53b041903061b993d4816f3e2488880e11fc5025e13d956280ef000c03b408d8006025a045c52d288d01dea06809680ab15240aa932b28ee522c1fb805480eb000c07340618006329202ac6dd01a101469ed91ec80670d2c24f4021800635e200bc27323b5000e876802100a2000c05b803308621a9400b83f5047601540308527058601f45b189b905c2136c20d4055802e0fd40018c5a80430fd400b8021189e15440288003016e00cc218801707ea101c45987cd066e2d8a010c051000602dc01984310d4a005c1fa823b0aa201541b680610a4e313c6158b6313720a4c1a982e1234a01dc0bf845f083619fc31c802118ad0186019801707ea090c62c40558006005c1fa8c5f0a4652a4614403380660154293801707ea0b0c17a8c5502ca2d8a019c033002e0fd402a8c5928f60fd400b842700c215aa02ac01707ea000c63a846f0ad6229c8d384bc806701542a783f5002e313c20388a7234e005c1fa803280c3315c453890707ea005c9f68c1e80ab005c1fa800318ea317c23782251851005e030808b00aa439c028801706de1ec429394a91951018687380170116090c028836f0a9e137465587330f62360200bc017069e01d4293808b0a9e159c03b88a9235e1e5437d86f100c2153c2b388a7120e469c3c080c706da53d4af294612486061c06081270bb6189c17c4061811605cc00bc08d0116005c653806128f635f2030cdeb1af5005e046846f0ad6229c8d3801728f6111a00bc46f0ad6229c483808d01160fd400b80610186011415140c380c211bc2b588a7120e469c2b094f52bca180ca30924319522dbc4f180c30182049c34186810e56065487984db0901005e237808b002e01f2046c08b011a0bd40918d610a6a329a091c08b06da439c3c0805108de15ac45388a9234e241c41694f52bca180ca3092430186030409386830d022dbc1a581872c6e0d2c6508ca902120c3439586f9032a0b1a046c8830586005c291846f1961022e028808b011a439c1b787b10006088c6c1408d8116149c00190e7011a0bd42a88123000652a45bb408d869e149c2a6941f115246bc3cb8639011a22fc287408d80a2000c05b82dd0119048e45f8d7e811b000c5cc408b8006022c1218d848117022c2b580030785022e001832280ab149c2a782d680a343b4091816b01161a940288199011a01542748bf316ae263c5ec846b05c1015602a8bf304462fc2046c05101190666091805105ea0234acf8bcf02e7149c161405180a201f42b991a7114e048c215816a80a30da4091816b0aa201440cc8573018a1ff43fd91a7104647e4453858d03e6567c27481bb025e13e429384bf02e62e1a0f9c00309d2146c6924199824615cc3ff890f0332567c8d388a70b1a1fec8fc87fd104603141b48551000606ec09784f90a4e12fc0b9847e833315cc8d388a70b1a1fec8fc87fd104603141b48551000606ec09784f90a4e12fc6d88bb7074a05ce13b81fb02e5014625c808b027601441c295a482d7))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5436b82af271632bc07942efa3ca03ca03bc077050a0ea209cc37b02721cc4664412782ce049a143c5d3050d0a6600a82f1265108fe0b394b883e7001c1dc41398e6a0dea08dc399236204e207cc31305322424196954f08e6551403a817509d6139c2ba857703e60c2408d80f90daa08fc38282ef27e90c561e780f281f31dcc3b7860d05be57d40a580f92a51046e196930b0dae046c3b982de86130abc334856d0c1a14da182c34d0f690bf6130825522bd0bd61e983aa85af0f4c1df401787da005a166c3e5002d0b1e2318016858711b400b42c187c6005a15ec3e1002d0aa61ef801685470f7400b426187b6005a12bc3d9002d09561eb801684a70f5400b424f87ce005a125c601002d02a614480a880030f6c0004201867a08020acc27702b102f61ed80bc847f0c4412b405b80b60c9a063c6bb018d08162df83ae83f7508403a41f783b201d20e2c1c50f41057ea7d807482330d8c11f40df8686057a054c373015102ee0098118816f001402780ec80ff07fc1b7834080db0e1c28f405580fe005a019c0b701be36a200cc53b114215bc995877303f600641fe85eb0c4a119402a83fd0bd652940909224803307ec995877328ee14ec450856f0f0e00cc26f86210c2a01b433b93cb0b3218b400c851e80db14ec99594770b2e1b740fb853b28ee196c05d824a80674cac3b981fb09e2005c29d88a10ade15dc102806d037207a49ba9281010600cc3078357062a059c21d4033a8ee18943338465006501b62bb801703f604f4036424b974e1082102c1fb002e04f42bb81eb00d907ee99594770ade1e1c25984ab03ef0fdca5241c58a7601d20ccc5c52519000612980031102000470440df81ca037c7f441618c6e03740718fc4825717d4079c41501e6005a073c3a1002d028e2a9873127f102162528508802f005c0cc81f7009e0214a3d81fa810b06640fb81c50146039c5978085282e061c0958ead170605845b041fb84aa343a0fcc105049507de0e28c350146039c597961b1a1907160e280a30332039c59781f7009e07e468981072046505c5c48ead1a0107e6102819883ef07140738b2f0146343490c8d02838b039c59780a3038a04048db889d1a1907166438365033207140fb889d01da52843ff890f09ce343ca088d0a838b066427384d90a224bfc38582a907d1028e0e28c3501ea06640fc804f01ce2cbc151941900a2342c051889d03f6093c1a88d130722321a051c1f9054655743528199240618e402781c50fb6039c5978c3f17760984619839d01450a8e0cc81f9009e07143f591a7054630fc40c8bba854706640fc853b2872342c9018639009e039c59782a3049e34845f08d01056309f427f42a3833207e49018639009e1fc440e80e7165e3ab40fd835105462f8404e849c854706640fc82058a7650e412a41fb833207e429d94391a16013c1278b8883f31fac8d381f901da53540e28c3501ea2f620fcc19909b207e40e28c370fd6469c10280f517b507e60738b2f1a1a07e4a168d0a83f31fac8d381fb03f1095e14a81a1228d07e607684e1033107163f591a7038a07e407681fba942321a0fcc1c50fd6469c0cc804f04ae343a0e2c0e7165e1fbc4178c87038a342c17e81990dd21bdca108d0c838b1b240e28c8683ef13640cc41c58fd6469cac18d0e824f5924b3040e7802e05d40cc401799a2049c68780e7002e2f62073c1c52b1d005e00b80e70546563c36f8d0903ee1932073c2a306e607e4ac740179702563c15186df002e2cbc684958f06e60764686828506be0d24081837f1086469c67c810b02aa563c1b9855b03fe0ddca9080b103f63f0c19a928b0726039c00241fbab1e156ca2987b2802f563c151837303b21b7c1bb81fb000a0d7c1a3928b0ff2469c4218abd06fe005c68f41fbab1e51cc68582b109b207ea158c2cd190d07eeac794731a1621148d781fb1d7e340a151cd0f024f049c15142af8cd21952151cd0d06920174643402f861e00ba093d58f024e0952149d09121261d64846426196c2506462a4257871a341212acd0b049f37ac643423d920e509426c8004841319142348afa840b03141b4816d03ef04b4643412786c20ddc093834306120df442191a71e020812095cc3302c233ea093d4fb186902160ba8256805f0d241b0837d1086241ca308557234e53241388845235e1f6c8db94ef116a3aec2d786eb005e08f40958127010a1cbc31385428337489c0088013100d01463c780230aee066c30f86cd0f1e008c20282910582557427381770ca61e3c011941929f61e1c0aa932b063e1c041ba81f705622e9c104805083ef44c40fb419b8f1e008c0cd86bb0ee643a2120d05920be0374800419ba84214ec37f82410e021c343bb941929f622bc36b819b0849090635e82238f1e480c011420589c200120fdc37303f3076468641f389964b420e2c17f190d06d633d86ce812301c4871407798aa0cec6d686fd1b1901160488340806700442a4878728ee235432995f308420ac4120851e804702340be824f00465574022807500ee00cc10a83970aae06d4a3d89a305e906d62ab926f0ff251ec13089a3055d00ce195834b066220643fc87db1036128c19f95e728ee0b0c31c803280ef008c02280750aae5574030926f0ff21f6c03b822306f20b5c13084a30546579c12a4045ac26) (ReplayFast.packedGroup 6 0x53a08ac2892a21039eb0294f4818300ec8f340678542030201ec35f02e1004600880551f59004689f8011210e0514860806725024d0401f8ff121e20ad40209157007a15dc8ba82bd01c645ec0f4911c807b05e403a82e101ce028416e811505d5004601e934726ea0044826932f1fe2035c9dc9174835b52e49a341a3872a2e2c04e8b32813f03142718b1717c62f0cac1809f0ff21f6c9b88ebb16ae50642a0419d86ca52b207cc09d013e34bc5c5805101f234c4b0d8c40833704341144141825a362a08cc0230282089403a811882830e0c066817d028240ea036d1452272095489f40178936005a022c04500d906467f1911101ae40ba0bdc19b0b260f22098c0371182214c402950b05e9049e29c937681b30b0c098405b81ce3faa01dc03b04be16fc30b861b011a016c0eb921f0183049c8b0405b84be036401d86170c3618642e090f30b7e16f42d291612216534c01c819d10061a7c0bd80c100b6209c11d933b027e45d202dd469231e033402d905082f716f48c885bb231a170487981830b4a47bc8c785df0c4e113436c8623232504362a0848d106212c2078c5e30531036607881a301b103c62bb80d880c7018c0c840d982f607540f5803b0b8216fc2dd86170c3643cc14980d9035a071c401869f0389036612b803b03d616fc96c80d9042e3e7a06cd2d901b2186c02a40d984ae170401d81eb0b7e0a4c879817b0b7616f47d88fb51ed23dd40e382130576126c07888090c0a1f7c06c92170219095e13385c1007643cc0bd81eb0b7e0a4c30d85bb035a071c401869f04ad06b60d6915a84af05ec0ea81eb007616fc30b861b038b071430d8617007616fc0bd81d5056e43fc12b9102856f52ac15b882704764cec8ba42b7861245720e2cf9f1f4e3e0c0e2933b0476209a133c61b0c324cd42df85bb0c2e186c2c3826708ae50dc912808d09b208fa133c61b0016099c0f3864684cf186c195417b83ce07ac01d85bf0c36186412f91171d863e34762826725b2428c0a1906f266a0cc42df81e703d6186c12f803b222e3e3413392d92146050c83785bb0b0e115c0b39437244a02eca5c831109b205ea12fc5770347185ca2e40d9884607540f381eb007617042dd86170c3611f487980d90416097c0d18de310061a7c15f8331056e0cae2c4858706550cc62c485871f1a095c88d832ba86e4894aa484c4857f186c30b803b03d6079c06c863b084611f42c3853d0b4e4894133861b0c2e108c23e81eb0b0e079c31d85a7244a170401d90f30416378c401869f03aa16ec15bc1c51172209a0e2c1c51f4e3e0c9be8fb2838b095c18494ab220503662e0842308fa43cc2dd85bd0b0e0364874842308fa07141ae821304cf3e3412b911a838b1c9c91295f30ba903668908fb1035a1c9c06c904e835b45bc12b8fb0818300a4060882680770cac30b861b007604c61638d2c807716fc30d8587007604c49c380551f4904c601d85bf0c3604c488c81e9054104c601d861b0656185c2dd85bf08be115c2e080dd01ca45a40988b9304263df49af901a82630cac30b82730c3216ec2df845f011a186c6bd8457012a17042de80b123a62d0c6be83551d760afc3fa87e3120a4ffc8e88d6118aa13640d680ed05f6329c0988192807718642dd85bf08be185c195861b1af6115c2e085bd0b0e169416082530076037413381c506624e1c8be4267a1e24e1c3938f5c838b02542118039042618a45c9880b0162474c42c8b431afa0eb4aaa93fc8077186c12982c10c3216ec2df845f0c2e0cac6bd8457084617042de85870b4a071401d90e103d23dfa0e2c2c1011a4e1c1e4921f276a13646b081c503ce3e3a0e2c1c518aa1be41868f98838b07146be8ca70dea3e647c282e71ef100ee01c803b03ce07a47c98267056e4ec462a880b038a21646be86f5075900ee7c581eb03ae00ec940910f21ee42841738ca686630b047dd432b8c360b0a185c30b294e19e442184f729950c9e7b582611ecd0c8e193832305820af47cb4327a26a3e54166914086473e441279136863f3e6c89c82c122850c4e86182c121710c2612b82c122e10c161a38d3a85ff13d46b642a18542094c1518fa485433eb4160915684cf099c8b98fb504ae457a022c0450a3d0a4e879930900723e7a133c26722a60a8c7d1426785820c2209cc1390b09090e181830f16e9089e18287b2836b078c171419380aa05420c5d141226a095489d414f80fe1b5a0a0c29b0119049e7db825722e903ee125918880ff11e40be80fb08f2008c3c7829b00fe18840a784752cbe0a842af86931d4653fcab681b481f70a6c310814f08f2049c066838302820c5c07d4141832610447af412788f20dbc3d880fb841a00846f5806080ff18840a7847908ea0a5c0d1831305fe0dbc113818b0f62090c0a086bd0d1a1b1412f88b92bbe04a4b098267024e01fc0ef820d15aa03ecb3186e31f1e42a40a182928487485c12142ff88f2053c14b82a1870655920c9d02f00f6051c0a481f5201a5154802414f88f2018423c8075029e08520a0c36f0282064c2d8414f88ea11e417f82a100460d3c18f831300ea1dfc139838502320894298836f029e1d9218fc31308f201d401182150232089437b836f0f62083208cc77f00c208541e182a1069e0462189c47902f90c267d582531f69092612481fa855f)) (q (ReplayFast.packedGroup 6 0x3e4c1308f96831708ec0c54251a2c2455c1309166847b09548ba423b8476094c15e913c847744dc1309132810b011c8338dab010a113a11cc6a11c1d03c63ac80f083e7489c1e4858703e508de205807283a341c41de81e903a20794844906d20ea08c42f28041250241849d0881510c204bc03142318462098415e907884634214129907c845f0c9c7b4422b855209847b44225a2f6093c7d6421784c2432a10ac3d119c60c1c63f40f18db203c2109c5e700c108360dd83b6840742ec12990c883eb01ecb28824f05e5072e0e581f5057a094c8bb41f5a2a609848b141c9839242220f6d0b503b3098485c41d59faa3f641298fd6839b3dd47b882bd1eed072e8c282fd22e50726841825520f5070e0628be2813f34bc6c08d7b2c2e2d12010c09f0041049e0938020838308f40104019803200820dfd205004102de05b802082cb059401041b9840600820d3c1d90041069626a802082ff05fc010419f84de0082014c029004100c60188020831f16740104181830200820c4d3d50041061636f802082fb1444010417ba84200820bad4a5004105cea0c802082c74bfc0104139a59e0082027c04f004104ce932802082531564010411589ce008207fc4e5004103de27080208193137c01040a989d60082049c55b0041023e2ba802080eb14f4010406d8a76008202fc539004100ce2ab8d70804f15bc010401d804214e42f3931d0ada1a7200ac021002a14f416a81bf003a1b7c21880270ab200cc02f95f10b321e2c03684d904a2047a036c0210f1616642ac84310a7a529412880aa80bf187c0cf873f00bd00ce0108027003a506400a81bf05aa1364270806d0cfa4dcc055811f2949009e010801d086200540138185039a072c2bb816500e9009e00a801d004e04ec0df80ab004250640df828903fe01b424882ab25ca00cc07f826503ae0acc36a406d8382052caef81cd00bf22e4094403389220aac37392e501fe12cc132867d0b96187c3bb8502804f008421886df038206fc14482d503fe05543a787550f161b8c1a082650d2a020c0b18174803b008400e84e10042007400a81bf05120b5401384e709d647940418189077206d40334027802a00740ff81d30392075411880b1004205f4275857705dd007600a81bf05120b5404681ff02aa0ae418c801d0066017c28a85170682098c0d3848f004d017e010808d0512007400a8319038206fc16a805f0e9e188c70f84d909be0ee4030806c80bf008418c82b900be04ec90d94a52a42008426c84df250213442bb93c500c203ca02fc021004e156426b84df010607b2019c021003a00540468319057207040df828903fe14f40aa832d06720e3c01981c3003602ac049808f02e500ce010828905aa5294a90802709b215dc26f81150106018419140278272001200ec02102aa14ac1c7801d294a51a4010855b0f12218a00ec021003a055429583730ab616743c48015037e0a240ff81c328a602ac09187b6803b00840aa852b0ab60054054952128a61eda00ac0210aee005404681ff0512007415c83190066548401380210632137c02c4033811a007418c82b90512005499b8032804f058c18f401d85120054064801d004207fc01384eb09c2139c29e80b129861154152865d0a2a08ac07b805f01e5007601081ff0192009c273812109c202342758289002a00740338021237a0f3c1578367266e475a064c02109c204ec27584e705120054a9080770ef20abc06c965080ef00842708059827605a2013c02109d6139c0be804b016214ca00ac021003a023416a8289002a13ac26f8081082213942098319000a04ec0f781a500b2009c5d380c904d9009e013801d0cfa04ec046800506320ae40ff8059023e070c1b9874f26e604cc09c405980420c6415c94a5045e1b5c02c812f213d016633e8077025e42ba00ac02105120b5400e808d03fe082c9ba8083250209b4134806b031e54840b1817b0aee06e418c87710eee077c3ab84e100b200140fa820d0072378c207880304a61a7c85f9105002a45e2106d0b922ca12ec8a841f583ea0834130812f2169083609790b683eb0af412a812f2179078685b90bd04aa430a0dcc0210aee54840ab80110323098421d406d857201b20c7c02106e60cb400982d5011a047c04384e709b212a425982b906321d3c373806d007604cc8f7417b83c6031caef411599124f04aef40c380d6438a00ec08d003a030c18c811502f600840dc815509b2137c04180130242529400c818f28ed05ee010808d06320ae42ce9419000a0a2409cc74f027605ec09d81e1027204bc142909e822b008404680c3063200740aa8019022905ee09790b0822b0a240fa40c3832205ec01080c30be251f41e282d5047204520bdc0210322030c2c8801d28fa1e1c29e815509c215bc0bd41b58aee00820c8c021003a51f409e94772842506429e82c509d61dcc23e80f30372020c0098121031e52920bec02109ce13ac11b4175804215dc3b784eb0629046626c8020811b05d40104075a41a03ca030c03b0c49013630784b48047094c151826122723e6c8a292e9261e06d2010c191023201d40be8377011a083410a802300c237ac18080210abe01320c8c17d2c6e04620b0c1610321071e02a82c301dd0716038922882f31e3c0ba802280370b540df801a82e30a6c0bb414f852e) (q (ReplayFast.packedGroup 6 0xa5c026814b0c7200940d080c9008a024c006808104ae472c1fb93370dba31ba040c093065e0804370818880a3032405b81850c42003c07f800d010201447158d87015a00a40c486bf23460d6463782fb017d02b6007808100a2361c0068da301921d42028c0c9016e06140668621008a003c07f800d00fe01b402881f703f605dc347804d065a0d6409d827500521ca42fa80f303ca0b6c0808279014e0c3c18180792bc232ca040c6210192003c006807f0b8e059404080510d1e013401481db025502066d18d87256e1d440144079825e083a022c24d030a03340be8729001e18e414d8025011a024c07f878900fe0114064808f016e01e493084850a3e0fdc1ab40798962041c08480c5162901160c280cd01fe023408e807f053605f406480b7025e4cf4120400f8c42032405b812f001e01fc03c8045030a0334064813b1fa642b406b900e80f301fc36b80c90d9a19fc0c280cd016e0a6c006813b052e01e404080a7891a568a040c303061e05645e6407984862df41838b6a803f194406b80db1eb5003e03f86d702e201fc36b829b029e1b34a7b804501921a3c34580ff001a01d4a3b933700f2003c0408058801f02b4053947721c60b64087801f037a0ec40ed85cf001e19f2087c491055635ca03cc185019a024c3c493bf2262147ca2b849303121b74372835905be0ae40cd9048808b01fc36b804528ee05c2022c07f0dae0a6c006831900fe1b5c022800d012603fc36680c9052e0a6c99b818525a653dc0f280cd05f6089c09d83590336401c7b181432029011603f86d701920a6c07f8185001a073c0f28111019a01e403a815505f602dc0498789063205d4080810f059609e41ac818928ae011203cc0750192049c09c83f1063204ec03c8112822301fc0b886d681f320c46c240e780920442054d18123260a8c7e0404982d201240bb40518492088a024c0d90092014405482c7082e34c43ab80e70ff21f6c07c8eba81cf560c64840a980a2012408a836d1e021fe43fd87ff0fb620d448780a901ce5724a088d2e81cf34c46c08ea7063a1fcc655405186da05a40b580c9167e0e343ff890f282202a45a2404982d20364028804902d62d140648b3f074e03fc59e404980da0364a06805106da1e040738b8b172a0b1c0648b8f009207e45c6889d16c5039e06c806d02d250340d1845f06a2039cb09831102ba1fac8d3838d2b06328c64880c9058d0576753815d020a3102073c06d017250340d1829b0f4603342ea807b00420d44a7a80e70ff209dc3ed8ea717c505a60b4800d01920b1c20b4169811a01f40b4800d16b6338a0b4c07d0aa603643528361001a04bc94587f9234e1ffc8d78843121e50c46978a9902d236040b98b95035708548fa41698a620e6c266957d0e4210cca1740d982d2036405480ff019235ec6b08d6b0a7e329a0b4c46901b202a407f80c91a5e3244693853f1a5105260278176822b032407640f7836a462203bc1e503321b5a006c1b5001a1de405480f7022a01dc0a4816923123edc16681f322c105a60c581f302d1062e16082bd1f7105a67d2824f22cd01de00680a9036a1de412a81e5001603dc08a802704a201dc11b80410b16020c9ba8013062e0d5c2498e01089d01de12a928d04a100d608381c8801b00d40068076806b00d40548e10829303dc13540eba1920af48654077815203dc01a8077029209ac0da81cc806b01dc05480eb036a0754006c03501ee00320afc1e104be076485a40eb80ee02a40da80eb00cd04461638d3281d703dc1cc80a9250101de0da80eb006a02a407b8077000a09540209281022204bc10b90c0828f3384672864316f101de08a930f040a01da075c0f7022a02a40f94035815203dc08a80eb03e605a401a822f036a02a40a381cc829303dc0549436828f00d411781b5015204540a4817b02be1dcc1918145028e062c2d48f65057a3daa0c5c08d0239052607b812f01d903ae01a81b50152019c01a822f01d602a408a84cb006a08bc0da8149109a023408e82a7253105a607b80a9286e00d411781b50152019c075d30f02d100d605480f7022a08ac04681ad035600d440681e304c500d607b80a9045606ac08a808d035a08bc0da875703161dcc3b7820503c6187c0bd80ed025e07b407590c520be42dc87990c70db2126c01a40eb81d6094c82d41eda17a03ac82e41d5840643020c5c0f7015208ac0d58115011a06b411781b504ca01a40f784cb047607240c595eb028a07b472781d484cb4d0404180410392062c0a281ed03ab07540f082bd01c642920d5c06b080247940d5422b815208bc0da80f7022a0a6c14781e904ca0234115826b0475099604680f7015207a408a81ad04d6098e11781b501520454389928d0392062c0a281ed03c2097e15e8253217d03ae16180ea847704740e4818b01d6051416181e0845f03dc09d422b81ee045494692e90b16161c413877b02661d520ecc1d903c107b60e482f9028a07b20a4c22b045e16a40a18149054642aa117c22b047616a40a28f7704c23dca115c22f045642141519088845708bc115824f21050946118823d84a2094c15e917a8463458411e9188839308c40e441cd839a0c4c166824f216d02e6aae940d0171095e049822684ab095c112c22504aa0a8c7dc4257a31245d41548fb684ab0984112423b9f2a) (ReplayFast.packedGroup 6 0x4c0c86080910186405406d8f7a805b059c07f8043257a02ca000c45f01d6432c1cf8025084603240008f7b01e600b406d901501220a1c8674001804a108c865845f01d60ffc00090c0804b002406c400388163dec1f890c100ae100c86484092196011421180e11fb6009486686af000501162058f7b008a009c04783f12182015c20490cb0806432407f80c91d0a3a1c0b290990b5a036c9b49015219e0f1c28f8f7b01c203947ed95b9008e09741dd927f2ac1011620190c9008a038406d8fdb255a4052022c04b004e100c86480ff1d0a3a1c0708fdb02ce158a01dc4fd092900d603e80ed01762274a5c403182ce130a015c17b01d900a603193108047450c011913e804316b4015400f8182084c0144009804200c40048d71195a003c6b3853f00b90026010803100ba00246568307001e359c064808d1692041c02a812d07224fa41a88d8502e62e62018c00f00120a6c02e8757036a0114099817d009e13c40cb813f0782093401d80310cfa01640e54031836a002414d800f00ba1d5c02284f10266065c1e0817d027e0234126803b023a313c01a8b20801f002408c80ff0062024ca368133049a02dc33f800f177a04bc02a815929aa2d8c3fd84730fca0e8a007c009006205f43948119011a02dc02e830d001e026c1808b2680630464010805d1ae200c462d8301195900c60048119004235c4097805d0eae03d43a7820d027603342719012803332844188caa801f04bc87540098032002408c8cdd0042339c0c28bd3001e015402e875729aa04bc3fd87e5042a0542004c00900420064673818517a6003c02a805d0eae085463f836300622cb446a819b033a55340a04031803201743ab802119ce003c10a8cdb0012015450483552aba339200cc00900320614007805d061e05dc46a80cd009204fc018802902320d6c9c08055021a3d8a024c019001e012403d8185036a033402e830f009a05dc00488d5003206142a0834900ba0c3c3ab835b06fa211c3f28151025e01f408c819a809300640c281b502ee003c0498789009200a412a8155036a4c74033930f010a05d2024c019030a06d40bb800900ba0c3c0078729009217f40338767261e23cca9087cd00fe0e02024c1b5001e095200cc17700ba0084187800911aa36140538081023201f2004c05d02ee0124004811900fa016c00c80ac80b706d40bb8185019a012400480ff023200c403e805d061e006402a804d10ae1502026cf6320a24124826826103d6414a024c1b50042339c66a800f030a0b1c0668100801305dc02e8757061e0124007818509e203340c0835b00aa043400482371ec5012602e830f02ee00846b3835f01f20066010805d02e6006400780c919ce2e643a9807c80334cac0b981b502aa01743ab8049030200c400c813b00fa13c409784af02bd012602a802100ba339c69980e717320c3c050834504fe1434b13402180ba00840248b5b01d901260b9806d00420134aae80b90092068c3d1805d0eae06d43a781bb1ff1008602d804d0f4606d408c80c900aa01c4036817302ee557405c804903463d6407481ad1f9e0084082810701ea313a038c11900b601746f58ca1280e32aa02dc04d00ba155c0388119167a016c5a38321164d016e02681b502322cf4064806d02e6557405c80b500922ccc0d1805a80e3013402e8b5b167d0136046805d009a04645ad8004809b01341b0805d061e06d43d180a316b601f4064805500e601dc0048071251a066410285870b120f0436682910d4501c603a80c9001605547cd8071044a13140e28443003e3d8a038d05703ce5962004c1b500ea032403b800b02aa00240338fa50316131491881c505ee3d8c36180710219002600480bf03d607a482480dd222902fe3ab81b5047a04fc9c39381173a1b540f284ac80ef06d48a18fb703d6079403b86d5270208c2039c1b5009a01740518b5b00fa032402a8361061e01248a18fb70aae0b440f580730012079405f82070461028e026836100ba0c3c0aa81b511aa4cac09e801900921ba4051807d0192015411881af1f6d0136026805c82031234828405d801a01746718101011a2d12080c1010212043c08887f9020a1f6c62b8ea7113a34bc6c0947f1d76163c5ca41118202043c3fc87db1d4e46dc697955d1b01043e08481191ada0e340b78d83030a08a2084cd630202576c3f591a719520bfcac1819d0252360ca36822882030d541a88d8102e62e5202ec05d1b0606145f8817f19510176080805d1b0205cc5ca836106ee210c0d54101a34e560c654405d8692017465440bf97e60fbc5f4402f815a2a246b88cdd1ade00bc59f40ad814e2d6c67340a796b6215c6c2408185d2359a031c81510c2018a038d21f00e20a44136407f80fe2de413d8b5680ff09fc13b8bd280e7046403940598df21bdc6b2405199c601366f58c7e804b322407f9330801f0034022802501920c64007804d0d7e00a43948093004a011407f800d2ada05dc02c82b9030a014202cd32b291606a2026c621004a01140078185001a01fc066804d03de393c15c8160809b0324310807f009a1b5401280ff030a487486f812100b101460669049045215042588687091900960648045001e061400680cd016e0094332813b00a2029c066812f10ae150480a4051819a01e41149014804b023c028800f00fe)))) (q (q (ReplayFast.packedGroup 6 0x48cc41287ff121e0084a03942500e2009e08c8040804320947568034803b0154083814c8023014c1bb817700420074006805300620a141bb80111d5a069c0c78e8b0452019481d4011804200740068ead0022009c0928058804f003401880530aae00f45ca402180a60ddc0108005001a00c41af8d81004e2e5404581191ac5009e0298031050a003400e8ca9053e0134114402180a60d7c0068031050a4a2c8d3884306fe0d246c0401d801a34bc0298031050a003402d8b4500a60d7c0188103001a3604029835f004200340188285003a2dd414f8451018a2ed40c78b5e803b00c4234800d00a60a140138049003a23743e6919d195101260068ca900620034029828508a2360a013c053001a0d7c018805d08d20a141bb82b9002a0e0402b8049109200143e48027182e33340ca8c76804f4cac08c9477051a522c31c9209004d0076006805300620a149958719044618e432d86b70cfe134c03c801c809300340398030804300c42348053050a0d14140864501422114424881b10ea1f643e4821d043e10d4077820905ca060c19481fd0b560b342e9959511820124429880508ee026401086f301bd01ce4128bf0802300346c1400980120042038c0091ad5003e004800e80df00240dc402b801200aa036c0090245009e013818c80d700241764069804e59a2033c009263d0196004829c80c70024067405f801234b2029c053006300340184053801a014c0468ce280a705dc02f8053001a2d146c1882517e200b4b118d8080bf014c0068b45172a360c1a88283013a016409295e50ff21ff43ed87d92bb6071c07f8d6280b30004025807880a7003402780531b022d14a228b9480a70024013817d24c617bc1b88789001a06e4031805f008a0334114841d0d3a4d2c98f8e330a3e554407e805906e20e2416482ac808b574c057817d0f7a014c29586e32bf6012c02240638012013c006809e80c31b8c69b405d850a01d403687ed02062d4a02dd55b0fb621141824059852a0e2a02bcc0b2515013600a80b1059d012e0648002809316e409840478012051a019c555006501160068162808701f459f40418012358201fc009172500ee0048ca6807300245f7403780122d0a01ac0091af900c60048d7a805b3ab40cf402b801a0692014c0091afd008e002801f825e007609d8000802f005c00f865101c23d8a00bc01f1f91004e18783811092211c43587e50f8e0154161824b02a6005c3b44011a65651dc2e18155000601b43c3811909a21324044862d0cee10f4222806726f205d2005c555025e041c29780d1063600eca92875b048d001e0048ce0800706d400380030002002c0f481e303ae07ac00e934700d6019401180110025008e9a3806500d645d48b090f3224e442c8289575041608440188ffa802300448ab910105ce04bc014401184a644748789107002241342dc803905ce108c06a81b71fe2204411f88530c250076001800b03d6001c000843b079a004c0a2908704a64202009d13f04a644e2005c003000e09440358083268e4d0401f800b08764e040f281d30489002e00380010006094403593472682002c0a28013057a3fb489c81e501c64462009c0070006094403593472682055c7fe81e501c644a2005d081057a4232003c007000606d402082d301064dd4034800b03ca07ac011801d03ca0104041801326ea021c188933706ad008e0018041260e020a00ec01d21e2421c883904d22fe45ec011911c803b007413090512116442c8c890f3224e008e11c9344803b4654829910d21ea42348948e0f0bca4ea2005c0030082020c03482d3000e06d4000801d0046046410281ef04e6002c0c8806f03a1008e001800125d204bc015401d80060104041801305a606d400e81192a02047c006808d042a008a00ec00d26c1001e0018041099604640ef801d0106001c01a401d8006078c16981b5000210e4000815704c2002e8438145227d001e0978000800706d400080030bfa0954003801d1f6e0af47d285fd04aa003400584f10972133c7e0921f244a3e1c98380f11f7d007600082cd049e458409f9193003a38148c8401d849e002c00684f10972487c078910a801704641e44007800617f412a80010b0e001c166824f22c23a440fa40078bfa09542fa85f90be2002c7db8ddb1f7a3e1c7e082bd0d563e9400380d31f7d001e2c38593001a12bc38e84f1076601b411184410989000e00080551f72000c00680551f72002403040038bda17ac2f48f871f5a02a417884bb0051000600081b52191000600090bb0006007400390c105463dec006930f03ae4ba4832909d21a200240f581e3018242cc84c82e321a60ad424b4007803a000c00090bb246250dc00381191b55007600180012176432c12782611ef64e5486040038002000c85d4001803a00041cf845f058207541e68f7a803b00b47bd800107fa430401b90cf00ae00942118001073e117c004801d00864264ad78851250a0b5c06d85e501ca405484e82592151010e00081dd01ca42a201bc025084600042ee93a301ca217c854885303ba56bc84c402d88260006012845f01d6432c1cf80011fb606fc07080e301ae107c7bd90a9202a076c1ff8065019642648608259017a4272000c45f01d6032486585ab00021abc35a86ab219a42a4867822d005a419401b825b213a) (ReplayFast.packedGroup 5 0x15a004c01102ee00240c7800f173237ac5b7400f8022063c00a822100260074673800f1acd007600680111bd60144650800f850a003a009c011005237ac01d4009802200242ab8013000e01ac01c830f0c15004e008882517a60c3c142842d108607045f4800f8192004a004c0cd001e00245bc8065012e2d5a007c007005200e40bf803a80130044004846719ce138c187842d1086469c0b68125009500260088ead004a0324125800e8007000c00e8011004603240008009165a00dc13f811900262cf2004c0230192082c00440218ea6004200ec011000633941a29533002f00140648011006a0a1400981191ac9000e000800b003a005c008800102f2088c5a48037000618e4141824b0586049435c95972bc9007600880010016007400f817916922cf41d380c90085007e0008016803b0044000800b002e05e45a48b5b0232010a00bc08d168d002e046804f168d0006005800102b603fc08c800302364e1410c81b5002d002e0088001003a00840159023003e002c08a402b8022501c5cb402180822e34a228d64803f00443f887f50fb2241400f835527fe010444c8b8c803f00d40158b96803b129c02780210006049400f87eb0fde469c3f295e5003a359a00fc001003e57943fe87fb0fb21f9400e8041171a00ae02a82c3013a0a0c07740218022129c0278001019200ac00581070042061c5c7402b8022359c5ad8d5c8043004401987eb234e49bc0058ca2803f0ccc6b3400f801a003c07b4001a6aa056c00081490002007c01080291a66339c111802d0c7200aa010c0111bd600840318049007608cc5e14049802203346f59055018a2f0a010c0111bd600040168c7e8003004400f80590002008402d96230091016e0148d852c2e34ca010c05b006a00846c2405b80b6017c01c85050051016eb0b80211a65000600f805902b600c40004059800e3354b0b8ce48003007c0ad806f02ee05f409985ef00ce01640968001026e08d202ccc910076585c6554031826605f4ae9828b00da191cb2480610a5500ae1588bf480432094018401f8022007c0108ead006a0164003940700820464022802a80b3004401a940710ae0104017c11901d9007e0108ead005e032400f80ec805f0044006802e80a7003400880ff005f06d400782c301f5008600880211d5a36146569407025a359c0008119027500860088ead004200bc6728035068e0a1455e81b1108603b48d386a9009500be756802100220d542ab815b280e00bc08c804b19b60494187827080433ab40109623002201266f58caa807b04940c940219d5a0084018c01117e62d6ca038beb02322fa2010c0110aae)) (q (ReplayFast.packedGroup 4 0x40218015185606cc07f824a802b00440bb80030f1e02b43c48009008e2de40aa811729ce025400a86e900d2121409a8c7e802b0d4c3c988bd11f20c943e540138012003c5bc828300260334032848d2075004e0068013001a0044001800916f20d4c66d93ff12021f2447f87e511f2469c141878f008e085463f93eb025a067439481512876036c9044009801205dc0008009006e00540668b17018a118200ac00900061e3c0008015169201140184015802200040048deb164d002604680110012000c003835f10ae0fbc0138004801302340068009001e004e0288ce6801f00440018377061e003c217800b800a211c3f280c9007a012a004c7890012005408583732a8207fc00a80030f1e0134167828903423bb405291d50156031c00d95d903e10026006808d0006002410a800b091a2f4c63f827d025a06743fc87fd0ff646bc3e487e5106a004c10d9520802700440128cd50c82516c29886b90f220c74a01400b801a08540048003001e10bc08180051086469c00581c3033a3242005c011001a0854004878f2a42002c08c810c801700441a4878f033a0c2c00c8117183d00261af836917a5000e0048003006a339400780168013007c001c003000200240058179169200dc5898825005a2c5a004c0090045003e008830f050a) (q (ReplayFast.packedGroup 2 0x2e008808d16262cf48f588ff0f8e05f43949523060e2c9a003c001000a023400380531691001e00880030f1e2d6c017400580220024002803f000e0cdc010830f001500160078011002600240018b7919aa0a0c1b5944111b6092c47c8325234e3c0406480048027004c08c80110026003c001800916f2) (ReplayFast.packedGroup 1 0x80050006023401b4003802200340028009000600040468b13000e2cf48f588f9120e002c5a485570769)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33780 : (runProg 6 (evenMask 217) (s33780,get4 s33780 0) p33780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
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
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h39 h64 h72 h76 h79 h80 h84 h91 h94 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s33780 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,Z7037,(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),(R Z4503 u91 91),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,Z5574,Z1854,Z1854⟩,⟨Z2645,(R (R Z6098 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u84 Z177 84),Z3690,(R (R Z7256 u64 64) u128 128),(R u84 Z177 84)⟩,⟨Z1216,Z4619,Z1216,Z1216⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5657 u91 91),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2789,Z6286,Z2789,Z2789⟩⟩,⟨⟨Z459,Z3877,(R (R Z7596 u64 64) u128 128),Z459⟩,⟨Z1417,Z4720,Z1417,Z1417⟩,⟨(R u45 Z2304 45),Z5760,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2973,Z6562,Z2973,Z2973⟩⟩,⟨⟨Z830,Z4368,(R (R Z7796 u64 64) u128 128),Z830⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5465 u39 39) u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2497 49),(R (R Z5835 u39 39) u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6809,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3538,Z7091,(R u65 Z32 65)⟩,⟨Z1120,Z4531,Z1120,Z1120⟩,⟨(R Z1920 u103 103),(R Z5592 u91 91),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u84 Z2673 84),Z6136,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u8 Z263 8),Z3739,Z7334,(R u8 Z263 8)⟩,⟨(R u29 Z1255 29),(R (R Z4642 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2159 u44 44),(R (R (R Z5680 u39 39) u91 91) u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2838 u103 103),Z6416,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z510,(R Z4142 u91 91),Z7662,Z510⟩,⟨(R u29 Z1472 29),(R (R Z5119 u39 39) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2329,Z5785,Z2329,Z2329⟩,⟨Z2995,(R (R Z6600 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u84 Z920 84),Z4407,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1723,Z5496,Z1723,Z1723⟩,⟨(R u113 Z2519 113),Z5863,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3209 u94 94),Z6842,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,Z7120,(R u65 Z65 65)⟩,⟨Z1152,Z4564,Z1152,Z1152⟩,⟨Z1956,(R (R Z5617 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2748,Z6184,Z2748,Z2748⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3794,(R (R Z7369 u64 64) u128 128),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1330,Z4667,Z1330,Z1330⟩,⟨(R Z2212 u44 44),(R Z5699 u91 91),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2872,Z6460,Z2872,Z2872⟩⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4179,Z7706,(R (R Z564 u79 79) u91 91)⟩,⟨(R (R u93 Z1499 93) u94 94),(R (R Z5167 u39 39) u103 103),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u109 Z2361 109),Z5803,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3030,(R (R Z6686 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R u84 Z969 84),Z4446,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1789,(R Z5522 u91 91),Z1789,Z1789⟩,⟨(R u113 Z2552 113),Z5988,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3327,(R (R Z6883 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,Z7182,(R u1 Z103 1)⟩,⟨Z1190,(R (R Z4592 u39 39) u103 103),Z1190,Z1190⟩,⟨Z2041,Z5638,Z2041,Z2041⟩,⟨Z2772,Z6242,Z2772,Z2772⟩⟩,⟨⟨(R u8 Z366 8),Z3849,(R (R Z7511 u64 64) u128 128),(R u8 Z366 8)⟩,⟨(R Z1358 u94 94),Z4694,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2274 108),(R (R Z5728 u39 39) u103 103),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u113 Z2933 113),Z6516,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z4338 u39 39) u103 103),(R (R Z7747 u64 64) u128 128),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1557 29),Z5433,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,(R (R Z5819 u39 39) u103 103),Z2435,Z2435⟩,⟨(R (R Z3073 u44 44) u64 64),Z6740,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4478 u91 91),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1830,Z5550,Z1830,Z1830⟩,⟨(R u49 Z2589 49),Z6032,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3432,Z6963,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,Z7054,(R u65 Z20 65)⟩,⟨Z1091,(R Z4508 u91 91),Z1091,Z1091⟩,⟨(R u108 Z1858 108),Z5578,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2653 u20 20),Z6106,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,Z7266,(R u65 Z221 65)⟩,⟨(R u84 Z1228 84),(R (R Z4625 u39 39) u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2107,(R Z5667 u91 91),Z2107,Z2107⟩,⟨(R Z2810 u39 39),Z6350,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z475 12),Z3881,Z7607,(R u12 Z475 12)⟩,⟨(R u12 Z1425 12),Z4726,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2314 109),(R (R Z5764 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2979,(R (R Z6568 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4378,(R (R Z7807 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1649 80),Z5472,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2507 113),Z5845,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6818,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3559,Z7095,(R u1 Z37 1)⟩,⟨Z1133,Z4542,Z1133,Z1133⟩,⟨Z1936,(R Z5597 u91 91),Z1936,Z1936⟩,⟨Z2705,Z6148,Z2705,Z2705⟩⟩,⟨⟨Z283,Z3759,(R (R Z7342 u64 64) u128 128),Z283⟩,⟨(R u93 Z1287 93),(R (R Z4647 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2166 108),(R (R (R Z5684 u39 39) u91 91) u103 103),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2844,Z6428,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z515 12),Z4152,(R (R Z7677 u64 64) u128 128),(R u12 Z515 12)⟩,⟨(R u29 Z1477 29),(R Z5132 u91 91),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),(R (R Z5790 u39 39) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2999,Z6616,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z924 84),Z4414,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1735,Z5500,Z1735,Z1735⟩,⟨(R u49 Z2524 49),Z5867,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3235 u64 64),Z6850,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3617,(R (R Z7127 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1158,Z4575,Z1158,Z1158⟩,⟨Z1963,Z5622,Z1963,Z1963⟩,⟨Z2752,Z6194,Z2752,Z2752⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3808,(R (R Z7376 u64 64) u128 128),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1335,Z4675,Z1335,Z1335⟩,⟨(R u108 Z2219 108),(R Z5704 u91 91),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2879,Z6472,Z2879,Z2879⟩⟩,⟨⟨(R u12 Z579 12),Z4186,(R (R Z7729 u64 64) u128 128),(R u12 Z579 12)⟩,⟨(R u29 Z1504 29),(R (R Z5171 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2365 109),Z5807,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3042,(R (R Z6700 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u84 Z1017 84),Z4452,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1812 u103 103),(R Z5527 u91 91),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),Z5996,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3335,(R (R Z6900 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3654,Z7209,(R u65 Z117 65)⟩,⟨Z1195,Z4599,Z1195,Z1195⟩,⟨(R u8 Z2046 8),Z5642,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2776,Z6252,Z2776,Z2776⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3859,Z7522,(R (R u8 Z375 8) u16 16)⟩,⟨Z1369,Z4702,Z1369,Z1369⟩,⟨(R u108 Z2282 108),Z5735,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2946,(R (R Z6530 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z712 80),Z4344,(R (R Z7762 u64 64) u128 128),(R u80 Z712 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5442,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5823 u39 39) u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3078 u44 44) u64 64),Z6756,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z1034 84),(R (R (R Z4484 u39 39) u91 91) u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1839 u44 44),(R (R Z5559 u39 39) u103 103),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2603 113),Z6052,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3439,Z6984,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,Z7062,(R u65 Z24 65)⟩,⟨Z1107,Z4516,Z1107,Z1107⟩,⟨(R u108 Z1862 108),Z5582,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2662,Z6120,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z239 65),Z3718,(R (R Z7291 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R u84 Z1234 84),(R (R Z4631 u39 39) u103 103),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u109 Z2128 109),(R (R (R Z5672 u39 39) u91 91) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2820,Z6366,Z2820,Z2820⟩⟩,⟨⟨Z492,Z3886,Z7635,Z492⟩,⟨(R u84 Z1450 84),Z4732,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2320 109),Z5769,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2985,Z6580,Z2985,Z2985⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4390 u39 39) u103 103),(R (R Z7816 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5483 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),Z5853,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3179 u64 64),Z6829,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,Z7108,(R u1 Z41 1)⟩,⟨(R Z1142 u94 94),Z4550,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1945,Z5606,Z1945,Z1945⟩,⟨(R u113 Z2719 113),Z6164,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z293,Z3763,Z7351,Z293⟩,⟨Z1316,Z4655,Z1316,Z1316⟩,⟨(R u108 Z2177 108),(R Z5689 u91 91),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2853,Z6440,Z2853,Z2853⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4160 u39 39) u103 103),(R (R Z7687 u64 64) u128 128),(R u12 Z522 12)⟩,⟨(R u93 Z1491 93),Z5150,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),(R (R Z5794 u39 39) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3005,(R (R Z6628 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨Z936,Z4426,Z936,Z936⟩,⟨Z1750,Z5505,Z1750,Z1750⟩,⟨(R u49 Z2528 49),Z5872,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3259 u128 128),Z6858,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R (R Z7151 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1170,Z4580,Z1170,Z1170⟩,⟨Z1969,(R (R Z5626 u39 39) u103 103),Z1969,Z1969⟩,⟨Z2757,Z6212,Z2757,Z2757⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3820,(R (R Z7396 u64 64) u128 128),(R (R Z352 u79 79) u103 103)⟩,⟨Z1343,Z4682,Z1343,Z1343⟩,⟨(R u108 Z2224 108),(R (R Z5709 u39 39) u103 103),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2889,Z6484,Z2889,Z2889⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4318,Z7735,(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1508 29),Z5188,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5811,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R Z3049 u91 91),(R (R Z6712 u64 64) u128 128),(R Z3049 u91 91),(R Z3049 u91 91)⟩⟩,⟨⟨(R u84 Z1021 84),Z4460,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1817 u103 103),(R Z5531 u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,Z6008,Z2575,Z2575⟩,⟨Z3368,Z6920,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R (R Z7237 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1199,Z4607,Z1199,Z1199⟩,⟨(R Z2051 u39 39),Z5646,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2780,Z6260,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z408 1),Z3863,(R (R Z7538 u64 64) u128 128),(R u1 Z408 1)⟩,⟨Z1380,Z4710,Z1380,Z1380⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5747,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z2953,Z6538,Z2953,Z2953⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4355,Z7772,(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u93 Z1583 93),(R Z5448 u91 91),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2470 80),(R (R Z5827 u39 39) u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u108 Z3088 108),Z6769,(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩,⟨⟨(R u84 Z1038 84),(R Z4490 u91 91),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u108 Z1846 108),(R (R Z5563 u39 39) u103 103),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2613 113),Z6064,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3455,(R (R Z7008 u64 64) u128 128),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3527,Z7084,(R u65 Z28 65)⟩,⟨Z1116,(R (R Z4523 u39 39) u103 103),Z1116,Z1116⟩,⟨(R u45 Z1880 45),(R Z5587 u91 91),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u84 Z2669 84),Z6128,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u8 Z259 8),Z3733,(R (R Z7319 u64 64) u128 128),(R u8 Z259 8)⟩,⟨Z1242,(R (R Z4637 u39 39) u103 103),Z1242,Z1242⟩,⟨Z2153,(R Z5676 u91 91),Z2153,Z2153⟩,⟨(R Z2834 u103 103),Z6408,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z506 u76 76),Z4132,(R (R Z7651 u64 64) u128 128),(R Z506 u76 76)⟩,⟨(R (R Z1462 u76 76) u91 91),Z5111,(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u109 Z2324 109),Z5781,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2990,Z6592,Z2990,Z2990⟩⟩,⟨⟨(R Z904 u20 20),Z4399,(R (R Z7848 u64 64) u128 128),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5487 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z5858,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3183,Z6836,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,Z7116,(R u1 Z45 1)⟩,⟨(R Z1147 u94 94),(R (R Z4559 u39 39) u103 103),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1949,Z5612,Z1949,Z1949⟩,⟨Z2734,Z6170,Z2734,Z2734⟩⟩,⟨⟨(R Z297 u72 72),Z3769,Z7356,(R Z297 u72 72)⟩,⟨Z1323,Z4662,Z1323,Z1323⟩,⟨Z2189,(R Z5695 u91 91),Z2189,Z2189⟩,⟨(R Z2866 u64 64),Z6452,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4167,(R (R Z7696 u64 64) u128 128),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1495 93),Z5162,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z5799,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3020,(R (R Z6670 u64 64) u128 128),Z3020,Z3020⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4437 u39 39) u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1762,(R Z5509 u91 91),Z1762,Z1762⟩,⟨(R u49 Z2532 49),Z5966,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3318,(R (R Z6873 u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3639,Z7176,(R u1 Z99 1)⟩,⟨Z1180,Z4586,Z1180,Z1180⟩,⟨Z1974,(R (R Z5630 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2768,Z6228,Z2768,Z2768⟩⟩,⟨⟨(R u8 Z359 8),Z3829,(R (R Z7500 u64 64) u128 128),(R u8 Z359 8)⟩,⟨Z1353,Z4687,Z1353,Z1353⟩,⟨(R u108 Z2269 108),Z5722,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u49 Z2895 49),Z6496,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4331,Z7742,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,Z5425,Z1553,Z1553⟩,⟨(R u109 Z2409 109),Z5815,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3054,Z6723,Z3054,Z3054⟩⟩,⟨⟨(R u84 Z1026 84),Z4467,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1822,(R (R Z5543 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z6024,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3395,Z6924,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3675,Z7248,Z139⟩,⟨Z1205,Z4614,Z1205,Z1205⟩,⟨Z2073,Z5652,Z2073,Z2073⟩,⟨Z2784,Z6272,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z441 65),Z3873,(R (R Z7577 u64 64) u128 128),(R u65 Z441 65)⟩,⟨Z1386,Z4715,Z1386,Z1386⟩,⟨(R u45 Z2298 45),(R (R Z5753 u39 39) u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2962,Z6552,Z2962,Z2962⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4362,Z7785,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R Z1627 u16 16),(R (R Z5456 u39 39) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2490 49),(R (R Z5831 u39 39) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u108 Z3098 108),Z6776,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨Z1042,(R Z4496 u91 91),Z1042,Z1042⟩,⟨Z1850,Z5568,Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z6084,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3462,Z7014,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3488,Z7039,(R u1 Z11 1)⟩,⟨(R u93 Z1077 93),(R Z4504 u91 91),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1855 108),Z5575,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2650 u20 20),(R (R Z6100 u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3703,Z7257,(R (R Z189 u72 72) u76 76)⟩,⟨(R u8 Z1217 8),Z4620,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2082 u72 72),(R Z5660 u91 91),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2792,Z6288,Z2792,Z2792⟩⟩,⟨⟨(R u12 Z462 12),Z3878,Z7597,(R u12 Z462 12)⟩,⟨(R u12 Z1419 12),Z4722,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2306 45),(R (R Z5761 u39 39) u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2975,Z6564,Z2975,Z2975⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4370,Z7803,(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5466,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2502 49),(R (R Z5836 u39 39) u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6810,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,Z7092,(R u65 Z34 65)⟩,⟨Z1121,Z4535,Z1121,Z1121⟩,⟨Z1924,(R Z5593 u91 91),Z1924,Z1924⟩,⟨(R u84 Z2674 84),Z6138,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z267,Z3741,Z7335,Z267⟩,⟨(R u29 Z1267 29),(R (R Z4643 u39 39) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2162 u44 44),(R (R (R Z5681 u39 39) u91 91) u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2839 u103 103),Z6418,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z511 u76 76),Z4146,Z7663,(R Z511 u76 76)⟩,⟨(R u29 Z1473 29),Z5121,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),Z5787,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2996,Z6606,Z2996,Z2996⟩⟩,⟨⟨(R u84 Z921 84),Z4408,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1729,Z5497,Z1729,Z1729⟩,⟨(R u113 Z2521 113),Z5864,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3211,Z6845,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,Z7122,(R u65 Z66 65)⟩,⟨Z1154,Z4566,Z1154,Z1154⟩,⟨Z1957,Z5618,Z1957,Z1957⟩,⟨Z2749,Z6186,Z2749,Z2749⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3797,Z7371,(R u15 (R u8 Z305 8) 15)⟩,⟨Z1331,Z4668,Z1331,Z1331⟩,⟨Z2215,(R Z5700 u91 91),Z2215,Z2215⟩,⟨Z2873,Z6462,Z2873,Z2873⟩⟩,⟨⟨(R u12 Z567 12),Z4180,(R (R Z7711 u64 64) u128 128),(R u12 Z567 12)⟩,⟨(R u29 Z1501 29),(R (R Z5168 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z5804,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3031,(R (R Z6688 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨(R u84 Z972 84),Z4447,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1791 u39 39),(R (R (R Z5524 u39 39) u91 91) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2553 113),Z5990,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3328,Z6889,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,Z7185,(R u1 Z104 1)⟩,⟨Z1191,Z4594,Z1191,Z1191⟩,⟨(R u8 Z2043 8),Z5639,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2773,Z6244,Z2773,Z2773⟩⟩,⟨⟨(R u8 Z369 8),Z3854,Z7513,(R u8 Z369 8)⟩,⟨(R Z1359 u94 94),Z4696,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u108 Z2276 108),(R (R Z5729 u39 39) u103 103),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u113 Z2934 113),Z6520,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z4340 u39 39) u103 103),Z7756,(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z5820 u39 39) u103 103),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z6747 u64 64) u128 128),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z1031 84),(R (R (R Z4481 u39 39) u91 91) u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1831,(R (R Z5551 u39 39) u103 103),Z1831,Z1831⟩,⟨(R u49 Z2590 49),Z6034,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3433,Z6971,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z7055,(R u65 Z21 65)⟩,⟨Z1095,(R Z4510 u91 91),Z1095,Z1095⟩,⟨(R u108 Z1859 108),Z5579,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2654 u20 20),Z6108,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3712,(R (R Z7271 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1229,(R (R Z4626 u39 39) u103 103),Z1229,Z1229⟩,⟨(R u109 Z2110 109),(R Z5669 u91 91),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2815,Z6354,Z2815,Z2815⟩⟩,⟨⟨Z478,Z3882,(R (R Z7611 u64 64) u128 128),Z478⟩,⟨Z1426,Z4727,Z1426,Z1426⟩,⟨(R u109 Z2315 109),(R (R Z5765 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2982,Z6570,Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4384,Z7808,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5473 u39 39) u103 103),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u113 Z2508 113),Z5846,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6820,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,Z7096,(R u1 Z38 1)⟩,⟨Z1134,Z4546,Z1134,Z1134⟩,⟨Z1937,(R (R Z5600 u39 39) u103 103),Z1937,Z1937⟩,⟨(R u113 Z2708 113),Z6154,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z290,Z3760,Z7344,Z290⟩,⟨(R u93 Z1299 93),(R (R Z4648 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2174 108),(R (R (R Z5685 u39 39) u91 91) u103 103),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2846,Z6432,Z2846,Z2846⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4155,(R (R Z7681 u64 64) u128 128),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5133 u91 91),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2334 45),(R (R Z5791 u39 39) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3000,Z6620,Z3000,Z3000⟩⟩,⟨⟨(R u84 Z925 84),Z4416,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1736,Z5501,Z1736,Z1736⟩,⟨(R u49 Z2525 49),Z5868,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3237,Z6853,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R (R Z7136 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1160,Z4576,Z1160,Z1160⟩,⟨Z1966,Z5623,Z1966,Z1966⟩,⟨Z2754,Z6196,Z2754,Z2754⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3811,(R (R Z7387 u64 64) u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨Z1336,Z4676,Z1336,Z1336⟩,⟨(R u108 Z2220 108),(R Z5705 u91 91),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2882,Z6476,Z2882,Z2882⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4187,(R (R Z7731 u64 64) u128 128),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1505 29),Z5174,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,Z5808,Z2382,Z2382⟩,⟨Z3046,Z6704,Z3046,Z3046⟩⟩,⟨⟨(R u84 Z1018 84),Z4454,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1813 u103 103),(R Z5528 u91 91),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),Z5998,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3337,Z6903,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3656,Z7212,(R u65 Z118 65)⟩,⟨Z1196,Z4603,Z1196,Z1196⟩,⟨(R u8 Z2048 8),Z5643,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2777,Z6254,Z2777,Z2777⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3860,Z7525,(R (R u8 Z377 8) u16 16)⟩,⟨Z1370,Z4705,Z1370,Z1370⟩,⟨(R u108 Z2285 108),Z5736,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z2947,(R (R Z6532 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R Z722 u94 94),Z4347,(R (R Z7765 u64 64) u128 128),(R Z722 u94 94)⟩,⟨(R u29 Z1568 29),(R Z5443 u91 91),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z5824 u39 39) u103 103),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u108 Z3081 108),Z6758,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R u84 Z1035 84),(R Z4486 u91 91),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1840 u44 44),(R (R Z5560 u39 39) u103 103),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2604 113),Z6054,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3451,Z6993,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,Z7066,(R u65 Z25 65)⟩,⟨Z1108,Z4518,Z1108,Z1108⟩,⟨(R u108 Z1864 108),Z5583,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u84 Z2663 84),Z6122,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z244,Z3719,(R (R Z7292 u64 64) u128 128),Z244⟩,⟨Z1236,(R (R Z4632 u39 39) u103 103),Z1236,Z1236⟩,⟨Z2133,(R Z5673 u91 91),Z2133,Z2133⟩,⟨Z2822,Z6392,Z2822,Z2822⟩⟩,⟨⟨Z502,(R Z3927 u91 91),Z7640,Z502⟩,⟨Z1452,(R (R Z5094 u39 39) u103 103),Z1452,Z1452⟩,⟨(R u109 Z2321 109),Z5773,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2987,Z6584,Z2987,Z2987⟩⟩,⟨⟨Z883,(R (R Z4392 u39 39) u103 103),(R (R Z7817 u64 64) u128 128),Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5484 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z5854,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3180 u64 64),Z6830,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,Z7109,(R u1 Z42 1)⟩,⟨(R Z1143 u94 94),Z4551,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1946,Z5608,Z1946,Z1946⟩,⟨(R u113 Z2720 113),(R (R Z6166 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3764,(R (R Z7352 u64 64) u128 128),(R Z294 u72 72)⟩,⟨Z1320,Z4656,Z1320,Z1320⟩,⟨(R u108 Z2178 108),(R Z5690 u91 91),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2856,Z6444,Z2856,Z2856⟩⟩,⟨⟨(R u15 Z524 15),Z4162,Z7688,(R u15 Z524 15)⟩,⟨(R u93 Z1492 93),(R (R Z5157 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),(R (R Z5795 u39 39) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3006,Z6656,Z3006,Z3006⟩⟩,⟨⟨Z953,Z4430,Z953,Z953⟩,⟨Z1759,Z5506,Z1759,Z1759⟩,⟨(R u49 Z2529 49),Z5954,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3260 u128 128),Z6859,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,(R (R Z7162 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1172,Z4582,Z1172,Z1172⟩,⟨Z1971,(R (R Z5627 u39 39) u103 103),Z1971,Z1971⟩,⟨Z2762,Z6216,Z2762,Z2762⟩⟩,⟨⟨(R u8 Z354 8),Z3821,(R (R Z7397 u64 64) u128 128),(R u8 Z354 8)⟩,⟨Z1347,Z4683,Z1347,Z1347⟩,⟨(R u108 Z2225 108),Z5714,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z2890 u128 128),Z6488,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4322 u91 91),Z7738,(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1509 29),Z5190,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),Z5812,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3050 u91 91),Z6713,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u84 Z1023 84),Z4462,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1818,(R (R Z5534 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u49 Z2576 49),Z6012,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3392,Z6921,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3671,Z7240,(R u65 Z128 65)⟩,⟨Z1201,Z4608,Z1201,Z1201⟩,⟨Z2067,Z5648,Z2067,Z2067⟩,⟨Z2781,Z6262,Z2781,Z2781⟩⟩,⟨⟨(R Z429 u13 13),Z3864,(R (R Z7545 u64 64) u128 128),(R Z429 u13 13)⟩,⟨Z1381,Z4711,Z1381,Z1381⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5750,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z2956,Z6540,Z2956,Z2956⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4356,Z7773,(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1594 93),(R Z5449 u91 91),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u108 Z2472 108),(R (R Z5828 u39 39) u103 103),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R u108 Z3092 108),Z6770,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u84 Z1039 84),(R Z4491 u91 91),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1847,(R (R Z5564 u39 39) u103 103),Z1847,Z1847⟩,⟨(R u113 Z2614 113),Z6068,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3456,Z7010,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3528,Z7085,(R u65 Z29 65)⟩,⟨Z1117,(R (R Z4524 u39 39) u103 103),Z1117,Z1117⟩,⟨(R Z1894 u39 39),(R Z5588 u91 91),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u84 Z2670 84),Z6130,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u8 Z260 8),Z3735,Z7323,(R u8 Z260 8)⟩,⟨(R u84 Z1245 84),(R (R Z4638 u39 39) u103 103),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2156,(R Z5677 u91 91),Z2156,Z2156⟩,⟨Z2835,Z6410,Z2835,Z2835⟩⟩,⟨⟨(R Z507 u76 76),Z4134,Z7652,(R Z507 u76 76)⟩,⟨(R u29 Z1468 29),Z5113,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z5782,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2991,Z6596,Z2991,Z2991⟩⟩,⟨⟨(R Z906 u20 20),Z4402,(R (R Z7852 u64 64) u128 128),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5489,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z5859,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z6838 u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R (R Z7117 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1148,(R (R Z4560 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1950,Z5613,Z1950,Z1950⟩,⟨Z2742,Z6172,Z2742,Z2742⟩⟩,⟨⟨Z298,Z3771,(R (R Z7361 u64 64) u128 128),Z298⟩,⟨Z1327,Z4663,Z1327,Z1327⟩,⟨Z2209,(R Z5696 u91 91),Z2209,Z2209⟩,⟨Z2867,Z6454,Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z561 u76 76) u79 79) u91 91),Z4174,Z7697,(R (R (R Z561 u76 76) u79 79) u91 91)⟩,⟨(R u93 Z1496 93),Z5163,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),Z5800,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3023,(R (R Z6672 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4438 u39 39) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1763,Z5511,Z1763,Z1763⟩,⟨(R u113 Z2549 113),Z5968,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3319,(R (R Z6877 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,Z7178,(R u1 Z100 1)⟩,⟨Z1181,Z4587,Z1181,Z1181⟩,⟨Z1975,(R (R Z5631 u39 39) u103 103),Z1975,Z1975⟩,⟨Z2769,(R (R Z6230 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u8 Z360 8),Z3830,Z7502,(R u8 Z360 8)⟩,⟨(R Z1354 u94 94),Z4688,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2270 108),(R (R Z5725 u39 39) u103 103),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u113 Z2921 113),Z6500,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z671,Z4332,Z7743,Z671⟩,⟨(R u29 Z1554 29),Z5426,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),Z5816,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3056,(R (R Z6730 u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨(R u84 Z1027 84),Z4468,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1824,Z5544,Z1824,Z1824⟩,⟨(R u49 Z2586 49),(R (R Z6026 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3397,(R (R Z6931 u64 64) u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3677,Z7249,Z141⟩,⟨(R u8 Z1209 8),Z4615,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5653 u91 91),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2785,Z6276,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R (R Z7587 u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1413,Z4716,Z1413,Z1413⟩,⟨(R u45 Z2299 45),Z5754,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2964,Z6554,Z2964,Z2964⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4363,(R (R Z7786 u64 64) u128 128),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R Z1628 u64 64),Z5458,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2492 49),(R (R Z5832 u39 39) u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3100 u128 128),(R (R Z6778 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4498 u91 91),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1851,Z5570,Z1851,Z1851⟩,⟨Z2626,Z6088,Z2626,Z2626⟩,⟨Z3463,(R (R Z7015 u64 64) u128 128),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z7041,(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),(R Z4506 u91 91),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1856,Z5576,Z1856,Z1856⟩,⟨(R Z2651 u20 20),Z6102,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u1 Z195 1),Z3707,Z7259,(R u1 Z195 1)⟩,⟨(R u8 Z1221 8),(R (R Z4623 u39 39) u103 103),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2083,(R Z5662 u91 91),Z2083,Z2083⟩,⟨Z2796,(R (R Z6290 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u12 Z471 12),Z3879,Z7599,(R u12 Z471 12)⟩,⟨Z1420,Z4723,Z1420,Z1420⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5762 u39 39) u103 103),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2976,(R (R Z6566 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4374 u91 91),Z7805,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1638 80),Z5467,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2505 49),(R (R Z5837 u39 39) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6815,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨Z35,Z3542,Z7093,Z35⟩,⟨Z1128,Z4538,Z1128,Z1128⟩,⟨Z1925,(R Z5594 u91 91),Z1925,Z1925⟩,⟨Z2675,Z6140,Z2675,Z2675⟩⟩,⟨⟨Z281,Z3756,Z7337,Z281⟩,⟨Z1278,(R (R Z4644 u39 39) u103 103),Z1278,Z1278⟩,⟨(R u108 Z2164 108),(R (R (R Z5682 u39 39) u91 91) u103 103),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2840,Z6420,Z2840,Z2840⟩⟩,⟨⟨Z512,Z4150,Z7665,Z512⟩,⟨(R u29 Z1474 29),(R Z5129 u91 91),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),Z5788,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2997,Z6612,Z2997,Z2997⟩⟩,⟨⟨(R u84 Z922 84),Z4410,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1730,Z5498,Z1730,Z1730⟩,⟨Z2522,Z5865,Z2522,Z2522⟩,⟨(R Z3233 u64 64),(R (R Z6847 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,Z7123,(R u65 Z67 65)⟩,⟨Z1155,Z4567,Z1155,Z1155⟩,⟨Z1960,Z5619,Z1960,Z1960⟩,⟨Z2750,Z6188,Z2750,Z2750⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3799,Z7374,(R u15 (R u8 Z308 8) 15)⟩,⟨Z1332,Z4670,Z1332,Z1332⟩,⟨(R u108 Z2217 108),(R Z5701 u91 91),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2876,Z6464,Z2876,Z2876⟩⟩,⟨⟨(R u12 Z568 12),Z4183,(R (R Z7722 u64 64) u128 128),(R u12 Z568 12)⟩,⟨(R u29 Z1502 29),(R (R Z5169 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),Z5805,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3033,Z6692,Z3033,Z3033⟩⟩,⟨⟨(R Z988 u91 91),Z4448,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1801,(R Z5525 u91 91),Z1801,Z1801⟩,⟨(R u113 Z2554 113),Z5992,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3331,Z6890,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3652,(R (R Z7187 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1192,Z4595,Z1192,Z1192⟩,⟨Z2044,Z5640,Z2044,Z2044⟩,⟨Z2774,Z6248,Z2774,Z2774⟩⟩,⟨⟨(R u8 Z372 8),Z3855,Z7516,(R u8 Z372 8)⟩,⟨Z1362,Z4698,Z1362,Z1362⟩,⟨(R u108 Z2279 108),(R (R Z5730 u39 39) u103 103),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u113 Z2939 113),Z6524,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z696 u13 13),Z4342,Z7757,(R Z696 u13 13)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5437,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z5821 u39 39) u103 103),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R Z3076 u44 44),Z6754,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u84 Z1032 84),(R (R (R Z4482 u39 39) u91 91) u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1834,Z5554,Z1834,Z1834⟩,⟨(R u49 Z2591 49),Z6035,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3434,Z6974,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,Z7056,(R u65 Z22 65)⟩,⟨Z1096,(R Z4511 u91 91),Z1096,Z1096⟩,⟨Z1860,Z5580,Z1860,Z1860⟩,⟨Z2659,Z6114,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z227 65),Z3715,(R (R Z7282 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1231,(R (R Z4627 u39 39) u103 103),Z1231,Z1231⟩,⟨(R u109 Z2121 109),(R Z5670 u91 91),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2817,Z6360,Z2817,Z2817⟩⟩,⟨⟨Z484,Z3883,(R (R Z7622 u64 64) u128 128),Z484⟩,⟨(R u12 Z1429 12),Z4730,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2316 109),(R (R Z5766 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2983,Z6572,Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4386,(R (R Z7811 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1659,(R (R Z5481 u39 39) u103 103),Z1659,Z1659⟩,⟨(R u113 Z2509 113),Z5847,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6821,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R (R Z7106 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1137,Z4547,Z1137,Z1137⟩,⟨Z1940,Z5601,Z1940,Z1940⟩,⟨(R u113 Z2713 113),Z6156,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z291,Z3761,Z7345,Z291⟩,⟨(R Z1304 u91 91),Z4650,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u108 Z2175 108),(R (R (R Z5686 u39 39) u91 91) u103 103),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2847,Z6434,Z2847,Z2847⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4156,(R (R Z7684 u64 64) u128 128),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1489 93),(R (R Z5140 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),(R (R Z5792 u39 39) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3003,Z6624,Z3003,Z3003⟩⟩,⟨⟨Z927,Z4418,Z927,Z927⟩,⟨Z1737,Z5502,Z1737,Z1737⟩,⟨(R u49 Z2526 49),Z5869,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3254,(R (R Z6855 u64 64) u128 128),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R (R Z7144 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1167,Z4578,Z1167,Z1167⟩,⟨Z1967,Z5624,Z1967,Z1967⟩,⟨Z2755,Z6200,Z2755,Z2755⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3813,(R (R Z7391 u64 64) u128 128),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1337,Z4679,Z1337,Z1337⟩,⟨(R u108 Z2222 108),(R Z5706 u91 91),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z2887 u128 128),Z6478,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4188,(R (R Z7732 u64 64) u128 128),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1506 29),Z5182,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),Z5809,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3047 u91 91),(R (R Z6706 u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u84 Z1019 84),Z4456,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1814 u103 103),(R Z5529 u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),Z6000,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3339,Z6905,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3658,Z7221,(R u65 Z125 65)⟩,⟨Z1197,Z4604,Z1197,Z1197⟩,⟨(R u8 Z2049 8),Z5644,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2778,Z6256,Z2778,Z2778⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3861,(R (R Z7530 u64 64) u128 128),(R (R u8 Z378 8) u16 16)⟩,⟨Z1374,Z4706,Z1374,Z1374⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5740,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z2949,Z6534,Z2949,Z2949⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4350,Z7770,(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5445 u91 91),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z5825 u39 39) u103 103),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3082,(R (R Z6763 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R u84 Z1036 84),(R Z4487 u91 91),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1844 u44 44),(R (R Z5561 u39 39) u103 103),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2605 113),Z6060,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3452,(R (R Z7000 u64 64) u128 128),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R (R Z7067 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1111,Z4520,Z1111,Z1111⟩,⟨Z1867,Z5584,Z1867,Z1867⟩,⟨(R u84 Z2664 84),Z6124,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z247,Z3722,Z7311,Z247⟩,⟨(R u84 Z1238 84),(R (R Z4635 u39 39) u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2136,(R Z5674 u91 91),Z2136,Z2136⟩,⟨Z2828,(R (R Z6400 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨Z503,Z4130,(R (R Z7642 u64 64) u128 128),Z503⟩,⟨(R u84 Z1454 84),Z5102,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2322 109),Z5777,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2988,Z6586,Z2988,Z2988⟩⟩,⟨⟨Z900,Z4394,(R (R Z7841 u64 64) u128 128),Z900⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5485 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z5856,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3181 u64 64),Z6831,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,Z7110,(R u1 Z43 1)⟩,⟨(R Z1145 u94 94),Z4555,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1947,(R (R Z5609 u39 39) u103 103),Z1947,Z1947⟩,⟨(R u113 Z2726 113),(R (R Z6167 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3765,Z7353,(R Z295 u72 72)⟩,⟨Z1321,Z4659,Z1321,Z1321⟩,⟨Z2182,(R Z5693 u91 91),Z2182,Z2182⟩,⟨Z2859,(R (R Z6446 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z531 15),Z4163,Z7689,(R u15 Z531 15)⟩,⟨(R u93 Z1493 93),Z5158,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),Z5796,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3009,Z6660,Z3009,Z3009⟩⟩,⟨⟨Z954,Z4432,Z954,Z954⟩,⟨Z1760,Z5507,Z1760,Z1760⟩,⟨(R u49 Z2530 49),Z5958,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3261 u128 128),Z6860,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R (R Z7169 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1173,Z4583,Z1173,Z1173⟩,⟨Z1972,(R (R Z5628 u39 39) u103 103),Z1972,Z1972⟩,⟨Z2763,Z6220,Z2763,Z2763⟩⟩,⟨⟨(R u8 Z356 8),Z3823,Z7489,(R u8 Z356 8)⟩,⟨Z1348,Z4684,Z1348,Z1348⟩,⟨Z2235,(R (R Z5717 u39 39) u103 103),Z2235,Z2235⟩,⟨(R Z2891 u128 128),(R (R Z6490 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4324 u91 91),Z7739,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),(R Z5419 u91 91),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z5813,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R Z3051 u91 91),Z6719,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R u84 Z1024 84),Z4463,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1819,Z5536,Z1819,Z1819⟩,⟨(R u49 Z2577 49),Z6016,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3393,Z6922,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3672,Z7242,(R u65 Z129 65)⟩,⟨Z1203,Z4610,Z1203,Z1203⟩,⟨Z2068,Z5649,Z2068,Z2068⟩,⟨Z2782,Z6264,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R (R Z7556 u64 64) u128 128),(R u65 Z434 65)⟩,⟨Z1382,Z4712,Z1382,Z1382⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5751,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z2958,Z6546,Z2958,Z2958⟩⟩,⟨⟨(R u80 Z819 80),Z4358,(R (R Z7775 u64 64) u128 128),(R u80 Z819 80)⟩,⟨(R (R Z1604 u79 79) u91 91),(R Z5451 u91 91),(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R (R Z5829 u39 39) u103 103),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3093,Z6771,Z3093,Z3093⟩⟩,⟨⟨(R u84 Z1040 84),(R Z4492 u91 91),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1848,(R (R Z5565 u39 39) u103 103),Z1848,Z1848⟩,⟨(R u113 Z2615 113),Z6070,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3458,Z7011,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3531,Z7086,(R u65 Z30 65)⟩,⟨Z1118,Z4526,Z1118,Z1118⟩,⟨(R u109 Z1905 109),(R Z5589 u91 91),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2671,Z6132,Z2671,Z2671⟩⟩,⟨⟨(R u8 Z261 8),Z3737,(R (R Z7331 u64 64) u128 128),(R u8 Z261 8)⟩,⟨(R Z1251 u72 72),(R (R Z4639 u39 39) u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2157 u44 44),(R Z5678 u91 91),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2836 u103 103),Z6412,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z508 u76 76),Z4135,(R (R Z7659 u64 64) u128 128),(R Z508 u76 76)⟩,⟨(R u29 Z1469 29),Z5117,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),Z5783,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2993,(R (R Z6598 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R Z907 u20 20),Z4404,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5494,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z5860,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3207 u94 94) u128 128),Z6839,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,Z7118,(R u65 Z63 65)⟩,⟨Z1149,Z4562,Z1149,Z1149⟩,⟨Z1953,Z5614,Z1953,Z1953⟩,⟨Z2743,Z6180,Z2743,Z2743⟩⟩,⟨⟨(R Z299 u72 72),Z3773,Z7362,(R Z299 u72 72)⟩,⟨Z1328,Z4664,Z1328,Z1328⟩,⟨(R Z2210 u44 44),(R Z5697 u91 91),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2869,Z6456,Z2869,Z2869⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4175,Z7699,(R (R Z562 u76 76) u91 91)⟩,⟨(R u93 Z1497 93),(R (R Z5165 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),Z5801,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3026,Z6676,Z3026,Z3026⟩⟩,⟨⟨(R Z960 u20 20),Z4442,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1765,(R (R Z5513 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2550 113),Z5980,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3320,(R (R Z6880 u64 64) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,Z7179,(R u1 Z101 1)⟩,⟨Z1184,Z4588,Z1184,Z1184⟩,⟨Z1976,Z5633,Z1976,Z1976⟩,⟨Z2770,(R (R Z6232 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z363 8),Z3832,Z7503,(R u8 Z363 8)⟩,⟨(R Z1355 u94 94),Z4690,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2271 108),(R (R Z5726 u39 39) u103 103),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u113 Z2927 113),Z6504,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4335,Z7744,(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),Z5427,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),(R (R Z5817 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3061,Z6734,Z3061,Z3061⟩⟩,⟨⟨(R u84 Z1028 84),(R Z4470 u91 91),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1825,Z5546,Z1825,Z1825⟩,⟨(R u49 Z2587 49),(R (R Z6028 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3403,Z6950,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3679,Z7251,(R u12 (R u8 Z152 8) 12)⟩,⟨(R u8 Z1211 8),Z4616,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5654 u91 91),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2786,Z6280,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z452 65),Z3875,Z7588,(R u65 Z452 65)⟩,⟨Z1414,Z4718,Z1414,Z1414⟩,⟨(R u45 Z2302 45),Z5757,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2965,Z6556,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4364,(R (R Z7790 u64 64) u128 128),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5461,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),(R (R Z5833 u39 39) u103 103),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3105,Z6796,Z3105,Z3105⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4500 u91 91),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u108 Z1852 108),Z5572,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2628,Z6092,Z2628,Z2628⟩,⟨Z3464,(R (R Z7026 u64 64) u128 128),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R (R Z7052 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),(R Z4507 u91 91),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1857,Z5577,Z1857,Z1857⟩,⟨(R Z2652 u20 20),Z6104,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z218 u13 13),Z3708,(R (R Z7264 u64 64) u128 128),(R Z218 u13 13)⟩,⟨(R Z1223 u20 20),(R (R Z4624 u39 39) u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u45 Z2084 45),(R (R (R Z5664 u39 39) u91 91) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2802,(R (R Z6292 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u12 Z472 12),Z3880,(R (R Z7604 u64 64) u128 128),(R u12 Z472 12)⟩,⟨(R u12 Z1423 12),Z4724,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2313 109),(R (R Z5763 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2978,(R (R Z6567 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4376 u91 91),Z7806,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1640 80),Z5471,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2506 113),Z5843,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6817 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R (R Z7094 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1131,Z4539,Z1131,Z1131⟩,⟨Z1928,(R Z5595 u91 91),Z1928,Z1928⟩,⟨(R u49 Z2682 49),Z6146,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z282,Z3758,Z7341,Z282⟩,⟨(R u93 Z1286 93),(R (R Z4646 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2165 108),(R (R (R Z5683 u39 39) u91 91) u103 103),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2841,Z6426,Z2841,Z2841⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4151,(R (R Z7666 u64 64) u128 128),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u29 Z1476 29),(R (R (R Z5130 u39 39) u91 91) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2332 45),(R (R Z5789 u39 39) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2998,Z6614,Z2998,Z2998⟩⟩,⟨⟨(R u84 Z923 84),Z4411,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1734,Z5499,Z1734,Z1734⟩,⟨(R u49 Z2523 49),Z5866,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3234 u64 64),Z6848,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,Z7125,(R u65 Z68 65)⟩,⟨Z1157,Z4568,Z1157,Z1157⟩,⟨Z1962,Z5620,Z1962,Z1962⟩,⟨Z2751,Z6192,Z2751,Z2751⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3800,Z7375,(R (R Z347 u72 72) u79 79)⟩,⟨Z1333,Z4671,Z1333,Z1333⟩,⟨(R u108 Z2218 108),(R Z5702 u91 91),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2878,Z6470,Z2878,Z2878⟩⟩,⟨⟨(R u12 Z573 12),Z4184,(R (R Z7726 u64 64) u128 128),(R u12 Z573 12)⟩,⟨(R u29 Z1503 29),(R (R Z5170 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),Z5806,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3037,Z6696,Z3037,Z3037⟩⟩,⟨⟨(R u84 Z1016 84),Z4450,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1811,(R Z5526 u91 91),Z1811,Z1811⟩,⟨(R u113 Z2555 113),Z5994,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3333,Z6893,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3653,Z7206,(R u65 Z116 65)⟩,⟨Z1193,Z4596,Z1193,Z1193⟩,⟨(R u8 Z2045 8),Z5641,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2775,Z6250,Z2775,Z2775⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3857,(R (R Z7521 u64 64) u128 128),(R (R u8 Z374 8) u16 16)⟩,⟨Z1368,Z4700,Z1368,Z1368⟩,⟨(R u108 Z2280 108),(R (R Z5731 u39 39) u103 103),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2942,Z6528,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z708 80),Z4343,(R (R Z7758 u64 64) u128 128),(R u80 Z708 80)⟩,⟨(R u29 Z1566 29),Z5438,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z5822 u39 39) u103 103),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3077 u44 44) u64 64),Z6755,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z1033 84),(R (R (R Z4483 u39 39) u91 91) u103 103),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1837,Z5557,Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z6040,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3437,(R (R Z6981 u64 64) u128 128),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,Z7057,(R u65 Z23 65)⟩,⟨Z1099,(R Z4512 u91 91),Z1099,Z1099⟩,⟨(R u108 Z1861 108),Z5581,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u84 Z2661 84),Z6118,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R (R Z7289 u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R u84 Z1232 84),(R (R Z4628 u39 39) u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 Z2122 109),(R Z5671 u91 91),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2818,Z6362,Z2818,Z2818⟩⟩,⟨⟨Z491,Z3885,Z7634,Z491⟩,⟨(R u12 Z1432 12),Z4731,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2317 109),(R (R Z5767 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2984,Z6578,Z2984,Z2984⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4389 u39 39) u103 103),(R (R Z7814 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5482 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z5848,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3158,(R (R Z6828 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,Z7107,(R u1 Z40 1)⟩,⟨Z1140,Z4548,Z1140,Z1140⟩,⟨Z1943,Z5605,Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z6160,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z292,Z3762,Z7350,Z292⟩,⟨Z1307,Z4651,Z1307,Z1307⟩,⟨(R u108 Z2176 108),(R Z5688 u91 91),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2852,Z6436,Z2852,Z2852⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4159 u39 39) u103 103),(R (R Z7686 u64 64) u128 128),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1490 93),(R (R Z5149 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),(R (R Z5793 u39 39) u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3004,(R (R Z6626 u64 64) u128 128),Z3004,Z3004⟩⟩,⟨⟨Z934,(R Z4422 u91 91),Z934,Z934⟩,⟨Z1749,Z5503,Z1749,Z1749⟩,⟨(R u49 Z2527 49),Z5870,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3258 u128 128),Z6857,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z7147,Z88⟩,⟨Z1169,Z4579,Z1169,Z1169⟩,⟨Z1968,(R (R Z5625 u39 39) u103 103),Z1968,Z1968⟩,⟨Z2756,Z6202,Z2756,Z2756⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3816,(R (R Z7394 u64 64) u128 128),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1341,Z4680,Z1341,Z1341⟩,⟨(R u108 Z2223 108),(R Z5707 u91 91),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2888 u128 128),Z6480,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4314,Z7733,(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1507 29),Z5184,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),Z5810,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3048 u91 91),(R (R Z6708 u64 64) u128 128),(R Z3048 u91 91),(R Z3048 u91 91)⟩⟩,⟨⟨(R u84 Z1020 84),Z4458,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1815,(R Z5530 u91 91),Z1815,Z1815⟩,⟨Z2574,Z6006,Z2574,Z2574⟩,⟨Z3341,Z6909,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3660,Z7230,(R u65 Z126 65)⟩,⟨Z1198,Z4606,Z1198,Z1198⟩,⟨(R u8 Z2050 8),Z5645,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2779,Z6258,Z2779,Z2779⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3862,Z7533,(R (R u8 Z379 8) u16 16)⟩,⟨Z1375,Z4707,Z1375,Z1375⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5742,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z2952,Z6536,Z2952,Z2952⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4354,Z7771,(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1581 93),(R (R (R Z5446 u39 39) u91 91) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z5826 u39 39) u103 103),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R u108 Z3086 108),Z6766,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R u84 Z1037 84),(R Z4489 u91 91),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1845,(R (R Z5562 u39 39) u103 103),Z1845,Z1845⟩,⟨(R u113 Z2612 113),Z6062,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3454,Z7001,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,Z7082,(R u65 Z27 65)⟩,⟨Z1114,(R (R Z4522 u39 39) u103 103),Z1114,Z1114⟩,⟨(R u45 Z1879 45),Z5585,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u84 Z2667 84),Z6126,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u8 Z250 8),Z3724,Z7314,(R u8 Z250 8)⟩,⟨(R u84 Z1240 84),(R (R Z4636 u39 39) u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2144,(R Z5675 u91 91),Z2144,Z2144⟩,⟨Z2831,Z6404,Z2831,Z2831⟩⟩,⟨⟨Z504,Z4131,Z7644,Z504⟩,⟨(R u84 Z1457 84),(R (R Z5107 u39 39) u103 103),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2323 109),Z5780,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2989,Z6588,Z2989,Z2989⟩⟩,⟨⟨Z901,Z4397,(R (R Z7842 u64 64) u128 128),Z901⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5486 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z5857,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3182 u64 64),Z6833,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,Z7112,(R u1 Z44 1)⟩,⟨(R Z1146 u94 94),Z4556,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1948,Z5610,Z1948,Z1948⟩,⟨Z2731,(R (R Z6168 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R Z296 u72 72),Z3767,Z7354,(R Z296 u72 72)⟩,⟨Z1322,Z4660,Z1322,Z1322⟩,⟨Z2187,(R Z5694 u91 91),Z2187,Z2187⟩,⟨(R Z2864 u64 64),(R (R Z6448 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z4164,Z7691,(R (R (R Z559 u76 76) u79 79) u91 91)⟩,⟨(R u93 Z1494 93),Z5159,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z5797,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3018,Z6668,Z3018,Z3018⟩⟩,⟨⟨(R Z957 u20 20),Z4434,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1761,Z5508,Z1761,Z1761⟩,⟨(R u49 Z2531 49),Z5964,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3263,(R (R Z6862 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,(R (R Z7171 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1178,Z4584,Z1178,Z1178⟩,⟨Z1973,(R (R Z5629 u39 39) u103 103),Z1973,Z1973⟩,⟨Z2764,Z6224,Z2764,Z2764⟩⟩,⟨⟨(R u8 Z357 8),Z3827,Z7495,(R u8 Z357 8)⟩,⟨Z1349,Z4686,Z1349,Z1349⟩,⟨Z2241,Z5719,Z2241,Z2241⟩,⟨(R Z2892 u128 128),(R (R Z6492 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4326,(R (R Z7740 u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1526,(R (R Z5423 u39 39) u103 103),Z1526,Z1526⟩,⟨(R u45 (R u15 Z2398 15) 45),Z5814,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3052,Z6720,Z3052,Z3052⟩⟩,⟨⟨(R u84 Z1025 84),Z4466,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1821,Z5541,Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z6020,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3394,Z6923,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3674,(R (R Z7247 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R u8 Z1204 8),Z4612,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2070,Z5651,Z2070,Z2070⟩,⟨Z2783,Z6270,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z440 65),Z3868,Z7569,(R u65 Z440 65)⟩,⟨Z1383,Z4714,Z1383,Z1383⟩,⟨(R u45 Z2297 45),Z5752,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2959,Z6548,Z2959,Z2959⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4360,Z7784,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨Z1606,(R Z5453 u91 91),Z1606,Z1606⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z5830 u39 39) u103 103),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R u108 Z3094 108),Z6773,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u84 Z1041 84),(R Z4494 u91 91),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u108 Z1849 108),Z5567,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2616 113),Z6072,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3460,Z7012,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3536,Z7089,(R u65 Z31 65)⟩,⟨Z1119,Z4527,Z1119,Z1119⟩,⟨(R u109 Z1906 109),(R (R (R Z5590 u39 39) u91 91) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2672 84),Z6134,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u8 Z262 8),Z3738,Z7332,(R u8 Z262 8)⟩,⟨Z1254,(R (R Z4640 u39 39) u103 103),Z1254,Z1254⟩,⟨(R Z2158 u44 44),(R Z5679 u91 91),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2837 u103 103),Z6414,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z509 u76 76),Z4138,Z7661,(R Z509 u76 76)⟩,⟨(R u29 Z1470 29),Z5118,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),Z5784,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2994,(R (R Z6599 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z908,Z4406,Z908,Z908⟩,⟨Z1712,Z5495,Z1712,Z1712⟩,⟨(R u113 Z2518 113),Z5862,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3208 u94 94) u128 128),Z6840,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3602,Z7119,(R u65 Z64 65)⟩,⟨Z1151,Z4563,Z1151,Z1151⟩,⟨Z1954,Z5616,Z1954,Z1954⟩,⟨Z2746,Z6182,Z2746,Z2746⟩⟩,⟨⟨Z300,Z3793,Z7364,Z300⟩,⟨Z1329,Z4666,Z1329,Z1329⟩,⟨(R Z2211 u44 44),(R Z5698 u91 91),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2870,Z6458,Z2870,Z2870⟩⟩,⟨⟨(R (R (R Z563 u76 76) u79 79) u91 91),Z4178,(R (R Z7704 u64 64) u128 128),(R (R (R Z563 u76 76) u79 79) u91 91)⟩,⟨(R u93 Z1498 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),Z5802,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3028,Z6680,Z3028,Z3028⟩⟩,⟨⟨(R u84 Z968 84),Z4444,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1788 u39 39),Z5516,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2551 113),Z5982,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3325,(R (R Z6882 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,Z7180,(R u1 Z102 1)⟩,⟨Z1187,(R (R Z4591 u39 39) u103 103),Z1187,Z1187⟩,⟨Z2030,Z5637,Z2030,Z2030⟩,⟨Z2771,Z6238,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z365 8),Z3847,Z7506,(R u8 Z365 8)⟩,⟨(R Z1356 u94 94),Z4691,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2273 108),(R (R Z5727 u39 39) u103 103),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u113 Z2928 113),Z6512,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4336,Z7745,(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5428,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z5818 u39 39) u103 103),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3067,Z6736,Z3067,Z3067⟩⟩,⟨⟨(R u84 Z1029 84),(R Z4476 u91 91),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1828,Z5549,Z1828,Z1828⟩,⟨(R u49 Z2588 49),Z6030,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3417,Z6953,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3689,Z7254,(R u12 (R u8 Z159 8) 12)⟩,⟨(R u8 Z1215 8),Z4618,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R (R Z5655 u39 39) u91 91) u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2787,Z6284,Z2787,Z2787⟩⟩,⟨⟨Z455,Z3876,Z7589,Z455⟩,⟨(R u12 Z1416 12),Z4719,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2303 45),Z5759,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2970,Z6560,Z2970,Z2970⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4366,(R (R Z7795 u64 64) u128 128),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5464,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),(R (R Z5834 u39 39) u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6797,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4502 u91 91),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1853 108),Z5573,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2639,Z6096,Z2639,Z2639⟩,⟨Z3465,(R (R Z7030 u64 64) u128 128),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33780 ok33780)
