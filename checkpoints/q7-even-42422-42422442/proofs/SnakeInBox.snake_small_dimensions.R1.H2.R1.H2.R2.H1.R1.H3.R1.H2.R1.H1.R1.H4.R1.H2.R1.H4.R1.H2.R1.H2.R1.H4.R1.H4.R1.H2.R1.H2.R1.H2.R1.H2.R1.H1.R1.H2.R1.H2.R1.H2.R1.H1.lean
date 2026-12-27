import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s36746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249001711) (lf 135253889826896) (lf 57349)) (node (lf 1288081174635470870) (lf 819744752982736926) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 106115288719513) (lf 6715425574329711493144) (lf 106115288719513) (lf 106115288719513)) (node (lf 761939) (lf 101165472743432) (lf 761939) (lf 761939))) (node (node (lf 22541666230281) (lf 3359007) (lf 130856380661870) (lf 22541666230281)) (node (lf 57727112241161) (lf 963865983540641827) (lf 57727112241161) (lf 57727112241161)) (node (lf 175926223028284) (lf 819741998700740638) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990819) (lf 90169080578056) (lf 1990819) (lf 1990819))) (node (node (lf 9961376916589078724614) (lf 3457353) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8707655931444491223180) (lf 131954482479180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12101532530700077006856) (lf 810742496027377708) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1080992018976014504) (lf 1153035863212032012) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 7896017190651223769104) (lf 12148170899) (lf 12148170899)) (node (lf 62127843385361) (lf 8265006135112823734324) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419347177) (lf 12349374500) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1335443) (lf 17248952513) (lf 134156391448686) (lf 1335443)) (node (lf 1466531) (lf 963877533244899358) (lf 1466531) (lf 1466531)) (node (lf 516147) (lf 8855301930079440338968) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 11141341222) (lf 1810525) (lf 1810525))) (node (node (lf 110512261111941) (lf 3326247) (lf 7674737355146901635140) (lf 110512261111941)) (node (lf 101716168319113) (lf 1008905279020490804) (lf 101716168319113) (lf 101716168319113)) (node (lf 1153027620096901296) (lf 1008893184392658974) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638241445) (lf 7305658325498614562824) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361898509) (lf 3359067) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318524477583) (lf 6715299469142098378768) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311039013001) (lf 94563637755948) (lf 119311039013001) (lf 119311039013001)) (node (lf 13429734148749316948012) (lf 135249460641806) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 87421443301511) (lf 819744752043212816) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702322573477) (lf 900799095412162576) (lf 134702322573477) (lf 134702322573477)) (node (lf 7718215763) (lf 864791189650931766) (lf 7718215763) (lf 7718215763)) (node (lf 16577896691) (lf 14496874534) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074084997) (lf 3178761) (lf 1153049058962374692) (lf 11074084997)) (node (lf 125906229502117) (lf 1008898686447255592) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548349) (lf 7084306415907579953182) (lf 1548349) (lf 1548349)) (node (lf 193520556818512) (lf 15972917358) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 13624254603) (lf 3522869) (lf 1108004269548552272) (lf 13624254603)) (node (lf 7181033515) (lf 107215269232704) (lf 7181033515) (lf 7181033515)) (node (lf 125907571875973) (lf 7084360464600666636328) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986798631) (lf 1153029265873731592) (lf 7986798631) (lf 7986798631))) (node (node (lf 792713258540826760) (lf 3178857) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318524526737) (lf 8264852992934283558928) (lf 97318524526737) (lf 97318524526737)) (node (lf 44535388872717) (lf 8855247898978539700270) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648378493627318318) (lf 135249863294996) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7896026202252887867526) (lf 1008885487811190800) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424633159703) (lf 6420178589958019465240) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 7896107289032050409536) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 16510222454) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764852231) (lf 3277077) (lf 129754721550444) (lf 4764852231)) (node (lf 88859811120682653817520134) (lf 107213927120940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592287) (lf 6715398556030482104350) (lf 4362592287) (lf 4362592287)) (node (lf 942187) (lf 17181311099) (lf 942187) (lf 942187))) (node (node (lf 81000834017446539126980612) (lf 3473729) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532865973856059404) (lf 109964249694280) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15503909063) (lf 963862685006004264) (lf 15503909063) (lf 15503909063)) (node (lf 7047274537) (lf 11812306956) (lf 7047274537) (lf 7047274537))) (node (node (lf 5704425491) (lf 3506545) (lf 5704425491) (lf 5704425491)) (node (lf 132503030800529) (lf 7895981161854204739600) (lf 132503030800529) (lf 132503030800529)) (node (lf 16040681615) (lf 963865983540887598) (lf 16040681615) (lf 16040681615)) (node (lf 62129856946281) (lf 11812388886) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 828746454143238280) (lf 89620398833688) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 100617327796375) (lf 6641602569237720039448) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108004270019068102) (lf 1008916274136907848) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 25233899636) (lf 129755526299716) (lf 25233899636) (lf 25233899636))))) (node (node (node (node (lf 1106053) (lf 17181884654) (lf 15973679214) (lf 1106053)) (node (lf 87421510402190) (lf 864780749256523806) (lf 87421510402190) (lf 87421510402190)) (node (lf 101716973658265) (lf 8264952076524132401176) (lf 101716973658265) (lf 101716973658265)) (node (lf 778315) (lf 10403020812) (lf 778315) (lf 778315))) (node (node (lf 79790579942186610048679940) (lf 3490079) (lf 140753059053672) (lf 79790579942186610048679940)) (node (lf 1333122667058069512) (lf 1008901980485607470) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 21475369020) (lf 7379562407478526738462) (lf 21475369020) (lf 21475369020)) (node (lf 7315726437) (lf 107761266884616) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731956871) (lf 3539277) (lf 9731956871) (lf 9731956871)) (node (lf 1433647) (lf 123158389325908) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 7084369473998944649260) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 81373390077966) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832447000599) (lf 734170311808974864) (lf 47832447000599) (lf 47832447000599)) (node (lf 8929043885775664726162) (lf 7379517363785671557136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16174948553) (lf 98961684267060) (lf 16174948553) (lf 16174948553)) (node (lf 141303419314385) (lf 14496858148) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 872488965) (lf 3195139) (lf 17181868148) (lf 872488965)) (node (lf 29140078338053) (lf 1080953531370700830) (lf 29140078338053) (lf 29140078338053)) (node (lf 11585104751533025017898) (lf 83568521478168) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6241820749) (lf 1507483) (lf 6241820749) (lf 6241820749))) (node (node (lf 110512261243017) (lf 3440941) (lf 1153035866970128452) (lf 110512261243017)) (node (lf 128105521225897) (lf 864791188510081078) (lf 128105521225897) (lf 128105521225897)) (node (lf 680003) (lf 1080950779504394270) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 891809492369981448) (lf 16443547845) (lf 16443547845))) (node (node (lf 1225023080250851340) (lf 3375457) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 96218744414351) (lf 7895891089861657165840) (lf 96218744414351) (lf 96218744414351)) (node (lf 7969930299079227113608) (lf 1008900880974118956) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057873069) (lf 90169885884436) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118207768879239) (lf 89619861962768) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702591025317) (lf 8855337954478412857360) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 900819986133090358) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 134151559610406) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 13221601413) (lf 3326217) (lf 140749300875302) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 1080971124227833896) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4094074925) (lf 8264898036627138740254) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474257) (lf 2097307) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1155085) (lf 3473719) (lf 1099008065946943596) (lf 1155085)) (node (lf 11745452171) (lf 107215269298240) (lf 11745452171) (lf 11745452171)) (node (lf 1026930679425286276) (lf 7084369471799921393704) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 8560226073697495678984) (lf 16577798375) (lf 16577798375))) (node (node (lf 936845489248239752) (lf 3359083) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 132503030849705) (lf 7084306408210998558736) (lf 132503030849705) (lf 132503030849705)) (node (lf 100344827885064449117683724) (lf 8264961095818015064110) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175194343) (lf 1098975076034707476) (lf 16175194343) (lf 16175194343))) (node (node (lf 13745439023113) (lf 1080971122617221136) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512780695877238806) (lf 7379409281792660979736) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12618104419007622332438) (lf 963875879145537600) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986798647) (lf 13960151120) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 9597689991) (lf 3293463) (lf 118760410579012) (lf 9597689991)) (node (lf 127005875314855) (lf 1008900880973979692) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575607) (lf 783713202218582046) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 936856485035114564) (lf 1925349) (lf 1925349))) (node (node (lf 79174300680324) (lf 3178821) (lf 79174300680324) (lf 79174300680324)) (node (lf 130304007577771) (lf 1080973874818842696) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120453701) (lf 8265105207707556298792) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047028777) (lf 114358605185036) (lf 7047028777) (lf 7047028777))) (node (node (lf 3556941829) (lf 3162487) (lf 3556941829) (lf 3556941829)) (node (lf 8855234388183685070992) (lf 6715398548333900709904) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 130855844003982) (lf 8265105211006091182126) (lf 130855844003982) (lf 130855844003982)) (node (lf 13577312605488510992464) (lf 14496743446) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 972878684850651272) (lf 1008889885857701912) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 135802505322663) (lf 774702704428941336) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108003719927611542) (lf 131948912214092) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007731) (lf 114362497499206) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1597573) (lf 16510730430) (lf 129757942218856) (lf 1597573)) (node (lf 1335331) (lf 900806791725080606) (lf 1335331) (lf 1335331)) (node (lf 864792845495992472) (lf 819738700702728216) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12765696389844770111562) (lf 140746884603916) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 79791760605869320014209030) (lf 3227941) (lf 1098986073566904388) (lf 79791760605869320014209030)) (node (lf 97318121824393) (lf 1080971124630487086) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171377) (lf 8265006123018195828766) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315693637) (lf 127552476479496) (lf 7315693637) (lf 7315693637))) (node (node (lf 10671480971) (lf 3375445) (lf 10671480971) (lf 10671480971)) (node (lf 11142112669538808283150) (lf 1008923977362178134) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107668906183) (lf 7379562415175108132908) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941613) (lf 11812323342) (lf 1941613) (lf 1941613))) (node (node (lf 30238650327047) (lf 756694357259911184) (lf 30238650327047) (lf 30238650327047)) (node (lf 64324987297813) (lf 8264961079325340647440) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948497) (lf 963869282075836468) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464107210014928) (lf 134151425392676) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1409392645) (lf 3293443) (lf 8560036937906308562980) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 783718705078321192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548443) (lf 963853888913047576) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 13288824902) (lf 6510338135) (lf 6510338135))) (node (node (lf 7379454317793297612932) (lf 3359023) (lf 9003056050843736145988) (lf 7379454317793297612932)) (node (lf 8560118009301034123428) (lf 1008906378532118582) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1728707) (lf 6641602578033813061672) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 140749300629512) (lf 1892455) (lf 1892455))) (node (node (lf 97316511015053) (lf 3490145) (lf 97316511015053) (lf 97316511015053)) (node (lf 7010555477762724118670) (lf 6420178585559972954128) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262142083443753096) (lf 8855446056262632734764) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175177901) (lf 107762072190996) (lf 16175177901) (lf 16175177901))) (node (node (lf 118209782145171) (lf 89619862028304) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424759972) (lf 1080943082922934288) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509879364) (lf 1008906378532192310) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852679221) (lf 13154779204) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 7231862348606289805445) (lf 3211535) (lf 140749837746214) (lf 7231862348606289805445)) (node (lf 30239724216359) (lf 819749701120606252) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559213) (lf 6715389548831227346974) (lf 12953559213) (lf 12953559213)) (node (lf 140752589652184) (lf 101166076878884) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 5167489035) (lf 3391803) (lf 5167489035) (lf 5167489035)) (node (lf 1417261) (lf 1008911880586788928) (lf 1417261) (lf 1417261)) (node (lf 12027736550504451858498) (lf 864783492532666408) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911047) (lf 1153049057083326472) (lf 16040911047) (lf 16040911047))) (node (node (lf 10109185075051545919507) (lf 3162479) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 106114751766697) (lf 8264898028930557345808) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027415751) (lf 864786791604420654) (lf 14027415751) (lf 14027415751)) (node (lf 1958123) (lf 9002893894868871446548) (lf 1958123) (lf 1958123))) (node (node (lf 101715094462613) (lf 774708756306296856) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957911) (lf 8264852997332330070040) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 1008911876090396736) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880247) (lf 15973417070) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10134610055) (lf 3473689) (lf 118760544796742) (lf 10134610055)) (node (lf 6715398561535624495238) (lf 819750800632234030) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819292335) (lf 7084360459103108497438) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 127557845606504) (lf 1925351) (lf 1925351))) (node (node (lf 94567664820356) (lf 3342661) (lf 94567664820356) (lf 94567664820356)) (node (lf 103915728511141) (lf 117653516156963) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453641) (lf 6715398563727063498796) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789388457) (lf 130851279847436) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 83418980840614172431630340) (lf 3375481) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 783705505637187600) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 819754093328646196) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792527921232) (lf 17181098006) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 156134677839884) (lf 878294296917508126) (lf 156134677839884) (lf 156134677839884)) (node (lf 9076653869361651925142) (lf 6641611576436974796824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622395033) (lf 1008923970718318676) (lf 123709622395033) (lf 123709622395033)) (node (lf 17248919773) (lf 134153707094086) (lf 17248919773) (lf 17248919773))))) (node (node (node (node (lf 1597575) (lf 17248952545) (lf 17181769832) (lf 1597575)) (node (lf 417827) (lf 107212987531294) (lf 417827) (lf 417827)) (node (lf 516157) (lf 864774696439644184) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 9933119508) (lf 1728715) (lf 1728715))) (node (node (lf 92919001325703) (lf 3162407) (lf 1099005864776204392) (lf 92919001325703)) (node (lf 128104447402121) (lf 98966985867316) (lf 128104447402121) (lf 128104447402121)) (node (lf 9445602264933595545776) (lf 8265042151815214858270) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6778560549) (lf 17180983304) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745353871) (lf 3359063) (lf 11745353871) (lf 11745353871)) (node (lf 11142328850567594819598) (lf 1080987068958376032) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107668906181) (lf 8265006130714777223212) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722466349) (lf 14496677902) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84023517546404981246148614) (lf 783715955024183312) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11363716799950764670996) (lf 864770298930003984) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 132506252353681) (lf 8855401024664405458996) (lf 132506252353681) (lf 132506252353681)) (node (lf 1990771) (lf 12349390886) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 118759605174308) (lf 4630683653)) (node (lf 125905692598437) (lf 900812295390167080) (lf 125905692598437) (lf 125905692598437)) (node (lf 1466539) (lf 8855401009271242670104) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348688) (lf 1769595) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1006739467) (lf 3375413) (lf 1044953874094161990) (lf 1006739467)) (node (lf 8560118009301034107016) (lf 900827140743299136) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 46734412128261) (lf 6641611585233067819048) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274535) (lf 118759604944904) (lf 7047274535) (lf 7047274535))) (node (node (lf 97316510998665) (lf 3195235) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781505959783715618958) (lf 7379409277394614468624) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663115) (lf 810743595539005486) (lf 1663115) (lf 1663115)) (node (lf 62129856929839) (lf 127553281785876) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118209782145159) (lf 963849490866397200) (lf 118209782145159) (lf 118209782145159)) (node (lf 9002857885867424645268) (lf 8265105194513416765456) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 8855401025763917086774) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13724904574675183108148) (lf 15570698344) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2617319431) (lf 3457297) (lf 1153049059096592422) (lf 2617319431)) (node (lf 56628540203047) (lf 878307491996762156) (lf 56628540203047) (lf 56628540203047)) (node (lf 1548461) (lf 7895981169550786134046) (lf 1548461) (lf 1548461)) (node (lf 876645) (lf 101166211096614) (lf 876645) (lf 876645))) (node (node (lf 42334217707533) (lf 3350935) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403915789) (lf 1080969471201927232) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027736550504384708614) (lf 8855301938875533361192) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 828743704692031500) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 3375473) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607917) (lf 7084324422609508073488) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027382927) (lf 900815588086579246) (lf 14027382927) (lf 14027382927)) (node (lf 16040911023) (lf 8707908119275567382548) (lf 16040911023) (lf 16040911023))) (node (node (lf 101715094446217) (lf 819738699561877528) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802505339063) (lf 756688305382555672) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164807) (lf 8855446067257749012544) (lf 135804116164807) (lf 135804116164807)) (node (lf 1112522164304265398) (lf 108864805060676) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13356032135) (lf 3440925) (lf 118761215885392) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 900815587817930787) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564847) (lf 7896017198347805163550) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 78074452492296) (lf 1990891) (lf 1990891))) (node (node (lf 25839664226311) (lf 3260743) (lf 25839664226311) (lf 25839664226311)) (node (lf 130304007577741) (lf 123151745384515) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259970569) (lf 783720898799976492) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461608) (lf 6125057699778824273932) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 83572884127876) (lf 3539321) (lf 83572884127876) (lf 83572884127876)) (node (lf 7717969971) (lf 6715425569931664982032) (lf 7717969971) (lf 7717969971)) (node (lf 53331750395921) (lf 7379562419573154644020) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419363561) (lf 140751985098774) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1279072875734794252) (lf 783713201077731358) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 106115288719541) (lf 783709903146827800) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311374549144) (lf 10402988040) (lf 119311374549144) (lf 119311374549144)) (node (lf 140753864851644) (lf 127557308317776) (lf 140753864851644) (lf 140753864851644)))))) (node (node (node (node (node (lf 548871) (lf 17249001663) (lf 17181573200) (lf 548871)) (node (lf 1288081174635470862) (lf 819741998096760862) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 101717107875993) (lf 7084360455804573614104) (lf 101717107875993) (lf 101717107875993)) (node (lf 761931) (lf 118757658787848) (lf 761931) (lf 761931))) (node (node (lf 40133852274697) (lf 3408159) (lf 134154915545204) (lf 40133852274697)) (node (lf 57727112224777) (lf 963877534318641198) (lf 57727112224777) (lf 57727112224777)) (node (lf 175926223028284) (lf 7896026205547059920926) (lf 175926223028284) (lf 175926223028284)) (node (lf 1597603) (lf 91268592222216) (lf 1597603) (lf 1597603))) (node (node (lf 9961448974183116652550) (lf 3391821) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707709976289488486540) (lf 123151745450019) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455614661) (lf 810742496564248620) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 140751985016844) (lf 7449976939) (lf 7449976939))) (node (node (lf 17044108140563) (lf 94568939282476) (lf 17044108140563) (lf 17044108140563)) (node (lf 16308936883) (lf 8264952072126085890064) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192721) (lf 8855301945472603127860) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856689) (lf 107763145932836) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1597587) (lf 17248821441) (lf 135255903092846) (lf 1597587)) (node (lf 1351717) (lf 1008895937332641822) (lf 1351717) (lf 1351717)) (node (lf 516139) (lf 900803493458673688) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 11141079078) (lf 6510321749) (lf 6510321749))) (node (node (lf 92919001391241) (lf 3457321) (lf 972886384317087812) (lf 92919001391241)) (node (lf 128105521160357) (lf 1008913530995081268) (lf 128105521160357) (lf 128105521160357)) (node (lf 565315) (lf 1080950779504328734) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 972868788104249352) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361898505) (lf 3391835) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403519221927) (lf 7084234350616960499728) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035209) (lf 963864884029259820) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429720636300764741676) (lf 17181032462) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 100615985504407) (lf 864780748316999696) (lf 100615985504407) (lf 100615985504407)) (node (lf 103916265447589) (lf 900799095949033488) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704933395) (lf 7896071254737473241142) (lf 5704933395) (lf 5704933395)) (node (lf 16443662515) (lf 127554489745446) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221568645) (lf 3211529) (lf 101166882275366) (lf 13221568645)) (node (lf 125905692565637) (lf 1008898681950724136) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362575925) (lf 756691603917439006) (lf 4362575925) (lf 4362575925)) (node (lf 193520556802128) (lf 16375832692) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 11476787339) (lf 3359031) (lf 140751985573968) (lf 11476787339)) (node (lf 11745468587) (lf 105558753935395) (lf 11745468587) (lf 11745468587)) (node (lf 125357748953282) (lf 810740297004122152) (lf 125357748953282) (lf 125357748953282)) (node (lf 6912794663) (lf 7674737322161552801800) (lf 6912794663) (lf 6912794663))) (node (node (lf 936828446616682632) (lf 3211625) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 132503030849709) (lf 8855148803294062952464) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928820162573) (lf 7084369475098456277038) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194347) (lf 17181081620) (lf 16175194347) (lf 16175194347))) (node (node (lf 7896026205551489900678) (lf 1008913528579162128) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437260579116744491030) (lf 6641539518842936737816) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12618104422856248672326) (lf 8265042170506912530496) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986896983) (lf 2097328) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 2617434119) (lf 3162391) (lf 17181376688) (lf 2617434119)) (node (lf 100617059377319) (lf 963864889196724268) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228309039) (lf 7084333437505344225310) (lf 4228309039) (lf 4228309039)) (node (lf 942147) (lf 14497022107) (lf 942147) (lf 942147))) (node (node (lf 95117487743115) (lf 3506497) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068532865973856010252) (lf 963880284506996808) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14430036103) (lf 1008898681950797864) (lf 14430036103) (lf 14430036103)) (node (lf 7584161893) (lf 12349177868) (lf 7584161893) (lf 7584161893))) (node (node (lf 3556974613) (lf 3391859) (lf 3556974613) (lf 3556974613)) (node (lf 132504104607889) (lf 8264916043329066860560) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040648847) (lf 1008901980485681198) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946257) (lf 12349259798) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 972861642219094152) (lf 83567984533528) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135801968418983) (lf 6715389545532692463640) (lf 135801968418983) (lf 135801968418983)) (node (lf 972895731106496662) (lf 8855446071655795523656) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 206716105818216) (lf 134153572876356) (lf 206716105818216) (lf 206716105818216))))) (node (node (node (node (lf 1138821) (lf 140753999085758) (lf 16376332404) (lf 1138821)) (node (lf 104464276209814) (lf 864777994370547742) (lf 104464276209814) (lf 104464276209814)) (node (lf 106115288604825) (lf 8855247886883911794712) (lf 106115288604825) (lf 106115288604825)) (node (lf 1007711) (lf 9396248588) (lf 1007711) (lf 1007711))) (node (node (lf 79791760533807327459983364) (lf 3522847) (lf 140753998577782) (lf 79791760533807327459983364)) (node (lf 97318121824421) (lf 1008913530592428078) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691389105) (lf 864777994974527518) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852597349) (lf 108860778528776) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938927759) (lf 3178833) (lf 96217938927759) (lf 96217938927759)) (node (lf 25841409253391) (lf 131948912214083) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311039013063) (lf 819749695282135084) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906726059) (lf 82472901722126) (lf 15906726059) (lf 15906726059))) (node (node (lf 30238650327059) (lf 684626312694005776) (lf 30238650327059) (lf 30238650327059)) (node (lf 1482805) (lf 819734302119346192) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 963869282075770932) (lf 14027399313) (lf 14027399313)) (node (lf 141303419314353) (lf 127554355527716) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 17181884534) (lf 1409359877)) (node (lf 88253503491431971867082756) (lf 1080950779504255006) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564861) (lf 963853888912982040) (lf 1564861) (lf 1564861)) (node (lf 761941) (lf 1507451) (lf 761941) (lf 761941))) (node (node (lf 6198790635083801870468) (lf 3457325) (lf 1044953873959944260) (lf 6198790635083801870468)) (node (lf 128104984289417) (lf 100061195821110) (lf 128104984289417) (lf 128104984289417)) (node (lf 1614019) (lf 8265105202209998159902) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 118759068073992) (lf 16443547813) (lf 16443547813))) (node (node (lf 1225023080250851336) (lf 3408225) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 131403384971431) (lf 8264825971336519286800) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560226109437932765320) (lf 1080958476085788716) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726061) (lf 91269397528596) (lf 15906726061) (lf 15906726061))) (node (node (lf 118209782161559) (lf 79169938022416) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702591025301) (lf 79170474967056) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 8265042165009354391606) (lf 14430134419) (lf 14430134419)) (node (lf 1108019665060905138) (lf 135251071254566) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 11074183301) (lf 3244301) (lf 118759605190694) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 783720904101576748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 499765) (lf 8855193846986918133790) (lf 499765) (lf 499765)) (node (lf 141302345441489) (lf 2097275) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1140957195) (lf 3506487) (lf 140753864687732) (lf 1140957195)) (node (lf 15772016811) (lf 963875879145439267) (lf 15772016811) (lf 15772016811)) (node (lf 125357547602052) (lf 819747496795750440) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257863) (lf 1153035862943596552) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 3195245) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783057) (lf 7379454313390888255504) (lf 106114751783057) (lf 106114751783057)) (node (lf 100344827939109294114947084) (lf 8855256906177794457646) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1974511) (lf 882806691967041556) (lf 1974511) (lf 1974511))) (node (node (lf 153933305790484) (lf 734173610880778264) (lf 153933305790484) (lf 153933305790484)) (node (lf 11437512784544503480342) (lf 711652309108768792) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12618104422856248573974) (lf 1008911876090331200) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986667575) (lf 1769656) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 10134560903) (lf 3375385) (lf 1044942877501489220) (lf 10134560903)) (node (lf 127004935774343) (lf 1008913530458210348) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953575599) (lf 7895990176750040891422) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 118760410406980) (lf 1990885) (lf 1990885))) (node (node (lf 774698310208405636) (lf 3195205) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 95119232770189) (lf 10939433036) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 8855401018067335692328) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 14496661516) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5704425477) (lf 3252619) (lf 5704425477) (lf 5704425477)) (node (lf 8855301943827497320592) (lf 7084333429808762830864) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 130855843971214) (lf 8855401021365870575662) (lf 130855843971214) (lf 130855843971214)) (node (lf 1657386792662171752) (lf 130851950936086) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1302683) (lf 1008913529116033048) (lf 1302683) (lf 1302683)) (node (lf 135801968320663) (lf 7895981166252251250712) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509769) (lf 1008923970718318668) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007723) (lf 14497136710) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1138823) (lf 2105585) (lf 130857453863016) (lf 1138823)) (node (lf 303139) (lf 900827138461597726) (lf 303139) (lf 303139)) (node (lf 833265998702641304) (lf 8264961083723387158552) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1810643) (lf 10403037198) (lf 1810643) (lf 1810643))) (node (node (lf 79791760605869320014209028) (lf 3260709) (lf 1044943977549987910) (lf 79791760605869320014209028)) (node (lf 128104984289447) (lf 864790088797028387) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197728433) (lf 8855301933377975222302) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315693605) (lf 130851011411976) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745222795) (lf 3391829) (lf 11745222795) (lf 11745222795)) (node (lf 11142328850567594852390) (lf 1080981565829988419) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119310502125705) (lf 864785691555921964) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129722712141) (lf 12349194254) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 47830836371463) (lf 878294295977984016) (lf 47830836371463) (lf 47830836371463)) (node (lf 11363464594523139899412) (lf 8855256889685120040976) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 132506252353737) (lf 1008905279020630068) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464107210014896) (lf 135250937036836) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 2483134469) (lf 3326211) (lf 101166882258980) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 878297596123529256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564851) (lf 1008889885857841176) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 13288562758) (lf 6510338079) (lf 6510338079))) (node (node (lf 7379454317793767399558) (lf 3408175) (lf 1153049061109858372) (lf 7379454317793767399558)) (node (lf 8560081976655523119240) (lf 1008913531129298998) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1613893) (lf 7084324435803647606824) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 882806691161735176) (lf 7449944167) (lf 7449944167))) (node (node (lf 114908697059469) (lf 3514795) (lf 114908697059469) (lf 114908697059469)) (node (lf 8781505959783715651750) (lf 6641539514444890226704) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1663051) (lf 6715425586424339398702) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 108861583835156) (lf 15906676909) (lf 15906676909))) (node (node (lf 100615985488007) (lf 79170474893328) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002857885867424759956) (lf 963849490866536464) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544200348022960848916) (lf 1080963973643862070) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7852564565) (lf 13288996934) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1105927) (lf 3244303) (lf 8560172046994641551398) (lf 1105927)) (node (lf 25841275035655) (lf 878301994438541356) (lf 25841275035655) (lf 25841275035655)) (node (lf 1581245) (lf 7084324430306089467934) (lf 1581245) (lf 1581245)) (node (lf 140752589652176) (lf 118758262923300) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1140957189) (lf 3440955) (lf 1140957189) (lf 1140957189)) (node (lf 24741897609229) (lf 1008911876090257472) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027664485213765386246) (lf 864783493069537320) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911015) (lf 78074720927756) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (node (lf 97318390276241) (lf 6420241635954756255760) (lf 97318390276241) (lf 97318390276241)) (node (lf 16040730827) (lf 7896071250339426730030) (lf 16040730827) (lf 16040730827)) (node (lf 16040943791) (lf 1153035863748902932) (lf 16040943791) (lf 16040943791))) (node (node (lf 101715094462601) (lf 878296495538143256) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669491) (lf 8855148807692109463576) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415303) (lf 1080969471202066496) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 16376070260) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11208351879) (lf 3522841) (lf 1044943977013116998) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 864786790262095907) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819292319) (lf 7379508364282998194206) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 130856380489838) (lf 1990887) (lf 1990887))) (node (node (lf 1171471) (lf 3162439) (lf 1171471) (lf 1171471)) (node (lf 97318390243469) (lf 117653516156995) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 7084333445201925619756) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 134149814779916) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 99516071190675) (lf 3408249) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 7895990169053459496976) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 819754093865517108) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107241) (lf 7305658333195195957270) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 156136825323532) (lf 774708756708950046) (lf 156136825323532) (lf 156136825323532)) (node (lf 9076626847213796245654) (lf 6715398552731947221016) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866687688) (lf 1080981565829988436) (lf 123159866687688) (lf 123159866687688)) (node (lf 17248919741) (lf 135253218738246) (lf 17248919741) (lf 17248919741))))) (node (node (node (node (lf 1204363) (lf 17248952513) (lf 130857722298476) (lf 1204363)) (node (lf 1351843) (lf 86867056287774) (lf 1351843) (lf 1351843)) (node (lf 499763) (lf 864774696976515096) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 101165472841748) (lf 1728667) (lf 1728667))) (node (node (lf 110511187370119) (lf 3211559) (lf 1108013064030961768) (lf 110511187370119)) (node (lf 101716705222821) (lf 98966985932852) (lf 101716705222821) (lf 101716705222821)) (node (lf 1153027620231151800) (lf 8855337962174994251806) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 792723703497785352) (lf 15906709733) (lf 15906709733))) (node (node (lf 6420178585566483398790) (lf 3408215) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524510375) (lf 5829855753602429288464) (lf 97318524510375) (lf 97318524510375)) (node (lf 119310502109321) (lf 8855301941074556616748) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429734148749317144652) (lf 127552879132686) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 87421443301523) (lf 878297594512916496) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973740197) (lf 7896071233846752313360) (lf 101716973740197) (lf 101716973740197)) (node (lf 1080987069898621072) (lf 8855446060660679245876) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7986913395) (lf 107763280150566) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 1062950678135930916) (lf 4630814725)) (node (lf 99517145063557) (lf 900812289283219496) (lf 99517145063557) (lf 99517145063557)) (node (lf 1466523) (lf 8855446045267516456984) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 15570526312) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 2885787659) (lf 3391797) (lf 140751985492038) (lf 2885787659)) (node (lf 1400875) (lf 105558217064483) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 7084333443002902364200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 1044936277747367944) (lf 7449927751) (lf 7449927751))) (node (node (lf 114908697043081) (lf 3309923) (lf 114908697043081) (lf 114908697043081)) (node (lf 8781505959233624260750) (lf 711647911062257680) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551710789) (lf 810743596075876398) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856897071) (lf 129752305074196) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6715326495144419672198) (lf 963877532305375248) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 8855401004873196158992) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509764628) (lf 8855446061760190873654) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16443662517) (lf 15839133804) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4764803079) (lf 3522833) (lf 107764488994884) (lf 4764803079)) (node (lf 88858040197222780681601030) (lf 900827139401121836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564735) (lf 8264916051025648255006) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 118758397141030) (lf 942181) (lf 942181))) (node (node (lf 3020005381) (lf 3375425) (lf 3020005381) (lf 3020005381)) (node (lf 11068316684945203691532) (lf 1080971125838446656) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14430052551) (lf 8265042157312772997160) (lf 14430052551) (lf 14430052551)) (node (lf 9076870068535266164902) (lf 8707529812508821061644) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 7379472327789397770256) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040730767) (lf 8265042160611307880494) (lf 16040730767) (lf 16040730767)) (node (lf 16040911023) (lf 1153049057888632852) (lf 16040911023) (lf 16040911023))) (node (node (lf 119307280490633) (lf 864780748853870616) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107859607) (lf 7895963151853741735960) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 109956800544840) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913385) (lf 114362363281476) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 7305658333200028598407) (lf 3473693) (lf 1044949474571255888) (lf 7305658333200028598407)) (node (lf 1384489) (lf 900827139535339566) (lf 1384489) (lf 1384489)) (node (lf 1564831) (lf 8264952079822667284510) (lf 1564831) (lf 1564831)) (node (lf 1925315) (lf 81372987424776) (lf 1925315) (lf 1925315))) (node (node (lf 25840603766799) (lf 3293511) (lf 25840603766799) (lf 25840603766799)) (node (lf 130303739076749) (lf 123158389325900) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874249) (lf 8264925065921484406828) (lf 57729796874249) (lf 57729796874249)) (node (lf 8855486620552901755048) (lf 101166882062348) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 98966248267922) (lf 3187075) (lf 98966248267922) (lf 98966248267922)) (node (lf 7717937171) (lf 7084360451406527102992) (lf 7717937171) (lf 7717937171)) (node (lf 62127843418129) (lf 864790089602433076) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074417) (lf 1153049058022850582) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1302559) (lf 878297595452440606) (lf 1302559) (lf 1302559)) (node (lf 101717107974313) (lf 7895990173451506008088) (lf 101717107974313) (lf 101717107974313)) (node (lf 1008925627905540248) (lf 9127813128) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 140753864720572) (lf 129756331606096) (lf 140753864720572) (lf 140753864720572)))))) (node (node (node (node (node (lf 548883) (lf 17248936127) (lf 15571026024) (lf 548883)) (node (lf 10551960982613777367054) (lf 878301993499017246) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115288703145) (lf 810731500911099928) (lf 106115288703145) (lf 106115288703145)) (node (lf 1007709) (lf 1044920334828765192) (lf 1007709) (lf 1007709))) (node (node (lf 40134926016521) (lf 3440927) (lf 17181638832) (lf 40134926016521)) (node (lf 1333122667058085924) (lf 1008901980485435427) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 175926223028284) (lf 8264961087021922041886) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 11812274184) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9961448981879698046982) (lf 3457357) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8707709974640019669132) (lf 123156241842260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125765) (lf 8264952087519248678956) (lf 119310502125765) (lf 119310502125765)) (node (lf 109412288176133265261412394) (lf 8707908114877520871436) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 30238650343447) (lf 98966985793588) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388627) (lf 8855247882485865283600) (lf 12282388627) (lf 12282388627)) (node (lf 12396716465226405969936) (lf 8265042163909842763828) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419347121) (lf 108862657576996) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 17181818990) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 1008893184392585246) (lf 29140078370853) (lf 29140078370853)) (node (lf 1007679) (lf 8265042148516679974936) (lf 1007679) (lf 1007679)) (node (lf 6510321741) (lf 1441947) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187435657) (lf 3375405) (lf 972891881875308612) (lf 110511187435657)) (node (lf 128104447385737) (lf 864791188308672547) (lf 128104447385737) (lf 128104447385737)) (node (lf 581699) (lf 963857187447930910) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 101166882029576) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361882121) (lf 3440987) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015240155279) (lf 684626313297985552) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107668906121) (lf 1008900880974053420) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429734148748914294828) (lf 118759068123150) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 118208171548823) (lf 864770297789153296) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447573) (lf 7896107262643771342864) (lf 103916265447573) (lf 103916265447573)) (node (lf 7718232147) (lf 8265006136212335362102) (lf 7718232147) (lf 7718232147)) (node (lf 16577880275) (lf 129753513033766) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 10000375941) (lf 3260681) (lf 118759068319782) (lf 10000375941)) (node (lf 125906229436549) (lf 1008913530189774888) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362575917) (lf 756691604454309918) (lf 4362575917) (lf 4362575917)) (node (lf 123709890961617) (lf 16510050422) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13624270987) (lf 3408183) (lf 1099005866923688040) (lf 13624270987)) (node (lf 11611234443) (lf 105564055699520) (lf 11611234443) (lf 11611234443)) (node (lf 109964384813188) (lf 8264952085320225423400) (lf 109964384813188) (lf 109964384813188)) (node (lf 108203214782563847118569510) (lf 972886380290555912) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 7674638247921714299016) (lf 3309929) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 106114751783081) (lf 6641584550441164013584) (lf 106114751783081) (lf 106114751783081)) (node (lf 59928551661581) (lf 7379517380278345973806) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194347) (lf 828753600833699860) (lf 16175194347) (lf 16175194347))) (node (node (lf 7896026205551422750854) (lf 1080953530431176720) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512784544503578662) (lf 6715326495137909162008) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12617996332616565440534) (lf 8855337980866691924032) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986896951) (lf 13154844740) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4764917767) (lf 3211543) (lf 891820490170613828) (lf 4764917767)) (node (lf 127005338443943) (lf 1008900880973791267) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228309023) (lf 7379481342685233922078) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 127555698122856) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95117487743109) (lf 3522881) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292645) (lf 1008916280780783688) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466154191170060422) (lf 1080956277062467624) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161865) (lf 107761535320076) (lf 7584161865) (lf 7584161865))) (node (node (lf 5704458261) (lf 3178869) (lf 5704458261) (lf 5704458261)) (node (lf 7084346957107568115856) (lf 8855211853688846254096) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 130855844004038) (lf 1080959575597350958) (lf 130855844004038) (lf 130855844004038)) (node (lf 62129856913489) (lf 108861718052886) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 972878684850667668) (lf 107212584878104) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135801968418967) (lf 7084324427007554584600) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108004270019068054) (lf 117653516222540) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 25233899624) (lf 135253084520516) (lf 25233899624) (lf 25233899624))))) (node (node (node (node (lf 1204357) (lf 17181884606) (lf 16510550134) (lf 1204357)) (node (lf 104464276209806) (lf 878307491057238046) (lf 104464276209806) (lf 104464276209806)) (node (lf 7084382990303170461848) (lf 7084369463003828371480) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 680011) (lf 882790748511567884) (lf 680011) (lf 680011))) (node (node (lf 79791760605864921497911300) (lf 3178789) (lf 891820490707484740) (lf 79791760605864921497911300)) (node (lf 101716168335525) (lf 1080959579020197934) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197744825) (lf 864777995511398430) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258181) (lf 114358336749576) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671497359) (lf 3211601) (lf 10671497359) (lf 10671497359)) (node (lf 61026049810471) (lf 1008923970718318627) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035271) (lf 8264961094718503436332) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 90169483231246) (lf 16040943787) (lf 16040943787))) (node (node (lf 47830836371475) (lf 734173610343907344) (lf 47830836371475) (lf 47830836371475)) (node (lf 29140480991253) (lf 819734302656217104) (lf 29140480991253) (lf 29140480991253)) (node (lf 16175079633) (lf 1008905279020564532) (lf 16175079633) (lf 16175079633)) (node (lf 132506789224625) (lf 129753378816036) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 2483101701) (lf 3227907) (lf 792724804888477732) (lf 2483101701)) (node (lf 88255274414894044227608610) (lf 1080971123556745246) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1548467) (lf 1008889885857775640) (lf 1548467) (lf 1548467)) (node (lf 761933) (lf 13154607172) (lf 761933) (lf 761933))) (node (node (lf 7379382255801213173892) (lf 3506477) (lf 1098997069488488516) (lf 7379382255801213173892)) (node (lf 128105521160329) (lf 1008906378532012067) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630403) (lf 8855401012569777553438) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 1044931879700856840) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225023080250834952) (lf 3440993) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 131403384971407) (lf 8855121781696298680336) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262138234951729288) (lf 8265105209906579554348) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175177957) (lf 11812372500) (lf 16175177957) (lf 16175177957))) (node (node (lf 100615985488019) (lf 107212048007184) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702322458773) (lf 963849490866470928) (lf 134702322458773) (lf 134702322458773)) (node (lf 1089988771729391762) (lf 100061195894838) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 17181229094) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221666949) (lf 3293453) (lf 1044936279760633894) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 878297596391964716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 499757) (lf 6420241643651337650206) (lf 499757) (lf 499757)) (node (lf 1153045214430691536) (lf 747687708499165220) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 42332338626571) (lf 3522871) (lf 140753998905462) (lf 42332338626571)) (node (lf 15771984011) (lf 963875879145463872) (lf 15771984011) (lf 15771984011)) (node (lf 1630279) (lf 8264961092519480180776) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 1044953869933412360) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422724115) (lf 3244397) (lf 3422724115) (lf 3422724115)) (node (lf 132504104607919) (lf 756683907872915472) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344827939107644646129676) (lf 7379562416274619760686) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194287) (lf 1062950677062189076) (lf 16175194287) (lf 16175194287))) (node (node (lf 153933305790472) (lf 711652308504789016) (lf 153933305790472) (lf 153933305790472)) (node (lf 93696104730988573316399126) (lf 711652309645639704) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748167) (lf 1080969471202000960) (lf 119311441748167) (lf 119311441748167)) (node (lf 13798700558169410289718) (lf 15570763880) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11208302727) (lf 3408153) (lf 1062957276011003972) (lf 11208302727)) (node (lf 100617059360903) (lf 1080958479508570156) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575583) (lf 8264925058224903012382) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 140750642700356) (lf 1876163) (lf 1876163))) (node (node (lf 94567664820362) (lf 3227973) (lf 94567664820362) (lf 94567664820362)) (node (lf 130303739125925) (lf 5637767235) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 8855446054063609479208) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 127552744914956) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5704687637) (lf 3277175) (lf 5704687637) (lf 5704687637)) (node (lf 8855301943827497287824) (lf 7379481334988652527632) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 130855441318030) (lf 8855446057362144362542) (lf 130855441318030) (lf 130855441318030)) (node (lf 1657386792662171728) (lf 134150485868566) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1269907) (lf 1080947480969371672) (lf 1269907) (lf 1269907)) (node (lf 7010591510958326464662) (lf 8264916047727113371672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509721) (lf 1080981565829988428) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248985325) (lf 127556637229126) (lf 17248985325) (lf 17248985325))))) (node (node (node (node (lf 1204359) (lf 2105569) (lf 134155988795496) (lf 1204359)) (node (lf 319523) (lf 89620801486878) (lf 319523) (lf 319523)) (node (lf 864792845495894168) (lf 8855256894083166552088) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810635) (lf 9530466318) (lf 1810635) (lf 1810635))) (node (node (lf 84122371432583) (lf 3309861) (lf 17181638840) (lf 84122371432583)) (node (lf 101716168335497) (lf 864790095440904244) (lf 101716168335497) (lf 101716168335497)) (node (lf 141300197695665) (lf 900806791993557022) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852564549) (lf 134149546344456) (lf 7852564549) (lf 7852564549))) (node (node (lf 10671480967) (lf 3424597) (lf 10671480967) (lf 10671480967)) (node (lf 11142328842320922066958) (lf 1080987063388209187) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128106595147913) (lf 864785692092792876) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722662989) (lf 108861181181966) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 47832447049751) (lf 774708755769425936) (lf 47832447049751) (lf 47832447049751)) (node (lf 11363716799950764785700) (lf 7379562399781945344016) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 123709085524113) (lf 1080962874132299828) (lf 123709085524113) (lf 123709085524113)) (node (lf 9445818464107209818288) (lf 17181212708) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 1044931881579905060) (lf 4630618117)) (node (lf 99517413531813) (lf 810740302842593320) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564843) (lf 1080947480969510936) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 13959913552) (lf 6376054815) (lf 6376054815))) (node (node (lf 7379454317793767399556) (lf 3457327) (lf 972891882009526342) (lf 7379454317793767399556)) (node (lf 8560118005452542083208) (lf 900825483422728227) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 46734412161093) (lf 774711500521963560) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986815079) (lf 891813890416492552) (lf 7986815079) (lf 7986815079))) (node (node (lf 97316511015049) (lf 3539297) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781442908838841073806) (lf 6715326490739862650896) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7181279307) (lf 7084360467899201519662) (lf 7181279307) (lf 7181279307)) (node (lf 1080994218402152620) (lf 114359142055956) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 118208171532423) (lf 963849490866135056) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002839869819446395028) (lf 1008885487811330064) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308438262509879316) (lf 1008906378532257846) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852564533) (lf 13960085584) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1006706695) (lf 3375377) (lf 1044953871946678310) (lf 1006706695)) (node (lf 56628003282983) (lf 864785690750451747) (lf 56628003282983) (lf 56628003282983)) (node (lf 12685058221) (lf 774706002426953758) (lf 12685058221) (lf 12685058221)) (node (lf 140752589619408) (lf 1044925283906158628) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 3020038157) (lf 3473723) (lf 3020038157) (lf 3020038157)) (node (lf 59926403964965) (lf 1008913531800387648) (lf 59926403964965) (lf 59926403964965)) (node (lf 12027736542807803314182) (lf 7896071247040891846696) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 81373255860236) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013707411) (lf 3244399) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833321) (lf 6641602564839673528336) (lf 132503030833321) (lf 132503030833321)) (node (lf 14027415695) (lf 8265006131814288850990) (lf 14027415695) (lf 14027415695)) (node (lf 16040943791) (lf 1044953870738718740) (lf 16040943791) (lf 16040943791))) (node (node (lf 119307280507017) (lf 783715955561054232) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015777091751) (lf 6346436649659320827928) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 8265105220901695832128) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 16510287990) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208417415) (lf 3375389) (lf 1062958375522631750) (lf 11208417415)) (node (lf 8486285992611741450374) (lf 864786796906020910) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1564855) (lf 810734799445983262) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 17181638779) (lf 1892547) (lf 1892547))) (node (node (lf 17043571204107) (lf 3211591) (lf 17043571204107) (lf 17043571204107)) (node (lf 130304007577765) (lf 123151745384483) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874309) (lf 7379481350381815316524) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789159081) (lf 135249326424076) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 99516071190661) (lf 3424633) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187603) (lf 8264925050528321617936) (lf 3557187603) (lf 3557187603)) (node (lf 44535388905489) (lf 8264961099116549947444) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419363565) (lf 118759605059606) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 156136825651220) (lf 878296495940796446) (lf 156136825651220) (lf 156136825651220)) (node (lf 9076653869361651826838) (lf 7084333434206809341976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627905540248) (lf 1080987063388209236) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16443613373) (lf 17181491270) (lf 16443613373) (lf 16443613373))))) (node (node (node (node (lf 1335435) (lf 17248821441) (lf 135255768875116) (lf 1335435)) (node (lf 1368227) (lf 963859941058854942) (lf 1368227) (lf 1368227)) (node (lf 499755) (lf 7896071238244798824472) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 10403102742) (lf 1663131) (lf 1663131))) (node (node (lf 92919001325701) (lf 3260711) (lf 1099008063799459948) (lf 92919001325701)) (node (lf 97318121808009) (lf 1008905279020367907) (lf 97318121808009) (lf 97318121808009)) (node (lf 1153027620231151792) (lf 86867056361502) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443580645) (lf 972867688592605192) (lf 16443580645) (lf 16443580645))) (node (node (lf 1187857) (lf 3424599) (lf 1187857) (lf 1187857)) (node (lf 97318524510351) (lf 6346364587667236257808) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595131529) (lf 900814488574951468) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429734148749317144620) (lf 129751902421006) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 100615582834835) (lf 810727101253836816) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973740181) (lf 8265006115321614434320) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 7379562420672666271798) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 108862791794726) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 1098979475154960420) (lf 9463472261)) (node (lf 125906229469349) (lf 92369916100648) (lf 125906229469349) (lf 125906229469349)) (node (lf 1400987) (lf 6641584558137745408030) (lf 1400987) (lf 1400987)) (node (lf 193520556818524) (lf 15570264168) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 5033287691) (lf 3424565) (lf 1044953874765250640) (lf 5033287691)) (node (lf 3154485291) (lf 105564055633984) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115941660810297348) (lf 7895990182247599030312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 7674728314962298044424) (lf 7449927719) (lf 7449927719))) (node (node (lf 114910844559501) (lf 3342691) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318524526761) (lf 711647911599128592) (lf 97318524526761) (lf 97318524526761)) (node (lf 42336231399437) (lf 7896017207143898185774) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648379043718709350) (lf 130851816718356) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 7895918115861830975622) (lf 1008885487810928656) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 30239992635415) (lf 8855446040869469945872) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 900825483691229248) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 15973351534) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1543626759) (lf 3358995) (lf 14497022128) (lf 1543626759)) (node (lf 88859811120685952419553314) (lf 94568939356204) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592311) (lf 8855211861385427648542) (lf 4362592311) (lf 4362592311)) (node (lf 843843) (lf 1044926383417786406) (lf 843843) (lf 843843))) (node (node (lf 5167489029) (lf 3408193) (lf 5167489029) (lf 5167489029)) (node (lf 11068532865973856059428) (lf 109962102145096) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15503794375) (lf 8855337967672552390696) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 90169349013516) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3457393) (lf 1220629) (lf 1220629)) (node (lf 106114751733905) (lf 774698305845559312) (lf 106114751733905) (lf 106114751733905)) (node (lf 16040681671) (lf 8855337970971087274030) (lf 16040681671) (lf 16040681671)) (node (lf 1958063) (lf 9003074038853966594068) (lf 1958063) (lf 1958063))) (node (node (lf 119309428007061) (lf 878307490654584856) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802102669479) (lf 8264898033328603856920) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 963880277192048712) (lf 135804116164759) (lf 135804116164759)) (node (lf 206716105818216) (lf 14497120324) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 1122313) (lf 3490077) (lf 140751448440912) (lf 1122313)) (node (lf 22542605918217) (lf 95668450983982) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 8855247890182446678046) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 6124994647185017716744) (lf 1925283) (lf 1925283))) (node (node (lf 25840603750411) (lf 3342663) (lf 25840603750411) (lf 25840603750411)) (node (lf 6936768500368374268044) (lf 131952334995532) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12101532530700077023300) (lf 8855220876281263800364) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1049465172316979368) (lf 118759068106764) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 98966046916740) (lf 3219847) (lf 98966046916740) (lf 98966046916740)) (node (lf 92487031301390908245950482) (lf 810727102864588816) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62128917192777) (lf 864790090139303988) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363505) (lf 91270471270436) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1288063580368977934) (lf 810737553727979550) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 101717107974297) (lf 8264925054926368129048) (lf 101717107974297) (lf 101717107974297)) (node (lf 123159866572952) (lf 738675560167014408) (lf 123159866572952) (lf 123159866572952)) (node (lf 140753327849660) (lf 130855843250256) (lf 140753327849660) (lf 140753327849660)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16577847487) (lf 15839461484) (lf 77978150488493595035746308)) (node (lf 855771350710796430) (lf 864777994168983582) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288703129) (lf 7896017195049270280216) (lf 106115288703129) (lf 106115288703129)) (node (lf 778323) (lf 140747891343368) (lf 778323) (lf 778323))) (node (node (lf 40134926082057) (lf 3473695) (lf 1099005864239333480) (lf 40134926082057)) (node (lf 1333122667058085896) (lf 1008901984982138926) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 21475369022) (lf 8855256897381701435422) (lf 21475369022) (lf 21475369022)) (node (lf 1876069) (lf 12349145096) (lf 1876069) (lf 1876069))) (node (node (lf 9731956875) (lf 3490125) (lf 9731956875) (lf 9731956875)) (node (lf 8707709976289488437388) (lf 123151745450051) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147973) (lf 8855247897879028072492) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 1153049057351761932) (lf 16040960235) (lf 16040960235))) (node (node (lf 47830836387863) (lf 131952334995523) (lf 47830836387863) (lf 47830836387863)) (node (lf 16308953267) (lf 7084369458605781860368) (lf 16308953267) (lf 16308953267)) (node (lf 15101206729) (lf 8855337974269622157364) (lf 15101206729) (lf 15101206729)) (node (lf 132507057660081) (lf 114360215797796) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1089541) (lf 3187075) (lf 135256305746036) (lf 1089541)) (node (lf 55528894308389) (lf 1008913529518686238) (lf 55528894308389) (lf 55528894308389)) (node (lf 417835) (lf 8855337958876459368472) (lf 417835) (lf 417835)) (node (lf 794717) (lf 1441915) (lf 794717) (lf 794717))) (node (node (lf 110512261177481) (lf 3391789) (lf 8560226106682844512324) (lf 110512261177481)) (node (lf 101716705222793) (lf 864791194952532022) (lf 101716705222793) (lf 101716705222793)) (node (lf 614467) (lf 1008893184392724510) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 882802293115224072) (lf 15906676901) (lf 15906676901))) (node (node (lf 1224988445433233416) (lf 3318163) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 131403519221903) (lf 684626313834856464) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443769540) (lf 1080958476085723180) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175177963) (lf 792716007721582612) (lf 16175177963) (lf 16175177963))) (node (node (lf 100615582834823) (lf 878307490117713936) (lf 100615582834823) (lf 100615582834823)) (node (lf 101716973625493) (lf 8265042144118633463824) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839151123) (lf 8855301946572114755638) (lf 5839151123) (lf 5839151123)) (node (lf 16577880243) (lf 130853024677926) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11074117765) (lf 3293449) (lf 1044931881714122790) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 1080956280485314600) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 532541) (lf 7895963155152276619294) (lf 532541) (lf 532541)) (node (lf 141302345474265) (lf 16509788278) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 7453250302387237781643) (lf 3424567) (lf 140753059381352) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 105558753960000) (lf 15772000427) (lf 15772000427)) (node (lf 1026930679425286276) (lf 8855247895680004816936) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040927463) (lf 972891877848776712) (lf 16040927463) (lf 16040927463))) (node (node (lf 936845489248256136) (lf 3342697) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 97318524493969) (lf 6715371526736136437776) (lf 97318524493969) (lf 97318524493969)) (node (lf 100344237589254090412032012) (lf 819750794793762862) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194343) (lf 118759068172308) (lf 16175194343) (lf 16175194343))) (node (node (lf 1253401) (lf 1080943082922860560) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578646) (lf 7084261376612771282968) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12618104422856248672278) (lf 105558754033728) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986798679) (lf 13289062470) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 4765048839) (lf 3277079) (lf 936856486444400708) (lf 4765048839)) (node (lf 100616656707719) (lf 1008900885470511148) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228243487) (lf 783713201681711134) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 127555697860712) (lf 1892581) (lf 1892581))) (node (node (lf 774698310208405636) (lf 3547567) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292621) (lf 1080973869248479267) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 1008898681950863400) (lf 1646665) (lf 1646665)) (node (lf 7584161833) (lf 108861046964236) (lf 7584161833) (lf 7584161833))) (node (node (lf 46732801155093) (lf 3277173) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855301943827497320616) (lf 6641611572038928285712) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 114362766901390) (lf 1008901980485746734) (lf 114362766901390) (lf 114362766901390)) (node (lf 62129722695761) (lf 114359276273686) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 972878684850667656) (lf 89620398899224) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105015642742935) (lf 774702703892070424) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004270018969750) (lf 123151745450060) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 25233883240) (lf 17181474884) (lf 25233883240) (lf 25233883240))))) (node (node (node (node (lf 1335429) (lf 17181819070) (lf 2097368) (lf 1335429)) (node (lf 855771350710796430) (lf 900809546275553310) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864792845495992488) (lf 819738700165857304) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1007699) (lf 936833944040112140) (lf 1007699) (lf 1007699))) (node (node (lf 79791760605869319544422404) (lf 3195173) (lf 1044942878038360132) (lf 79791760605869319544422404)) (node (lf 101716705222823) (lf 1080959575597277230) (lf 101716705222823) (lf 101716705222823)) (node (lf 141300197744817) (lf 7896071241543333707806) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258149) (lf 14496628744) (lf 7047258149) (lf 7047258149))) (node (node (lf 11745239183) (lf 3244369) (lf 11745239183) (lf 11745239183)) (node (lf 61026049777679) (lf 1008923970718318659) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614601) (lf 8855256905078282829868) (lf 114912455614601) (lf 114912455614601)) (node (lf 1071986469458493610) (lf 91268994875406) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 47832446984211) (lf 878288798419763216) (lf 47832446984211) (lf 47832446984211)) (node (lf 64324987412517) (lf 7896026197850478526480) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101206673) (lf 1080962874132234292) (lf 15101206673) (lf 15101206673)) (node (lf 141303419117745) (lf 130852890460196) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 4630585349) (lf 3260675) (lf 972868789983297572) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 774711505823563816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548459) (lf 1080947480969445400) (lf 1548459) (lf 1548459)) (node (lf 1843421) (lf 13154345028) (lf 1843421) (lf 1843421))) (node (node (lf 7379454313395251101828) (lf 3522861) (lf 140751985475652) (lf 7379454313395251101828)) (node (lf 6789194545579406164104) (lf 1008906383028650038) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1663171) (lf 8855446048566051340318) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 1062946278210371592) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79724190736521) (lf 3473761) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403384938639) (lf 6346391609265000529936) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443769480) (lf 8855401020266358947884) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057823917) (lf 12349243412) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118208171532435) (lf 79170474631184) (lf 118208171532435) (lf 118208171532435)) (node (lf 6936804533563976614036) (lf 1008885487811264528) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 963870381587398710) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679253) (lf 1507504) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 13221798021) (lf 3162383) (lf 1107986674543935526) (lf 13221798021)) (node (lf 1368103) (lf 810742501865848876) (lf 1368103) (lf 1368103)) (node (lf 12953559221) (lf 6641602572536254922782) (lf 12953559221) (lf 12953559221)) (node (lf 123709823844560) (lf 747687706351681572) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 3020005387) (lf 3359035) (lf 3020005387) (lf 3020005387)) (node (lf 8633859947400709554314) (lf 1008911876090232867) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 56630687899719) (lf 7379562412976084877352) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577847527) (lf 140751984984072) (lf 16577847527) (lf 16577847527))) (node (node (lf 5570207763) (lf 3309933) (lf 5570207763) (lf 5570207763)) (node (lf 132503030849681) (lf 7895963147455695224848) (lf 132503030849681) (lf 132503030849681)) (node (lf 100344827939109294114897932) (lf 864786791067549742) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194287) (lf 140749837598740) (lf 16175194287) (lf 16175194287))) (node (node (lf 153933305774088) (lf 756694357796782104) (lf 153933305774088) (lf 153933305774088)) (node (lf 101717107957927) (lf 7895918115857467949080) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415315) (lf 963875879145603136) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880279) (lf 15839199340) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13355786375) (lf 3424537) (lf 140750643134532) (lf 13355786375)) (node (lf 127005875364007) (lf 810743601377476654) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581247) (lf 8855220868584682405918) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 140750776918086) (lf 1876131) (lf 1876131))) (node (node (lf 94567463469188) (lf 3293509) (lf 94567463469188) (lf 94567463469188)) (node (lf 130303739125901) (lf 13086916684) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874311) (lf 6641611587432091074604) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608430249) (lf 129751768203276) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46732801122309) (lf 3309943) (lf 46732801122309) (lf 46732801122309)) (node (lf 8855301943827363070096) (lf 783705505100316688) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1712209) (lf 7084369478396991160372) (lf 1712209) (lf 1712209)) (node (lf 1657386792662138960) (lf 135249997512726) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1269899) (lf 756694358199435294) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925158) (lf 8855211858086892765208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441666201) (lf 1080987063388209228) (lf 119311441666201) (lf 119311441666201)) (node (lf 17248985309) (lf 130855172161606) (lf 17248985309) (lf 17248985309))))) (node (node (node (node (lf 1335431) (lf 2105537) (lf 135255500439656) (lf 1335431)) (node (lf 352291) (lf 86866519416862) (lf 352291) (lf 352291)) (node (lf 864792845361676440) (lf 7379562404179991855128) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810587) (lf 10403086356) (lf 1810587) (lf 1810587))) (node (node (lf 110510650499207) (lf 3326245) (lf 1062977067757174888) (lf 110510650499207)) (node (lf 128105521160359) (lf 864790088998453300) (lf 128105521160359) (lf 128105521160359)) (node (lf 869299194305118384) (lf 900806792530427934) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564517) (lf 135249057988616) (lf 7852564517) (lf 7852564517))) (node (node (lf 11745222791) (lf 3539285) (lf 11745222791) (lf 11745222791)) (node (lf 11142328850567594852366) (lf 1080987063388209219) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311039013061) (lf 7896071249239915102252) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129722662957) (lf 114358739402766) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 84023517438318590189256710) (lf 878296495001272336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363716799950764785684) (lf 864770298393133072) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 132505178546321) (lf 8265105214304626065460) (lf 132505178546321) (lf 132505178546321)) (node (lf 9445818463007429755056) (lf 11812519974) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 140749300858916) (lf 2483200005)) (node (lf 95119098552453) (lf 864783498371137576) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564827) (lf 8265105198911463276568) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 1769627) (lf 1843297) (lf 1843297))) (node (node (lf 1138699) (lf 3195187) (lf 8560226107782356140102) (lf 1138699)) (node (lf 8560118009301034123400) (lf 900825489529700416) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 55531042086981) (lf 8264916056523206393896) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274567) (lf 936849886690279432) (lf 7047274567) (lf 7047274567))) (node (node (lf 114910844559503) (lf 3162467) (lf 114910844559503) (lf 114910844559503)) (node (lf 8781505959783715651726) (lf 7084261372214724771856) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1925323) (lf 7379508373079091216430) (lf 1925323) (lf 1925323)) (node (lf 1957999) (lf 14496727060) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 963859940119330832) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 1080943082922999824) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308434414017740820) (lf 8265105215404137693238) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852433461) (lf 1769648) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1543577607) (lf 3408145) (lf 140751985229862) (lf 1543577607)) (node (lf 30239724199943) (lf 864785697394393132) (lf 30239724199943) (lf 30239724199943)) (node (lf 1548469) (lf 774706002963824670) (lf 1548469) (lf 1548469)) (node (lf 843877) (lf 140748495216676) (lf 843877) (lf 843877))) (node (node (lf 5167521805) (lf 3506491) (lf 5167521805) (lf 5167521805)) (node (lf 33538124849165) (lf 1080969474624847936) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217821732469624815622) (lf 8265006128515753967656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 6051198665889813790732) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 6715389541134645952528) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040730823) (lf 8855301942174068244526) (lf 16040730823) (lf 16040730823)) (node (lf 1958119) (lf 140751985082388) (lf 1958119) (lf 1958119))) (node (node (lf 119309428007063) (lf 810737553325326360) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015777091735) (lf 7084306412609045069848) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415255) (lf 8855401031261475225664) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577650871) (lf 2097336) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13355901063) (lf 3391773) (lf 140750777352262) (lf 13355901063)) (node (lf 8486322021408760414342) (lf 878307492130979886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819226783) (lf 810734799982854174) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 76974940848136) (lf 1892515) (lf 1892515))) (node (node (lf 25839664226315) (lf 3227975) (lf 25839664226315) (lf 25839664226315)) (node (lf 103915728511117) (lf 123156241842252) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120437257) (lf 783720898263105580) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 17181016076) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 810731505810817156) (lf 3449251) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3691405331) (lf 8855220860888101011472) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192781) (lf 8855256909476329340980) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107185) (lf 1153035863883120662) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 156136825651212) (lf 783715955963707422) (lf 156136825651212) (lf 156136825651212)) (node (lf 9076653868811560468630) (lf 7379481339386699038744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687640) (lf 8855446079352376918102) (lf 123159866687640) (lf 123159866687640)) (node (lf 140753864851676) (lf 14497218640) (lf 140753864851676) (lf 140753864851676))))) (node (node (node (node (lf 1597579) (lf 17248952545) (lf 17181802604) (lf 1597579)) (node (lf 1400995) (lf 963857187447791646) (lf 1400995) (lf 1400995)) (node (lf 1007677) (lf 8265006119719660945432) (lf 1007677) (lf 1007677)) (node (lf 120960373571738) (lf 11007123492) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 110511187370117) (lf 3309863) (lf 140753327554668) (lf 110511187370117)) (node (lf 128104984289445) (lf 1008905283517022260) (lf 128104984289445) (lf 128104984289445)) (node (lf 1153027620231119024) (lf 963857187447865374) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638241477) (lf 792724803009429512) (lf 15638241477) (lf 15638241477))) (node (node (lf 9346855575561) (lf 3490135) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015240155303) (lf 6641512492847125954576) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107668971721) (lf 8265042159511796252716) (lf 128107668971721) (lf 128107668971721)) (node (lf 110016382146554406048989228) (lf 130851414065166) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118207768879251) (lf 810737552788455440) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025331) (lf 8855301925681393827856) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839167571) (lf 864791189114060854) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395719213236274) (lf 114360350015526) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 1044953871812460580) (lf 10000343173)) (node (lf 99517413499013) (lf 92369916166184) (lf 99517413499013) (lf 99517413499013)) (node (lf 855787295240175770) (lf 6715371534432717832222) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1585320401457348688) (lf 15838961772) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9597722763) (lf 3506485) (lf 1098997070293794896) (lf 9597722763)) (node (lf 3020251147) (lf 105558217089088) (lf 3020251147) (lf 3020251147)) (node (lf 97926681115943859833552900) (lf 8264925063722461151272) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 972885280778911752) (lf 7986798663) (lf 7986798663))) (node (node (lf 114910844559497) (lf 3424615) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751783085) (lf 7895918111459421437968) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928820162629) (lf 8264952088618760306734) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503521126143666995246) (lf 134150351650836) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7896026205551489900690) (lf 1008895936393117712) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424633258023) (lf 6346391613663047041048) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003847) (lf 900825484228100160) (lf 65426781003847) (lf 65426781003847)) (node (lf 134706416615604) (lf 16376004724) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 2617368583) (lf 3391763) (lf 127555698294888) (lf 2617368583)) (node (lf 88859811084653856798556166) (lf 107213927055404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592303) (lf 6641611579735509680158) (lf 4362592303) (lf 4362592303)) (node (lf 843811) (lf 14496956571) (lf 843811) (lf 843811))) (node (node (lf 5167751181) (lf 3440961) (lf 5167751181) (lf 5167751181)) (node (lf 11068532857727317475340) (lf 109964249628744) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 127008023060679) (lf 92364614500392) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584161895) (lf 91268860657676) (lf 7584161895) (lf 7584161895))) (node (node (lf 3556941843) (lf 3482023) (lf 3556941843) (lf 3556941843)) (node (lf 132504104607913) (lf 774698306382430224) (lf 132504104607913) (lf 132504104607913)) (node (lf 13624729743) (lf 95663149383726) (lf 13624729743) (lf 13624729743)) (node (lf 1974385) (lf 90170020102166) (lf 1974385) (lf 1974385))) (node (node (lf 119309428007049) (lf 900827138058944536) (lf 119309428007049) (lf 119309428007049)) (node (lf 135802102669463) (lf 6420241640352802766872) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 1080973869248512072) (lf 135804116066455) (lf 135804116066455)) (node (lf 206716105818216) (lf 127556503011396) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 13745036271623) (lf 3522845) (lf 129756869034092) (lf 13745036271623)) (node (lf 57727112241189) (lf 107214061273134) (lf 57727112241189) (lf 57727112241189)) (node (lf 175926223028284) (lf 7084369466302363254814) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990851) (lf 7305586267904576503816) (lf 1990851) (lf 1990851))) (node (node (lf 25840603750407) (lf 3424585) (lf 25840603750407) (lf 25840603750407)) (node (lf 8707709976289488486564) (lf 131948912148547) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12101532530700077023240) (lf 7084360466799689891884) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1080992019110232232) (lf 140749300662284) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 98966248267908) (lf 3416479) (lf 98966248267908) (lf 98966248267908)) (node (lf 12282405043) (lf 810727103401459728) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 7896071253637961613364) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507191877809) (lf 11812503588) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1288081172555022350) (lf 810734798842003486) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 106115288719529) (lf 8855220865286147522584) (lf 106115288719529) (lf 106115288719529)) (node (lf 778333) (lf 747682759421771784) (lf 778333) (lf 778333)) (node (lf 134156258083004) (lf 134154378182736) (lf 134156258083004) (lf 134156258083004)))))))
set_option maxRecDepth 524288 in
private def p36746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fd48c35227843a09da4b4c97b12d1024e47a91ba812302440008092a44b0f7413b5223894600bc25e52178956485a910c6c32351487e43b8882a43b0b2c21f51aba35623aa90bc04d242d486e36682930f161be290cc2150d8609827cec6cd1f39485e28c84c8a42b236447e91baa427077c15380b2a42311ec30150f98012006487c42f785ee0b9c21f520fa27223d244fc927113d483617c80eaa417174430f5209a32a25028d0c4ad0a124682903c7a10d521a128ffc4a300ca13ac2e091fd23fe0662902c5fd09b617da901c6a9234547b61e091eca403129426b819723ff219c47c51fd8d7e170426b51fb928a023c423c927108d47e60ea806b01610fd636a806f09c90fce1f9843307e947de01e812f23a547d634e86fca3db08548f651f388de449a429c96b10a547c60068009037547be00481bca3db1ae4031826090cf255c43343b9855a149405943b5877210b41da51eb89b6178289bc079226d47a62c68652a3cf1d2c404514388f2450a0e1c475101906fe0e18015037d47967438fcd05063e028f1c21b008e091a8f0c4610c6645e20a9c15302ed477e32885210ca5164e3178593103e194a455c95f115503162b58565018a046a457c8e7115d477615e8316a3b7044401251d987b20f4c21f51d788e20fb24a3c8d9128d209e4138940845f084c01982d9045d475605f811aa3a702fc07551d1a24610fc3d38388a39f1e843df51cd843a09e636b8278a397193c8e4c6150ac9471e2178435238b0d4424e48c792ee231a8e1c2ff060e0b14074420d88ee08328e0c0bf01d146fe10f82c5004946a602d91a891e711ac24b4827904e23cc26a51bd802e1a128ddc6c309ab129426a44c38956130a8dcc4a500ce135a8dbc4ab236d259e4ab8966a36f010c26551b586fe10fa8d9c04d02f146c610e86d30d0946be44c8840a35b01a48c2488f911e46ae4be8842a353129426a808d234f23cc4bd8840922b25dc48a51a58eba046c2b351a38956146c8d0c04309911e9634287a50c3d467e36386f8a33b001c446897b1049466e22f8480a333111c24149758fc220de41b89748977128c25d44d1894a13428cbc88d232b25ec47951939efe3ee413f8f96a323084c117518f80d602b28c6c0790acd462e251868d09ea12ea8c4c84b1121461e174843ea30b0b0c061811aa307054c0bc420f834a083a078c47b101d03b6076800b01e146062bc8128a1fb11cc87e5179a2f218f28bfc7d7101945f62328185040145ee31f9179890a45de498893311c5180e0f5820a8a9f11bc40e880d0d9e114c31787fd0e0e05fa2a4c5490c06153a8bac81d22e711bc40751718b8e128648e8884893f14dc3a8880f086a1c3a0bfc7fb0ffa1e84351868482f705ec006817e8543086c02086ab07520a8412640b5894210ac24f40b3816a0024059516f809a1312415c8431053001c4158828a2570cfc895486f92ee21ba8b6c4791021457634f84c29f3b08741ed829704ed3c5602b805900b60154029915d1e2a3d947d98f9d064208747e3828f07b609c28b5c68f045d4576092805700aa45747b385591e154576092805900a645747da8f9f0db245ac7e4515d824a016402d805500a645148ae86d922d61564789516b843a0a3c1ed8276a2d30874366829304e9459e34e86f8a2cb1e841ef87d8a2c70e1c21f516186fe0fba8afc2d106d545762ac8f0e92a325ec4a845db8aa2176c30f50fb8f1a43ea8a7c97d111d225e3d087d89117055421f4835906a225a063c1ef018d0c7e18f831b087d20f6445863f107a24d2440d14f1101456e13c86d30dae20428acc6d704ed455e10e8278a2ab055c0dd515385860cf419b51518eba046419b514f930224a28a6c23705f9452e21f87a70fb145261618336a28f156c2b18fe8a28b3ed478885591f6508360f581190419450e3ae880ea283087436c8278909725ac425513f902e204c6e6513d88a6127289dc815102637ba430c95710c125364b5894c918320f4460513992fa23aa89bc6d904ed24664c08918923f21dc49548a792fe229a48ec8371239232e48f8933119544d61a2849891df23bc4938894a26722f44bb8878a26323ac4be8942a25f0d14894512d85860cca380c6c90ded1bfe37f86670e0125761128f80907320e44ae512b88a2125a894c40b092d449e20390e0a24b106c1e35123843e088421f512185860c0a88fc24f01e60cea88ec6e70edd446e3ed9004a233078c1ce81e6a22f117487f511590722164094511391ba21de4bf8876a22310447d7510f846a115417e48bb92fe22ea886c4af0962187a885c59f0b6944262cf85c6a20f0dfc882c2c308aa10fa41fc83f1232171a6a2c45f08ba3512881c317084e0f1a880c2511f2d43fe1b983c6a1fb07ac0d1820aa1f70aa41b650f98d52132287bc88d113325ec44c50f581f63c42879c8db0901239641e88e4926f209c49b8664916b257c45a48b1930222c2878c153004943be0f5820ca1db08ec15a50eb88c21214874c20321cf236c872c981110122264998888a1c71014870c44f092d437e22a82fea1bb117c43ec447090a035447181f7107720ec43e50db81aa07dc86cc129091321dc4bf8856890f122420c8486a1af189c22381f4a1ab18cc23082008c8702a40f446418c8617fc32050d388ba121a868c70f087a187a867c5370ac9) (ReplayFast.packedGroup 6 0x1bea97bc37f07e1218609b836882e321840b852f58d7a097a979d28d10814bc634f85190df94bbe03c8276a5db1af402c8123061e02348d7825ea5d7147c37f52e98d96144437e52e7a5ca09dc333824d04960e6c172831f087e0f5413852e585e20e8c12352e38db209d2970c2e5087d4b7e014811f25bb015491592dba34e022a96cc06d016144c625d91310dd54b5e355824ca5ab115489052d3833e056a967c2a5008201b496748f18d42092a41ac8f1106a08c2947d28f0dd54b4634c919111de12f2967c6cd0d424b369138275049a441c12552cb8d5a0932964c43506054b1e3c686faa58b010c26252c385e6092a960c06b03a602aa95fc041048d4af647e84d8a577453c11852b980de1454057486190c2224a95bc0430a3a02ba8fbc03b0d1e1bac4a1914f23220b448fb52b58d720a0412f52b3865e4ac6369915692bf0cbc4af516b804a06b408d490da2d625f2485c4690931161601a85410b09195e31e88d1125516162c2890d121644e48ca8656a55f0dfc1d752ad8dae09d2955c2cb0d094aa619b8439059200940ad92a78c3215a2952c61d0acd4a8e907922aa54311b487747738d8e1a6c3b986f8a31714fc8c548d791ae161294fc77b233d4a7623a843ea537441c20a5299892a1df41b65297892a0dba94ac62f0fed4a4e35284caa5230f440e0527f807a49fa904c4d50eca4822947c941251b46548dd497d806a25f234ac695097920b64168102a51711b410340c1818203a2944c74f0dfd4a1e14c806d015d20b6429882ca50300d435b897d241e135a93dc29100da258a46bc8d711d925fe021806f12fd48a63c586fea40f1b1c2b5520188e6081a8fec5410975195e32b84baa2d744c486d515ba1b61a3401c8943227212f286dc68d0dd5260636884e492ff139433384c8913f227c90c497d8a82462a4b6c96d237525ee30c856692ef1df41b3496d91fa228412f496ba4fa193a4b1c32312bf1b4c13a495788f643ba4a4c6d909c924fe36584e4927b1a8c9144277851e09da49dc065240124ce22690da926308748ad4927807a4a02492c06924f50fa634d83e8924712ac9034921894a47f2473c21322d5153e2a79174845b084c1164233842608ca115c213045508c61098230897f128c25f425b842a096a26bc4a509ad097e10a825e84bb085412e44d9894a1362466c8e7119921fe473887e90e7239c439485b91ce216a483c93312612366499890690672364419484991b22122418c927106123ee49388fa90d3249c434484d924e2132482c95f120924064af89009147257c451485992be2162362c9770d8923fe4bb88fe917b25dc45e479f92fe1e7a468c97f11a121764bf885c905f25fc417490392fe240a382c9810e09234e4c088d282a326040a848c39302230a487c95712d9235e4b5890e86fb25f41be482592f620923cfc9630f3d1c164a487048d8b24fc3624665927a199246ac93b0cc91846492861091a7248430848d192461842214c8d7085122de469842890bf2354214485d91a210a21bec8b706f9054642e8150905f217c0a84007905e001a416c82d000d20964128006906320c400348339066001a915c06124550ee60ef83b8a433019c90c43f5895a0fd2117c693045d46ee03391ba841f07ac107516f895645ba895c46b22554576255915c82b707b40ad42cf843e0b3a13ac21d04e909ce10e8272849b086c126424984360922125c21b049509c610e8270898b12ac26244cb8956132a272c4ad09c90e2611083888b5b12c42d642478436091a104c1eb0411081e0f58206a2b301d48ac52538daa494a7cec0751f390c7610f831ca2d301cc8b4517f88ea45fa8a0c07922814a1621c843507dd4a0e0cd8024a5030a9c93fc13901550c1e29c861e86030c042178306a4fb18542b4527b854e04d40555279826a046a93bc135242549d60bb801b01cd49ce28984ad0ba60fd2938c6150acd49be35284c6a20f11c4883526d82ae0702450c8d9114149ae1e7843ea3f3010c28d91f8904f1adc41352698d9e1c1c3425159843a0fac8ac5209a4121baa933c6190bd1499610e83dd0dae09ca13bc21d04ee09d41e7831ea44b087491252638b624986495891392fe244a89bc28f226d497e889847e8e170854187825e897b128c25e4261842a098218ec70b0639497622b843ea4b70a3c1ed8414a4b3047c046427980ea08741f58278a4af1adc26a5137843a44da089c113004944de1ed9136a44b1b5c91249479092251c37552558eba45b2929c4ad00ee177c272494b92fa252a427c97b109d25564b5895483b7076c01f80b0a42f1a7c90b48cf9302233c2145251838e17e2927c46f10361272926c6710df1492e17b8142a47348e491552498d361c1c3b987348caf195c26a44d3894a134a923c457075d49160ed9243807e02b2920c46f21c548560339215243148fe10e9136a47b00fc0555215a42a228291dc69d0ef2467a264c4ab099148e6081885311ed48de34e88eb8d921be2049c8eb12fa019c049486392f6218a91ac6190bc1131e2558049098d0e961d2839d087d0f661e983d905ed48ce3d3843ea4631a7c37c420b84164752917c14b033145a61909168a45b19d433b8024913f227c47d522b8d76135218ec31d05d2030c16743e985261e0c37c43e387c60fa421f493992fa24e433252298e6a)) (q (ReplayFast.packedGroup 6 0x394e13d80b301561484291806d1cb6394c9e38e5e9ca7394c13f8e70a78f0bd49e353118d564c428ffc14b039247fa0b8c697072205c2a3cc6a9287151de27684d4a8eb011407354738f1a0aa49755471827600f4057546f92c615a2a36c61d03de07ac08d83270ac95186190807312c65182a35c27d011951a635e876509ea09fc4864d89872216bc6c4544d80de010ca2685090cde1322a33c3db04e149e60f781eb00d249e471254659c420a0471d54638d120a0437554618c3a4b8c2b2545f9c4a1e14724545d888e516e31391e0a8b3439c24152e380f24b8a987c4fb0d1e0a0c98754579156238297ec4f125f914f629e88d2a8ab1a6c37d54538cda19bc0125431a86238b2a28c4ad0ac9513e3c086f8a89b07b40f784ab00860092a25c409055d512630e94478ee61592a22c6cd0df1510e3eb83f0a8831b34a20543fa87e15b2a20c2970df150fe0f781eb0b16046a8c4d18901c150f635284c2a877210c04454398a2e130a26bc05b09ad46c638391b0a86f162c0a454358d4a132296dc707101d248696d8920a45b07b40f7922ca867015c0e48088a86338c42758e3aa85f12ec8d5808ca85b18cc9fd522f8b7a0eec02b81c9245d50ae36682749cd312b42b64e0f88c2120a706ce0f0a8614fc7064e0f9c1e15147345429830e07fa966c6d900f24b32a13c3a90491509606f81f6a84711741e194218906507e46388dea83b087c10e8330a837189c9ae5419835e06d401254178bfa179aa0ac2c9066d504e39687270d0950463dd87bd0d09503e3e287af0fc1503623981b70c05502e33986670f7d502623981a3040d501e0d28208a80b069430154038c4e429aa00c627214e247c31e53ff8c4e429c48f863ea7fb1904094885b90b624d29fdc20305c7220431e42df85c6107416f53f981e615b2933d2670ad9429e22680d503ed3b268538ec909da42da9fbc347028d4fd622293ac86731d7419ac339086a0cd29f9c81927df1d349f753d58fae4f529f8c6dd0fb94fbe23c880ea7db18bc40a8652a3d318bc8f453eb866e0a3c19d53e988de20749ed53e7918622e29e1c62f27854f9636b827282b716ac0ad53e386e210fa897c46b225d45d640e84530c5e1fec9c593df0bda45d29f0c03f015d4f7e22988231d414f7622987fca7b7113c203849aa7b301cc13853d7857a1c6406f82e0a6cf18bc9b353d583560fc29e9c6e70fcd4f4623793cf902e126a9e6c449044a0e629e5c539018d4f26235834b092d4f1e353824aa24f11ac89353c590461fec3fe93258d464c9439a53c390461ff29e0c62f10464d9a9dfc44f09354ef640e8652a75711241b9822507264eac17153bb8d4e09229dcc25106214ede2a586090c714ed63e087e4a76722b441d81f8a76320841af80b4a75f0d1424e51278696449a9d6c2bd05c14eae45e88a8a3d3207c8f453a98f960f1a9cbc539272d4e9e13691d6a74b20c446a47298e5e1ca4342497192e21f929d1c23507020eba9d0c359249d4e063178459102a11d43fe880d101e1cac9c0539f88ea4e763a5880ea6ef11649bb539981ca4e629cdc2c30682043c3ae8479066d4e660718024a72f041c063539586a608d415753938f96445a9c8c3971183230448b538f8c5e1fea9c6c6e70fc94e2e40a8650a713093c1e2420588ca18d40ca87cb040a0f1c4638884a6ef18bc9bb53878da609ca9c2c8150ff94e0e2c6864ea7031b3c0bf537f8e9e0cca823c27d208d4df648b88c107314dee43f8916a6f323944bc5377903e4d7a8bad17508de20343678896a6eb1b9c3b85373846a4dbc9b8c7ed05fd4dbe11a83b0a6db114419f934ea6d71edc3f0536984a20f129b3c58f0ca54d962f6864ea10f1b9c843536380e600929b0c7b70dce42629afc7310ff9217e1b9825110be22d4189535188a64d429a1c47726854d760b181f4a6b70edc9acc43905fd4d5e21a82fea6ab207424e53538c12152a99ec0df26794d461a5934f88d612729a6c189078d4d2e1b988cea67b12d49a3933d0a914d2699e8546a68f112431480df268b05b40fc5343821643ba9a0c40b06ba02d299fc6cd04e54cf6482887aa6771aac124533990ee21b2870c46907f2438299bc04b048d4cd60c087c107e1460606f8c5c9ee71a841244ea188d2100424d4e7f81b203ec101918110b2221a73ecf731cfe019c0328e7c9cff3dcc75080631cfd3dce02b805900b63dca878c07121e14cce361825ea4bb1efc1bf925ca56701cc959532f8d1e00b44218841229e22644738231256a112415e932e8123023c78a8090a65f1ae402c92b5265e0982998c8b3062d4cbe1b98463062e22d442f532da3524c862bd9320a6570e9c0bd53298d421be234ac5af0d294c9e08e91a892bf01cc4af53258cf21efa991c04704954c8604984baa63f145c2cd530380964c0a98ec00904994b36356804f25994c6e1268275220e489a98cc07507b6489a1d6c04b0d560eb412653178d5a013c26553158e1a0b3a989c02f011d21861908860a4b300a402a9258a6230a6c1d4824ca61f00a435981250eca251e4a3808ca61b1ab402784c8a6171544984c5cd0c3d4c1e02484c482e305c41185305892a0a3c1b752098d6648222afc55f0c3d4c0e15186a1074e0932980c69d0ded4bfe34c84baa3fb1a648fe52fd8d7600a409291a8a5f71e3437f52f98d96) (q (ReplayFast.packedGroup 6 0xef40fe55018f5a0edaa5fc7d5297d53fe30c8564a9ef0ccca7b8336a9fb11e43ea87d125553c6e7fc8f8704fe3e7a786cf0f1e1a09fc78d52aba2464aac21f54fb86e210e41e2824f067553e6230845d190923c602388f0a9d3117ca7454f780e6489aa7ad113090d53ce78894f199ae35546d293d9220153be11a82b2a9db3c3478d828304fe39e4a698f0ea9d73b847da81211e2153a622e8d48a9cf0494770514988f24522a72c383087d538e0ca81fca9c3513c6f354df8cd6199c3ec54dda94e0eda448c94d1121536e21f9123058e1a12a28c4af28a1532622a94c8a9b3513c67154d7815614aa4a8c9510e794b8622a839b25c1535600d81c0a1ef43dc11854d380da09c2a68c4270625533e1b58fc2a99b030c16754cb99c636c46b186e704a2422499f9048a9930bfca63c39b087d531623d8810a9871d6434254c187360c12a5fc7d10d0952f611890f704c152ee31a8202a9730db47e154b781e643baa5ac0fb030a07f2a59c473087d4b0e02392c2a9630654a57c635040152b622a823506aa51941db54ab91ca121aa54c7370625529e21c8304a94b0c0418282c306d91d261b883b28e8b1d143a48684a94708d415c54a185860bfa73fc4671cfd4c862c09320904f13a4413458589d21612973c28d25cd5276a4d949ca8c71ae4a3154778c4616d2977c6d925dd48e60309238a41313bc904490d89ea2432940c4ef250150ce3189108a52f1a5c94b542980b651da9eac47527a94dbe31a9428a6bb00aca1952d188964d72048c02901214a4622a936ea3fb00cc8fe520d80764b423f5c15725211fa6024920c8e0b1fac382479f8fd21e7a1bec21906f9099619e8264a93f1134a124e43827a390a8dec6ab23794bfe01d92fe9cb70a4c72d533380ce4ccaa13c6ab284d4f4622993d08d2b00e434a538b8c5e4e2a972c29b25c94f0e22993c2929301e44a4526988de45cc934880ca93b03c4a3e90fd0d9e1f62a4dc46d2809099623c875904ca44b2a4cc6250aee18faa12c62d2849525e3139495889618f448f941aa3af098c8eb5493888a11faa48c62b214d513e316944ea91f11dc08c82068bb31b542ec84e4a91b206c8b9548b8c62189c31e5489836e48028b8d1710401521e21a842b06a60bfaa42c635030e0802892d12508fd520e1ab849ca903208489e547f821a43baa3ec47b101951ee0d1847307d951be3a580f0a8cb10e42169461846a0bfa9b1c333066e02fc9b1535988aa4d641d8545f8af604a2a2ac58d0c99473603991cca8a720f4101544f81ae07daa24c45d08fd511e0368291015d50e6020829d278d0f2e35191b087930f2c21083c8a56b016495a5435809a132a25ec03b0d3212f297cce09023e384a94bc391046149363529438a37b0a6ca1348ef8d3223ba41ac699007620d24b6c06712d923be01d88ee906b1a541c88834a31b00ec34c91909ce707b40f78a3114660092731c019237939563838e5491df12ec477919092db1b0c4b64e5d82da059458f4e598d4a0124265488f911e239a72ac4310c2e394c400817e9ca710dc21d861b0f561fb44064e058d1a12ea701c7d70bd13806281943492ab255471242fb808e0bea6ffc69b289d255671f8e01086e37fc4aa8737102137fe3c1869b04f623aa4aac27b0ee637fc739450d8a1a15a23a0c9550e81380671f8dff1b123804a328e029c0338fc702827b1c024f1c0048437244a258c4084e059c0a5152728c0731ca538166ff8e051ce1390e17c80ec9c0b0a0c70f4e019cc637fe6c4827b1c86381472886a705ea39746ff94611ca937fe6ff8e009cab18747218e5104f64f1c004946e9ca338146c48e011c8609ec6c48e051c9a518430e8e551cb614442b34e4d9ca23802702ce431b1209ec30e8e05231a393434d8e58a31b09ec21886170d4e0bd4a1387fb0f0a4a5a726c27b0c3a37f4a30946f0c3a46346fe4e0584f6390c97c924d05f209ec7028009278e390c6c48e4d1bf94be634d92e92891493613d8e0500124f1c7218d8903de03bc7268dfd1ccb1a6c72e4e4d80e6050a702ce431b1209ec21886171c0a39349e382f5008e509ca2f87fb092a0d9c08781429cbb1e0c92692f89c9b3814721827b0c3a393472cd2e9288d393613d8d891bfa258c721861d28c215a2702cd890d361a9c72c4dfd9c9a37f47024e599cba37e2721d4530b163994a2a878704f6396435382f525d609ec71d82811c4238a491294271c8a1f6c7214e59a8aa3974a2a827b1cb13996a2a827b00124f1c7324e59a8e63962a2acd891bf1514e6c48df90f0e09eca2982f506de38a424a8e48a8a709ec732ce5d28e6147c72cce5b1ca3396413e8e509cbb387c1418e3a9cab39941418e509c9b393472e827d1ca9393614082831c9937fe73282811cb137f66ff827f1bf9396e3c186cd28a9394e0f781eb0642046a17dc6a705f6092a1f4c6cd07d136267148d8903be38da6c4ce53007a389401f8041008609ec72d84310876382470f8e2d1c2e38d42a08e490fda0edc6c48e429cb704fc72d80b2a5f31e0c34d8734a45b1e0c34d92f89cb7148471b4e5384f6396c7128e53015648b4a3d945f28a61cd41a086f904f648b413a8e5f1c3d514e0f681ef28a551ee0f681ef0cf619f40124e5380de38944928e532549397e710827f1c75396e13d93c71c49394e729813f1c49) (ReplayFast.packedGroup 6 0x35b4b00c2511b7521c642c8870abff1b5c0398274abfb4e1c9f28810abf70204743480b8df2467c364880aabf301a4057800b023557de29186feab471cdcad155f5a3e201ac05555f3a00e40243b09004abe3230c43a55ef858e542aae5c45500d6572c05555c18c06570487755cb847e572a728ce511c253c2e03980751e1557b639b880eabd7115424e55e992aa10faaf3c46f093557960389184abc709049ac55e1a70e4f9440555df80da489aaeec351016923be06b808311dd4ac603692b0abb705741db475988f21d62aeccd6304a236c2aebc477220957560db83f0aab711d43eb955aaba701d493355d192f6178aae7d3e5228209c403a85e6ab9b06147b055cb807e0ebaae4c47b2a51440e078947d0c0643bc39b87c1030203cc88155c78fae2042aadc74b10211c9646d84868e4310ccaad46598e4a196439055c5888e513cae1d1132335555e3989556a94f1154a5383aeaa0f08d41aa83008eb31d643a99506ab83066c08a52db876a0ecc353843325b61cd2adfc57b1bd556f6165950aa9ff53fc2f155bb8ec604a2adcc4351021568e3e08810ab2b14dc3a8870eab1b03c423d957da1de156c8015457a926515c9fa553989b614a2a95d0e501f6540ea81860b040554664aa8e092997035c6714329a9960ff4a95958d2a720dfc1fe84712b2a098c8eb83ef034e38a43ea844706fe0ff422b832908e2448c21f82cb2afa21dc46e848508c2289ca7e94112a31565608e958786de3eba194c47103d6068ca3d843f06520822a9cce29220d54aea65958d2b0e5634a6583fd06fe4f5422b952b2b2a111c23a845707fa0dfc0f581a328f603c4a3e9123087e082412786d70e6e1c3415d895f2b1e08d49488621075e50440ae8a8b03ea117ca9c8312ab2318d4875552baa56561eac395312b21561e23a83fd06fe115c0f581a328f610fc104824f057603cc22395872b46121422f8d6719f618ac499857b1ac5568e46d88dd116221dcad1845f0621561e6b68d312b0e37d2a95c3fd06fe4f5422b952b2b2b54c4223848511b6237487288772b2a08d41d7815d03ea18ac6b38ca72a9637c2a95c47508ae0ff41bf81eb034651ec891843f07e21b5c163952b252256d63f7910d2821563e886817ea9975634a6595b52b1d56de06a8ee0ab6b102424388df106e237443b84472b5a5364ad9d2552b3b1b9c9da558fab3a563aad8c23b075d56be7e78f8105b23b8aac7d58f090d5676ac694cb2b3a450aad6c4471b7637bcad5c45d2b53497ca2755a18f824952acecfaf088e11e4aa98455067a121c46e8877289e38a48918def088e121c46e8877289e238445182c319c62beca7086e70c5607dc0fa80c902ba5674111823f0512047c0898f12ab3b1154ace553f8fda0c12a65d58d2996569ca74919911ba21dcad194e92332237443b811d06d656aca74919911ba21dc204953f2b4256a2ad5cd31292237d2ad4cd0d292236d2ad3c11d2b4b0dac7d755a399f6565ea488d66aa7f32dca488ce6a997563408e959708120db4a9f94e9088e11fc46e8877289e532c6f7553f823a565c204836d090e237443b8409088e513c671953f2a8244ecad0c6e722024cfc7dc5597ab2e3f5aacfd4b70251565e22a94e9023a111c24288db11ba21dca2795972b2608d4a9f9541194203ec8758e2b2a0617fc15d81f703ea03240ae959d860a1fb41da559b81f643aaacbd4e9088e121446e887708aa07ac23d91232b2a565c0fb95998c565382acbc447090a237443b944f15f608d406495990fda565aaccc47b2a9e4a44aadc3812ab5565e22a830508f610e41d7817302ea556aacac11d2b270db47d7558dab1a0ff4abb558dab0a53a4ac69591a332563e46e88772af95636abb881308aa53a439887fd0ff218841d4958aa9db53b499f8f0eab17111c23f88dd10ee07dc064939d2b1310d418255878c564372ac2c8132285560e22b8355046a1cc4ac0d1c328ca55fe0ba83aeaafb111ca70944f29223492abdd3171f8955e6223944eaaef204c7eb55758f825312ab9d14306d955c66ad80fb193155be65f80fb189155b60eb8602aad70b2421f556989b615aaab3c4b50a9155961109508aac71d340785561834a523aaafc18107e154363ae950caabb0b1c21f5503a1ca22c4a8188cea5070684941555b822a43baa96d52d1ad9476e23d94b6a22b44544434115822a476aaacc8c311620944aa1555786aa5192aaac427061a0f1208bc4670405044e08b8112aaa707b41c09104aaa317bc0f3554f847e05d41da554d8bee3f2aaa5c0fb08ce52eaa95d47b034654ac13a554984a23e62aa3d3f52a8b22ac43d5543a6d2109c1885541a89e36c2a9fd44f1ac554f68ea800923a554ee03a8274aa7322c443a5537a1ce07f2a9ac7ad0fc154ce2309459290954c622f846118d954be38382feaa5b03ec657552b80e60822a94c93100e643baa93c1890395549615d843eaa4709448215521a04a40643b0901eaa3f10e4217843d2555547661b819517a1546e21c842f07615466337866d087210bc16483b30762012ca8bc173004939a62578e68aa2b304c6db81871909544e1c187aaaa230ec41d9804b0495543e5338a6b0d09543623c94c505860464a47915322b20ceaa85c5370e1d54261c08024aa0f1154882912307061a12a82c7910f2a1bd41b255038622)))) (q (q (ReplayFast.packedGroup 6 0x15ec31680d72c6a374443d8905220a1c44399872b0a921a1425a8dc301521bbc15c82f91dc54416246832909be372c316839d046a10241da815d2c6a21ec42c80d7023a560c6ec857b252210cca8d954f08aa4d64182833d238204a46aa90ef2c0d137e88284dea233166c8015105891a0ca46e580d70fda0e742048faf05f23bda816c7cb0b3e405631a917089bf0e7408e9015067a12341948dcb01ae04741ce84092b0637642bd8dd10c562b4456a8d5509be05740ba963510f6216409480fb192211ecae044df891a0ca408e839d0812560c6ec8d551b96035c2bd8dd10c562b4456a823508aa0ebca53843308720dfc6d28463205a3244a9490ef2382385c04e84df056940b607d812910aa215c872890303fa552c10181811baa18240f285ef0a8e12d46e15015881208d422a95809cf70b0c19e82fe9c2f1d44b1d44dfa98a1b24a859410873b123408e911909be0e74388873105ea0be41b69519220e105408e832919ae37646e586e70af6035c76e8ee91dda166c29183e91cee1ac613e8ede873b446424684550d620e7420a91070c2e1ffc1d58e170a1a25a624388dd10ee39ea286d02d183d0e7626f86b106860b0c88c848d08aa0ca41fe89690ffe185430b86211ba211e4aa9910525c20e0c1ce83052c8a372c06b8dd90af6335c3738da515a22b5408e846523aa58d480a875d0a1a45b280ad0151ff216bc7ef931f2009143637f86c90a1a1f6407981130bde04a401e81e32c5a21528eac46508f221d443d88c310b220e4094876f01e61cdc92a87c129f525a666b83431bb21b9c16184550f7a0ea41cf8305019211e4b0996368d63137c2468455023a0db435889689e134ce40e74e518c565892358c48d2232137c08e836d0d620eac72883a908aa204c3fe862128de54c4ac54e7b888e5664af54e51882a047466b8c1f1ba202043158165039e39ec79b886d016617dc2908877281a3cd40f9960302423c22358c11d091a137c1b684550d6225a640987f88d6312341949119073e0ea466b8d5507fa369412884df08aa372c06b86b11ca23b7c71082f68d6310d4182847b19ae35546d28251023a324407d94ed0a3b475400491c089bf137c28e9119091a389494d44df89be1cc4399848d1c4a147488c845505a20e2c08e86b11f7e10541bf8475087e3a7c1778f7f076e3b8434b8033046622344b492c12436532a960c3bb25c649941ed94451f663f047b08fb90d6e17043cd87cca4373dfc7cb919304fa23ac74283f7007e4b02358c4df0fda3f0a26fc51d08aa486c26f87ff0c42121c46e88772bd5137e88c851d1f761154168838b023a0eac1d48f2d05fe3dfc1808037043e0b1c3498233111a46548e18011007a504474286b11f6e17f42fb84e70b7a137c26b8fb2a4371474246811d19ae307c0408e851b96035c6e88ee102ca586c01e963f1e5940b60b28dd08a3b4464246832907fa335c816851d0e661cc46ec86e724363ee228ec48d065244641fe851d2059411e91f856ca05b369466b8d5529e253cc88080fb04e232440d082089d373a6c81a90471d593a6e74d8281050640b228ec2c308f21472a6cc4db0bc5446624695771c52441c88c8cd7199a117491dc44708fe444ca6c51199f5e55dcae58e29220e0d0c88c87332b5a1b9c7e6921b8df21b2492a5119aaee3ebc88c8e29220e572c1a18479220a0b0c22a95ad0dce3f347eb848711ba238443b885924361ffc31095eaa4373f3c22a87bd074248ec90d83051f023f447cc80c904fa1d8c09655eb888e53840fa944f02ca30b2ae5d577041a1234abb91191c52441c6d295eb183e3244ae581851ec601ac8aa5119aaee3ebc246832919ae38a41a18479220a37643738fcd0dfe372c2bd80d71f923b8c291851f05e6495474391191f02456413e8f98ac8b08346485577823a12347d7957706d9590e31584472c4b05940fa55fb84fe3e62af5ccd72bf6307a3adc75b244e0cc2ae5c48d023a335c60f8da52b9632429d3c1a7274d52d621c83a105fd125ea3e80f10d9e563a246c455091a0d442028497080a0d4422a8433086a4dcc05a535790421cc49ab8498891b123440b936c8a3b1154a6482ff0c2e0ea43ff448d902e147465f93d107f23334231840717ba339c6718629091a122c0b280d703e621d487288b1118652d48818c488a3b4f441fc95eb09161254af093d12bd6122c1fc851cabd7205c246c48d2bd53a7e22a839b2c493a6e74d827f1d3d12369e8848d1f855906236849aac7f00540bc563d901e20343a894beac771d5ca08563988aa1ef439987f8ac6f3bb471d82f6ac6b035c0f9450d8a1a15b2ae5c081030a3d8cae58e86ac6713742b556318e52542c342562f8eba0ceab16c18121ca07f2b15c75d24aa1b5ca7b4ec389d63b0ab14c3fb2b91589e9ce8cecac4b0bb421f5623810237e2b10c0e905f9587e301807121dd58767cb8f11061e3ef2105c1eb0416081ab0dc03d0155586608a8206ac2f18542b6561580d606eab09d19f0df258463648810ac1f46148ea8302ac1b136c2b2560b88720bf2b04c0fb1e25581e07d8c90ac0b00f40564e51851e335c6aa824f023a09c49ec8075040e324407d8e5125c253b2b01c0690236002c492451d892a392424a83591f5a4b847ca827f04fa406474c86ff0a46147428a90031fce3fd434c803b2642) (ReplayFast.packedGroup 6 0x474a9c4c7c1271157ee0af8169106556c6acc8ce686370e1421f431986364a1218ac31908460c52ad2c839223952a623394a8aa0b0894a825421a842445aaccc44b0c5605b40fa558b807e05daa58c4652961561e15d8302ab0721dc0fa52cb809e4b2aab5c879117a0e4a731c46b067e12624b4d133072d1836006801501550ca618182ff037b011c96b419d803a003c07440bdabf63f3203fc11d12d202f41fd807f2b320fe41b79582817b02f44b4847106fe115c0ce832923ae098c1f7860d037a0ecc1d8823b230506f61bf84570f761ef43f687ef0fae1f54400956b03d6186c0f6861d037a4344731556ba21a53f2306c0bd12d2047403f845706fe11c4306958a8653047403f959927a2561a0d3c3b30762012c8c1419d823a01fc05e845712d20dfc238860d2b4a44bc8eb957f0652069c0ce8ad515a259840128e092ad5569608e807f017a115c4b4837f08e218349e8807f2b3204741b783292cc23b82306d55701ce56c40f7860caaaf011c02283ae92d302f41068968a1ef204cab1496980fe56941c580bd0612595cb2d90f712d25984230919911ba21dc06a807f088e555c5f650f79dc63b8420a829b051e0aa4153827b1dba3b7c77690f71ced598606a8d18acbf048c742565d9922307c0c28da4acb702f4b2cc81722855206235834d2901595e03f95a52caa0ca468c80d52cae1024771565780fe346406a80bd023a3b84ac2836eacab101c9e8460daad618328a8c47722a1594e2b684db0b35594622282e0ac9f52442cf883f10e9593606a8efeac9700240bc564988ae04143ff5647a306530aa3ac3b300960ec2306d4750c195916009800901d558fe00f801101cd56c6ad880e703de10faabfc23b2afd511e01e9446ac77047407695112a1558dea618041075d43de95a868f005a43dab16c11d01da544477156258c2a411e823833aac371a8434e83b4aba3136cae856118312061465546798cf219c43ec560790de2212466c8cd12f157b636b87d8abd7087c10e8332a9870ebc105824a83671d54a6141ad836606b401255d58232523c3adc75b2b9701d419855b188720b2407380452b611d6e3ad8336ab031f6c7dc40bd80fe047405e959906d65694ac055ad8bfa3edaad2c11d00fe03b2accc07f023a204c0769598817b115c05e807f023a101440b846f2b4a1272741ce911d0609fc74055a5a73a0da2accc07f2b17544477b558381da5606770951181aa035c692531581864c52a85cee1092a3bdaa83c7110ff1510e23d81b728854d363e5934ca9e316ac30f54b389b614aaa54d0e5116207f41888181049e0fb2991c24f29514b6ea7d8884950b50342fb484f81b2517a417c377105d18361059323075d082e1d786ab076505461bf94b2820b0ec43539510817b02f4082881329e10416082845704161fe438892c12a15041608e807f01da541a05ec81700fe143405e8457041604743fc87fb0e2218849608d311a4a15ec06b846f22e64b6c24c8707249205741b487352c6a08f443d83b110b20dfc094812d01f601f462d95c9056902f640b807f19f614346b680d5089a2a24542845704160e2c08e87f90ff6359c38886212922358c43a887b0af6216445589051266152c096854905c20b7c30680bd00aa00b425b842704460ed41d8815d08660dfc24c8d4906d209ec118888d109e2094082818b02a14b0622680d5057a4b04abbd54505c1555e7288d28aa53096412b93a4aa3301c40dd450d88de1432a82c0d5057a0b6a105d3d1041653c608e807f2b49082e9e8807f023a204c07695072a16113406a82bd258221ec43b88ab11ba0b8438894f1273e082aa78c81308ae1ff4310807f023a2b545688dcb29e224cc2b785751b86385ca82550b823a01fc0768d2501ae3b8aa83c07f19f6035477154fb90de072aa79c48522263942a78c0fb28de3242a76c37f2ba94bfe29f92fea9971b943b854ad88da143299cc467116257b418b52c1889a5244a70521b902e385c8b951d58f96167c0ca85c6905720ac04751c388de206c24c5105aa5621d24bac6a30d3a1e424b4c0d518b5168e40d83688a1b206c9ce44df9d0e3e641408fcc891b06040e5439d8d8e584203fc5a300fe1cc4388848d09be0e7460f8dcb1bb218b406b857b12d2355419e8e25220e3694286887510f64394482854b0c1208348be8c9092d312346e580d70c5a137c4b4850d8a1a58d24b4c07f0e6212346ec91051b9501fe26f8969023a0e7403f897508aa1ffc31082351cf6123426f850d1b9635546ec963501ae44162bd887b10b204a407980fb12ae32424bac23508aa0d54a5691052a0d01fe03f87310e221eb426f848d0b4637442868dcb1bb218acb1a80d70af621ec43c8905122a152c30685b48d8b25d446f407f88aa0e7411a8e7b00fe168e26f8968841753a423f407f8f5a047424684df073a08d422a8c1f1ba214346e58d550c5658d406b887b10f22164482886f122a442c2da85bb0c1a16842d184b7097212d403f8dd906aa541c8ea82ff23860fec21a8009039636940c081850416324203fcdd515a62b3c2bd854b025a04a4389807f01f603dc6488833281a23f43328da509a61b7c39d87c904b21b128eac23508aa555c1aa9507075e441602291c289bf0e7411a848d023a0ca42048ad515a2137c94883b52b06372c1c1815d1bb2)) (q (ReplayFast.packedGroup 6 0x1fe416287ad0f420e543df82230de20c0471e82b2963311441a888832cda205ca7084992696118c9348b18aa83114423781eb2246205c9ee948d8e56125a934c37308c6112ca3e87c110ea21ec43c88c310b222f41e3839703021edc10480f31bce035ca2f4b1986e6112c40b845108de0d4444181eb224651f461d8b191bde058ca27887510f2230c45e934d072e37dc3d687cf0ff21ccc934534b8896304caa08db11b76058c43d887901ae15ec42c886f025203cc246c48d041122fea568d9a9037118c9a54395872a0e641b996688e5f52343a1881b28fa1d1c228846f03d6448c1a8843f2d0e59cc397968a9173112c45c88bf119e20ec30292d0ad1b058c22596890726181445b568ba8fa1e9c93456898896058cab592d0ad0f448c21f82ff2ce61e9c11c8684ad0b1a14a5f875710211ea63d485ab07115a0e39883290ff1597660f965d02c63d8cb40cf2f23e2054ab3fc38707dd59f619e826308e244b2a11c373284559ee06b8d8cace719fc0118388ace3006c00680e8accb0604a47562d8b36159aad8cc7b2b32329aa70c44b2b325382ad4c48511ba21dcad853b591ba21dcacc8d66824f01fc6c0844b289e21ec42c80d70252049c9da857500fa370c37a85ef09b614baacfc4472b51565e8899598aa4b11cc03f8d811bb2372c22580d7289e15ec43d88592b3d4fae92f92d0a76b15bc09480d71b954ce610d821d05614b062ad8206a25305b44b4511f82f605947974e3d807a03a2441c46d22510556064804503e205dc43a81552a4a233a427c4510939085e03f8883042e32dc682884f1a3256ec243484f88a6205c9604217a76a565c441807f023a113410b8cc519ae4ce46248461090a236c46e90e510ee59cc85382bb0bfe080c079847910261d741b78336842f4ed4acb88832c5a4ce4409884f29f2121c46d88dd11c2439442c911f08f249543ae87c110ee524403f8d9310ee429c30285ff01aa11340f888c306120dccb398163078a38f415d824f195e0cec0798129024e160410b511f81aa113443b81f102ba429c2ff94f908f201fc6ba8c852ce6058c3ae90eb04020aec60980f303020cdc19d93eb05220782427c479089a32446d28dd924aa1d743e0884f2cc938f623290e51186233c10183c50576447a427c46500fe36041b980d5089a21d443d883b1186216445583c5049e38f4079884e9c7b0cd419d82bb08520b847158e4105521d8471e566f90ee5996a278dcaa7532164b37420f80fe36041b9887510f6230c42c812901e60824107818127523752b16d3b5102658b2b27c1651b2558b644182632672593cb3284032c595996238844d00fe599463d8c0908c2121446d90e524aa52143eb8d96accb0354226848711ba21dc85381f10bfe058c5e890eb08c203ccb3982bb2c5d593eacb9339110603542268c911bb2599492a875d0f821f5c6ea96710c6a100c23882632cf603cc19d843923ae0604b278dd0acf721ec42c884f909e372ab32c07f1b02324460f816303e221e443796652cef1f5c92a5665983e375415fc1870395085e06a844d08ba524c46e887703e200ac46d88c306e659cc88b815f078a085c15f8057011e210c42088291132197412f5597902e4ed2a95c1631e5954463d687fea76b450c44147a38f461efa9d7c71127b94ce61068882a66344cc0f852c188d64eba441c07f276a220c65b8d0518b633ec225846725824cc468c95a91a494cc6229835f249d4b064418cfb276a316c07d8d3100fe341422595111a4a43cea27857b21b1220e4419597276a220c63692c12cb63552441d3b52582599415e807f089a204cb3b846711063604879846701f601fca95933908ea35d2441c46701f6113415e93312ce61cdc44188dd040617fc40790a708ea21d4a95847f1b4959de15e807f18f63244a9896732ced599608e836b2cc959e639b95c788ea571ab32c11d1c4e0af403f80d51dc254f478880fb18f63244a9896652cef2374a4952c18a1a4b0224cc46907fe1262960c0d5089a4ed403f92c118f6366c69f80fb057a205c23793392cce22949d652c1a58235b4229881708de2a2c54380d5089a203c40687570ea205fc31090a71ac6359c43d88790e3205b445588bd05c2109cb1d56758f621ed4332566182da58ee3db8396a5834ed4229881708de203c40687370eae1d44960933108ce288c5138caf02fe1884499857b19414b0607d952d19421c6496053b5ac764ed467d8d1908be01fc6829657a33256ee46e88772cc1569e2cf85b2a76b4ed4a2bc81328dd4cc615e967326614ed6b1d807f01aa4ed46c08d9b1a7e117c15e895728ae524c07988db11c222c442c95bb062d4ed606a963b023a0dac9da8cbf1aaa3ebc4ab95a729d2100cb2b8bfcab4f1134241959791ba21dcacb53b581aa58ec08e836b2b4e255c07993b508be118c66b8da50806307cb2bcee102c6595a9dac2bd01aa1134b398857116623744b98129062e11fc39b8dd9298a1d949da567381aa21dcb328605214d569eb1d95a6ace352446e8566fa3b604a2b36c1632cd705b4619563bac7659aaa12d3ad2a8a5092b35c46d08a64f3a45bc8bd116d59a60b18c12accf1c646c65665889a21dc453885d03e2598e1c682daacc35664694565b88c2524aa7dd4fb10f149d60229274a62b0c9c1b5432d865a4c52b2bcf2d008a) (q (ReplayFast.packedGroup 6 0x25a4af087c12c76393c23382dd1a1a34a41b9844b02da1edc9b493e7072d0b761128449057a217c2248db11b6a4d1c0b682dc9c9f316c642844b044a0af4231885f84a2393c42f4969999a32dc225837319ce338c0b687b712d24d1a6fec413093523262299573228645cc3a887570c2255c43f188c922fe3a84405817b2cda17dc3738f54919345fc6248cbf19d2119c4778c492c022f723f1d1431ada55cc8b987510eae1844ab88caf08ce33b4237880d0f821cdc3f18dbb1bfa0dcc9b488c9116a0e646988e6788a2520a3f1d1431ada55cc8b987510eae1844ab88caf08ce45fc3f188ef88024f423f1cdf71876061ca42960711dd18460428b5116ea2e0c237880d0f8218445c8837308c64da446288772b322ed2308c08516a22ef44e189bf08de20343e0917f17721b9c81a84512a0e100487e8b410c6a49a40bf880b0ff22ebc31090971cce2ed43d689230b3e1f8c84788370a761842a83c08516a22e0c5de86e71656058c405817b0bee3d5281ac085177a2d443738b8306d22d8c11284532c76202c81a4399857a0c4a16ec87b10f222ac45e82dd2a0e0e629d7c617275e2552b08c1cb10d621b44618877078e106c7285573aae60d74237913cac071edcb2e560182c657a60c392db290955ce8a18085177a2dd45c1846f0e5e112c5b182bd175e2ed406f87192aee4d1aab8c46d28fd0f0e87288c3119e07f418583c2aa2b49949c38808a4f349e4a8a551d88de4efaa8cc3ff080a0e22a10c3e5087d4b5eb4d9518a4f35844a8e4dfd9ada5804676484f88223f5a1f2c3e52d251ac622e9420810b02147e143d99dc23a1408f8f1082af4b5c12686a70ff1049e237884e810b049c13d811d2ae65a2c1ec82e505e65a5c19f845108de049c13d807f0d62104c406827b08de01fc6fe92791c9210fc3d38389001a0934333807f0f4e0e243ec81570b560214a96c5ef29b1021600a800d04f604740578e99010a55c4791527988de0474b4d968f22e610fc2ad8e0924f238d40928df89bfb11bc0f5923329391ac6b4583d905ca5a5c228846f1c9210fc1e9880c87b35a5cb45833f08a211bc093827b00fe202c1ec95e1082645cc4068dfd0d623c34a9686e71f163e8c13e8e8322cb077c80246b1823a5a6c2ad851d2d1e3c6c358871105d257a26fec46f101a45cc367845103d6180ca4d949d22ca1e9c8c387f887b311bc40696970802049c13d880b2d160cfc228846f00fe49941e983df22e6180c6fe8f0d2a5a1b9c71d83d91dda59ec0bd966d1e7137f608e96030ab614746fe8f1b087e0ba4358569b8036005408d46b1823a0c148d68e83024a1ac476e51cfa39e2032b4bc12704f60474b4b9572ad33158c2ad85269b1336241825697ad16579e22895e6ad2b0ac415780a90ded202e237845310161a7434d87f8ad27055cb475691881208ec04e82aead1f1e9c1c4568ba286049c13d811d06d23f0a9a2c44b26895a1e1128cd6a68b18ac9a255dd88165772a68c25129a24da2b39c27129a601d40f0566f82da37d29dfc405277d455603a9154aca711b4301563ba6764eec3fc55a9844a3dfaa83c7ad2a0d561e1b9965caa97110c1cb55258302445aa5bc0f307294ec617c836a80f7138c03d47a58daa1e9291dc40b2761454615e844910b90e56b298568842f229c42e838f05b9049e1ca915119ae049c62484612475049e093950d042d4f8ea7a92d0a2a3049c1ca821722a252dc19e95250eba11e4161912d049e495403f844729f2120c46d88c308b21f04aa58d751c4a4f8c1e2554b8f82111ca7c848311ba21dca0f95991b6954966488da50eba119403f8d8108960dcc19e8479225a093c8b687c1078a59bc46254b78eba59f2a0fc37308ba5124a0f83c4a2a3085c09382c3067a45429dac459087d049e1ca807f024e331465f8cd70896117cad44127842e1164093534b8d521efa879c55b12ad083e0649586824f049c223807f26964ed20aac74b2989049e1ca807f1aaa36042258dcb289e21d48728155192243cc07d954b1baa556c093963a82ab01fc1ca8d810896372ca2780d71aaa11eca928da508c652dc4098155041e3762a5bc07f1b0211ec2258dcb289e21ec42c80d7296e517ca378dd8aa4b515ca92566982c605dc796565d889644a4acc563b9b021044b2e50f39aaa37646488dcb01f6035c879562781f6384aab7c01d002e046aaa0c4752d0a1d4440854e18e761b7c3b7548d8f961f829dacd3f08be121446e8877289e36329a5d34b276a121a9a5c44b2b865382934c72b0e6652fa8e2c47b03d6448ca4687fc91df30ec11bc1630395083e2bd820e82ab0e546aa8da508c60dcc225847b03d6085c168807f183e180c0b184111e5e38ac0a98155046e013401f8ee31f023f144778e86a217219c0cc4395acb20e5258cc46f0e5d0e56237821700fe205c1ca872f198a338cab7844b0c5a035c0fb887b10b2517cb13472f88a247121cac21700fe5504310839519ce3314acc816d089621e445e891516321cbc6664b19902e45fc67488bf8f6e442a1cac45106a2220caa0862100fe0e54b3d8d8d1812364c0b281f310f621e442c886f0396060410480f328be22fa1cac81708a20d4424c95c9110601fc08e844b29c259b443c88bd072a2c646a48d670e5f0dccb1d43958896205c22883510932220ca3e87310e5e) (ReplayFast.packedGroup 6 0x5c9c71a973520055cee1a9823506015ce60528528ae6f162cb98534981ae4d22b9ac64722195cc625684af2e615cce43c89150b655cc60868566ae5f270c03f8aa2ae5b150c7f0572b8c660df450957298e961592b93c64b1c92191488644bf8b5e12fa97dc52325f549ae1ea926aae4b199c33887348113047c044572380aa048c27d808cae431d9c66e50658d1e1baa753c0b9023e48e2490c05712411a468328ea6806b1a4401a4c4b8dd21b94625519d82964672049c4e901264bfab8fd71f19da1b9466d571f8dce1ba46f1530d8a324c32b8ec1df0161143e287813f2a0d5c6e03081210b0912ee0309256806b00d425d57198d6e50a2b8bc13f01655c568ca9428ae2700bc8c5522392961c6a8dcc68d09f2488a44fc89f23715c4602382f32e1f04c48e947a5895a1e92b86c029024a023225dc54509755c2e273930ca62713e4989489d92ce2272b84c17927b605f2b83c0650b821362000c4e90a7e1a4426a800109751c7e3b1870305b21c7a4bbc49512ed5c16741828305023df21e1c46108860dcc23f83c311b55c0e0b294fb1ca15c06228835909395bfe22f8485083a0c5ab7ec4610c6645ea94ec47125395bee01b8697046506f61d481bc91e342ec76784ed215d0a7e14f88f0a8d700b4a3548f185e623c2963c523258d46e636191b8a58f0aac96356f99f023e6413e8e86adef00ec11956f5a4be435ab79c87703f1565eacb847e9bbf377c5d485711761377e2bf85791bbd5bc62be85831741592e00a964aaddf114c3fc56ed830a119417156eb88aa08d4a6e56e9876e530622a843929814d562299354adcf161c32756e58eda5b8e41c892eadc3120cb1ad1770c8157fe3ab8564abd7110c24155bd902e45faa71c6310c79480622581f4a0d757fc9005065a0d613e42799064a63b09cc13886672639475631a91d4a88f18b4b1a544188ca538aa0ec139288d4a5e01b9296a8371a74a2053c58896506a3aac7552b794dce0168f86a5535074954532f85024cba9b1c62f278945aeaf593629cab11549b9407180e245aa339c6731ca95b7690296dcadbf111cb6a56dd8a5617f2af1c69d2bc501de2ea8076adb73afc27a8ecc95d718943118aeaadb311340fb47258e4a4352b6bd49f1a115b5692f81f6a5a705cc96956d38a0a17cab68c0fb20615b3e2309484ad6706040ae81e0a9cf11848cc411781f6045a849c5050bf501de03b84e4a0e7539c31f4eb5a2b21782759ceb309d63ad2835d06b09da41ca847d08f09da424aa41d483098958c612086ae9d5b1a1416396309d533afcb598ecc9d4f3ab475384eb1d515b3633384e4ad9711340fa56c9841a0d92b63c4570ffd48068ac920127c95b1691a856ca8eb1eb4a3a56c38c825b068bb8486ad7f151477456b784365adab55c0732d5523ce22788f2ad7b020c0e646db89ba1b6ab5dc4f921495ae6352805082a307ac0a856b1888e07da85cd6b1215613b485c56b7843e0bfab5ad6b11d7e5ace2758ec4ad6313cc27c90a2ad5f18943118dc6ad5b18943118d5ea5a716ac96956aba7b24ab497b56a98d3a1a841d85483809e520aa5ac45529695a9e312862315dd5a9622b94110ffd5a8e0bc94c2ad4309e42f0569f83020b8ab4ec46705c522d623d88b50c055a5e10d821d05695a4e06a8a5cac0f581c597560184365802b03d49f167507fe319883d03fd22d623d94c5280a43f4b0388b4aaaf555c077568ba93e314ab3dc37f08ea0fb2b36c46719754b4e1c092d2accf111c8f040bd817a3e02b2fc00b0012046ab2ec5791b79581e34086770fb1536e22a94daaa2f0114a8b5601843a0abaaecc877293d556622f9558941f283c2b88a149c1b383471f535b88aa4d6aac0cf131f920484771557388be1f8a73cce792a123ba408f8e8caa1304840918e76aa0f01bc02080aea9cf22041004e799e2e3b4c0928e78a9ab3c44b2f8fb485c718cc1718200a98f1184874529da97e204282ac3a3298d40fe1bf929ca05f3424a008b869d4705d40b981149d3b40fc74e827f05063a8a74ece9d050240ba81fd03f1d9a09f482a54cb8bae180aa41c45500920134a6e544ba236402aa12c5131f95501e7da94e71d09417e8218ea50502417a9fdd5811f7d1c968728724822705cc0ba81128d8b1b1424353f7a1ca45f29f3d1232a1210fa9d5c4db23914da611a944aa2e3119c2328d42a06b18cc2309452a063119ca164f5588c64da2733c63308c24fea727c6190ad925a631891789193004ca6a48b5834a570433f86750fb122ce1a980a30282156c0a44889821a501a443c015001205f21e1c4670785217e2b994ca8fc7527c88994928c2319fc33687be8c1f028c9fb439988e651fa1bec10d12ad0b7606f87192849094eab9914322e61d443ab861105ba366c12a82531a0909562378e6684a755c463d91431a7e119c66291730e6e11341298d7504a20e6445988a72cce4eb406f8d8c84a711bc40687c122e61cdc1dd917f1b2e23bc31a82bd089a119c6628c09030e52148b88887110a222430785a70b4a22d4437891d08520df41cc81cd0b9623d41298255010e135216ed1432ae611bc8b987510eae184473384532ae6450c23787e3119225a4af082dd1a9233ec11286e72c76202c8188d672bb205b406f871927550b762379573228645cc3a887570c22232440687372ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x19b42568019002212ac7934ae982de189c3978ae90c8256944974ae9ada227c2548d5352ddd2796317910c939327944e48011003e2a440748b0101ae3ba2548c75d1392004400f855b01d22c0406b89571fc63b4a4f2d08f02de1d745488ec90ab6162c0b7862712ae28b4319883d02de2a4431984670402060457485bf095a12c44f288011d853b2631384ad095e159cb9880f31d9228b2847d7270b7d42367ed96bf1ff54176b7286409fe302940a34fa98afa15c45804f4d82ba03240f94f278df2535a762c165288d3b0e2f485f285bb113416e4a83895a12ac5414a7b926a239449488b12dfe29ea571cf4d139215e458045bfa71605bc47885bf2e8615bc9c5816f0cea19b425684ab0a52149c37c80a71d863d347934a839f5214a24ddc0d71ded16fe9c5816f2d4e1d7439b84ad09563fdc7f58fdd1c72156c4ab8f190c82403c494880121ca3b1480685bf13f62a0c2e088171e9516fe9c5816f0c8224bc41c892921ca26ec5168a19144218c42df86570a761db24ddd38b02de23c4319846701f608042e08ae30b1626ea7f1d05d13913ea633a866d095a12ac29380a90df13e4625684ab0b1614aa7b6c9e52006162c56f4f4d8aee5d027a5c63321aa08042338a769e9313ac7fc4f458cf6007c24e843f06ae0b3a761c56f1d853c263138f089e4f2c042bc97371391279625589e51fcd2b7e3138ae914262b7c55c85771e13111cb7e4ec98c66119ca294ec3895a0064257801f234a15926efcddf0aee5bc275ec4ad09563b0c76484eb09e63af2761c4ad0956428476190b69df339440b28f0893d7139c4f54ed790264e7275dd5d912553ace06f8ef69d2b204c9cf4e1b88b21ff2701c4ad096206ac7014b11902612b400c84af003e4fbc3a5856d154651bc08d4b098bee403a551c59115452bee2568019095e007c3a5856d28ae561408d4aef8c4e24ca56ac95714192ace1fc849a954712b42579728910345f44408640917f18ac45f4a8b88b21cc43fc4a6b88b24d7a522d59926f616d24f5c5fd11e11a0e341908f1d750bae40b808482df0bac56a848705d62b54223816f11ba21dc0fa862b1611270e40b825285d70bac011801102fa270c1758aa302de27ac3088f4893d71edc58448b7916e0e4a4e1caef13d62a2c1758aa302de19d4336802300320044248849515f60d7c1b18359148a093413a89c32c7e29ac11280d51dae3be40bb825115652bee577849515f52bbe40b8aef15f70bac1294ab39d422aca577ca2713d62a2c1758aa3089605bc1af836306b229144e18a6b15f6541406a862d2765289e40b80b493d7205c235913d06960d3404289c285db1cc4a5042eb85d62914577835d24810bae13d802300222bbcb2a817905d60fe455982ed1516094433a8019244e05bc79542ed86960bb408592a085db006455989eb02de008c51381bb030a3c9a175c27b089e05bc33a801905d62acc9138f4504a24f2454542eb82de386c2558f4b089e19b4008867f06fe11a4b9a925d075e530c17582ed1db23d342a28afa95df0e2cb97416f82de2bba572c35d080a02d2485c3f91215248623d94048dfb115c1d946839d6613cc27c908c82df05bc58484ab1f8a16bc7e986111c521a0c33d86752b6a3f5a0b7d3a103be19d433684ad095605bc5518409148a248437e8ae4924319d40b78aa3081200641fe9227156629149d081df002219fc25585ef16221f6458487cb1f563a5c7f2827d0b5e3f047c99311204d05be9d081df03ae5d3c08e81c70cda12b400c80110cfe0e2c7f184e72e9a2c243df84030f6e05bc74a8ff11eda291412689211f22409c13e92251f513f8e0ef8fe315c91bf637e86e91fbe3fb42768e909fc70e2c336867f16121efc3db84ad09563a547f18ff0ae9b2acc1c586750cda19fc2f78b110fb22c243df87cb0f6e409a7f1c4ed1fc5493e1b1924ea7432c249d0816d15454e864788ae50cea19b425684ab2e9a5d3c20493a0ae9b23c4572815d2e9a5d3eb97816d16115d3605281e8a7434e8405286f90a595d2ea329290ae9342a42a28f00ae6b0dfc1fc83b293cb12b47fa973509d640624e9c9e502ca037c4e95747a93e5d1648f864094b72b7c06f8a5aae872b7c2bb8ae8ae83160c4d650318c4212b457d92712e6e40c2577cb0902ca27aa4f2caef02ca2792b9cce4922195c1e1db81dd07615ad674c827d1f594e8625684ab0b2e5ce285cc62f214712bc25890a2a16b18bc40a864ca14707ac30f505d945a03ec5484ebf86c602d2478cebf11e2428c15682ab20b9428e8519004a14b2b0425a8ac8a147428c27584ab1fb9428e2568fea9d7f12b47f584e70cea19b437e8ebe9d9b11449d04ebf895640142758fdc9d531afcb8348f1895612b475490b909ce19d433686f7095612b47548ebf21721e244784ea99d7e3b3485187891d51428e25584ad11e13aa625684ab1d513b36336867509ce12ac25696b50dee3b32762c4ad0962178275fc4ad0956428c75f8ec509d23b1a851c4ad0956429427884f72145429625684ab214a13b485a573f8c661194839573d8c92187ab9ac4e70cea19b4256973d1fd25cd47fa573dae7a13b4b9f90031d3219b433a92c71f855cfe27386750cda1bdc3c4878b1f695cf627386750cda12ac7f38fdb2e6b1e2437b4ec389f23b0a818c10f01e628648188a7eae4f) (ReplayFast.packedGroup 6 0x3c9e00894be9e030044a7e4ec9802245aa1e5c01107951ca600887288ce700443394ec38022506275fc01128253af600894109cd300449cc4e0380224e02625c011255101c60088070963300448df454f8022153a0bfc01102fd1a160088684804b00440124b1189ee4bfa57dc2f92e1d2b6e02c932f14412b2635c906495830d3c19a4ab9824646a2551c28b2599143e14e850e904f1b0c0339321104e4192541d715108129fe0168057011d0a66036829903b528b68fe91ab2e19288602c946a9433192c2fe4a1384fe016401692b528d6239c184811d22bd28361909466940b04e490949fba2a2237214ac2952e3927c63db823093d7465c8c846d9854e5c5a09dc13b2c0901de36c807693bf08242ef856a9337118422386272da9263e0b281f291e3160c8bd48b590424ebc21f4675887210bc1d7466d817248e22dfc22505bd15967b18e8703923cba256c0110d4e46c2255c00d23dd05be61e96031889007ea4f959919390066acc8c32802322d4256801f125621dc4cd84ad116a277c4c7856502de189c00f88f1083224ac43b81f7019212ac22e8a0508be27ec22d85bf0cea19b400c8011058659f422c834106660bf4712931a93bf15940b788b5095a189c00f88f1083224ac43b81f701ae286200fc01f116a12b45108565291605ba478c4ad116a12ac2b2816f003e28842f0c6310963189c257c44722f112b6255856502de189c73380f314fd007e2b2816f095616fc25684af13d6007c9fc8e66803f007c25885ef0aca05bc58888b50956284c516857d2d8512c600f8e030aca05bc58888b5095612b425888f10bc2178c3e0818113d6277c5098a05150611742b78641125224d446188e52249277e2b2816f13be12aa4f5c5650c4e05ba4efc46105c526b6109869900764e924d3c8e521a522d645a801e895712ac4d689a69217042ca0444ab93e22ae44d38aa315b61b9433a866d0dee12ac4858fde934f27c400f89a70aca05bc45a8a0d15f62b6c2c18641125621dc31385bf095a12bc560944f08324fe4a16401f803e27aa4eec8db1c1d191e3e094328047160cb61401f803e18dc4ef8b110c8e5b0a00fc023002205e44f889df003e277456489a702ca03a456080d71da92c062c1864095c30b0c1a0833693bf277c4f5c56502dd277e31b89eb13e226b455c972b13be189c223863d125621dc7288ae0935b162c4d64ae988ea203a572c0f32c392b8e49494e295bf55b4b204a5988d2296256ace25087d29fe2df8e6894f711ac19f912c94ef3eac811830f1e4129860c2973e94bf0fe49e84a5b889a394252cc3f925ed294e13e828320b12936b5a8f948fd71fac21f4a499de23e3c16c901a93eb035477b49f1902e27c245ac5bf002222d24f8c5bf22e5279648394e293a7205c8b949c988d644d24d6c5bf28a1266e50c949f13e915962df84ad095e4e2c4cd864b0ac9266e2df938b095a12bcb9c86450ac916fe3a585be9217429455c467f880e3afa33dc44f12151846ba293c48b7f18440b785bf0ade12b425786270c8e159c1be80f30cfe11bc33d8997902e44f233fc67f0aee28b47338ada9327150429f8eee8cff28647338ac08cf705bc25784ad0ade159c0988fa909564f4440b83572a163f9c4c98a5b0a8240c2323cae302dd18462df856f27d916fe2df867b0c2218bc4f284310ff9184632386110cfe265a323c6110cfe42e40b790a30c4226b22dfc67b0c2219fc2df899b0c42191c0b78997135b1904495893510ee23944e489d32806527c1be89ac93a7298422390d703ee51244e990fd14a5265e0b78641125624d443b88e51392265ca7389f4932f19044958877293e265a4e4ca59293e2b024cdd0a3221a38fc40a816f13362b6c52c87191581266e4cb8f09145a1c644fa49979e12286233dc67f0cf5184639b8817132e27240b789f114921c4422987fb0c22114c23793d126a22b941cf8f45275e266a524c9f1102e4f724f8c67f13e219ee33d866d0e6927c630b8997102e11bc22993d126a25bbc7a2839f0c2127269e089978cfe19ec33689970e6a4f0a4cbc8170cfe265c33d866d0e6a407a4cbc8170cfe05bcb1f84ab0c8224ac497887710b227244cb8a5f2e92035c3ae90f30252293407d89f49393500ca4f89ac9337417452449938cf619b439a93dc8cff19fc4c98fb48cff264c847816f0cfe1cdc33a866d095a12bc1a9835706821be42b380f3026a3e4475e864114f62ae24c9d08f02de19fc4e485bf0e6e19d433684ad0962264c09f835306ae0d042ad86f912ae3e4456f86411eda24a4497880121ca20e42f9876f0bd2312c0c08f4a932743cc33f858b211e05bc33a866d0dee19fc2df84ad003212c44c98641125243943ae8f6d0be617f440085e91c0606040eb81d522ae3d2c82f82b713e1264e40b81268cff16fcb93875d0e6e05bc33f8641126a23944c989a7133628ce223919a932705bc320893511ca24ac43b8993088e513c242845f14fd264e0b78641125621dc49488b114ee28cc4c9841d062e03cc07d8ad4946710644c9d44f158119fe39b89c902de19fc320892f107228cc88e89929467205c58c467f8b7e27243ae8011003e19fc40b80e914fe035c780859b0a3e3c1c3738eff06a228ca33fc46f0e6e16fc4e4867f102e2034574949d0bfa17dc2eb92c116020d4483e4b018cea)) (q (ReplayFast.packedGroup 6 0x5c01081430ad654d40e080a509c954d60078017034a136c058551f86a6123c21581350262087c10d830501e60434a8f86271bfe28dc52389ef206a15dc51e4dff8cee087410d8dfeaa3f19dc10e821b102a29046ffcdff1d05545e24a8faca6ff11e49bf550b8442086c22a83aeaa0b0c143c382fca9fb035406b8a5ca9e729f450a80fb1351536e2cf8a44a7f30fec9fc54d78f824862a63d6c129c552fe10e821b1d0552f6007801d01ce2684adb8a50a8d7117422f93eb206629c24f3c1eb13cd40b60ca902ca8cf111ca28c6330c4e120cb6f88db11c603248728907040618fc079856f02894fae230845d14014de60c29702a067087410f847720652a664f093c515312a6e33b866f043a003c00b821b015a1bdc15949e788f6448a4ebca9b13ae279a54dc16502c62a6a963c0d522d5486690c8482a573174c2b55219a6f21f9256ac46f043e08842298ad4a26309ec821c6770cde1be2819c10b06613a9627a91309d3740cc752827d20851a4610e821b05663a6c3488a38a42b087c110845115a945de23694be93af05b44eb514788a2003c10f821b003a0d64b104e83ae0a3a0c7d1827d1f15176e2ed96c49de7028cb004eef88ba117c5384ee7a01a17047b44a63ab322b12326c5870c99277622593ea85db0d0c17640bd888a466a055c0ab017a27723a7cf7d113e3e12055c11d001e00741dd80bd01560fec20180e70e9d27468bb84868e9f086c76e866f001e008434081771daa00dc3a783910f7e3bca3a7c21d1dbe086c76e827b1dc20aa41538eed1cee1a3c35c805929790ffe527816313a102ae05e811d043a003c00b821b003a0ffc5178a6301ce3b7476f946704fa51ac73b89f30e9e02aa1ffc0bd07fe27764ee8ee2959320645204a63801e00740738ee287ff02f408e86770cde087400780170436277476e8edf1c120ffca28827f04fa535c1b78eed1cee4ae495b92c70f063b9c7728ee901263bba1ffc0bd13ba38241ff811d0cee19bc3408221146211c47a58453146e3b841b78ef72356207c3138a4093bb0474007801d01cd0ffe05e811d001e007418480e71c123b84a6b836487db04740f5956f1c4a38a497c82a71bf10c5608f8e98817b035405e425da98e121a12dc44521d502f605e8a2f04b60fec20183ff149e274452b844304ba08344f989dd21ca5b3cb3b8a6284bb02f4517825b07fe295c23a83fb149e110c20189d10776292c22f847f11b6237c87288b110de09744ab860301e606041ef96bd039a20440928737228e485418a425d949604744f9956f01f64dbc7888a632ab60daa12dc11d04b6292c12e847313e655bcb04425d84b608747cc821b1f0238a405e8a2f023a08841dd83ef07da448c12e888d229e22644a192191f8e494c5648faf06d6124c7eb4ac989ce1d7c37a8ac91f990976019825c84b7086c7c08033043a3e6471480bd145e19dc337868104420eec184847123ae3d2c1f7825b1136453c12ec22f23223f3c34b87f51fa5096e90c825d04b63f1c35c8f1524a63f3428a8e86a97f114c89154a19f760b647bf54199c3e0b6471f40bd81aa09ec08e800f002e519ca5089f3017a1d3c05589d1010237e4a6b8a57283252faa6bc4690922448aa5fc27b082d1d3e08e821d043e0ff42008a4f06ca0dbc52b847108c2110c23f88db21ca1d3c19d80f3040618cc8a1881914cd528613d811d043a003c00b8221043651acb7c947b015551ae23981eb04f6047489184912d91519e08e8faf28a308747cb821b1efe08748c9827d1d0a0ee47db40bd84f6047410e800f002e086c05e96f9256e02bc7e285231f921504b49541988fa506413d811d001e005c05594511d31506610e821b00fa0204b7c83fd2831514610e821b1d0a3a0c3c5836ea85f0354517541981aa2742393c727101e10ac21a87fd0c2a1c3aa09c7d3101150463a68810a7f3098c8b053ef80fe2e9a9f3c013001203a29aac46d2c3e594c95081eb08a64f0c411935509360c743f553dda8b208029e0c37f07fa0eca9d9c6332d8244f29d2c18705c54e860868208a73f11dc0858206a1c711ac1a290e2a73317f4807538190b604aa9afd1a510194c86318913ca6371edc2da52db8fa61f3c3425177a2ee18f2966c633022d4aae06a957728052b862cf863b24c216d2256c2c315c20d041989121095a0bf2954c55b01e145263ae9148a53b439486a52838c5e1942934d2db0401497640a924188ae1fea91cc62f101a4694407521b888e53ca522c62b02da29128f7c7570ea21a121edc3db29a546fe36487a70d09026e04f809b004946c601784f700b250ba8d5d4f5214d469636787fd0e0e05fa8b5c16329ea07c28adc0370dd6456c4a18167257529fe0e48a7e805301540148088a2bf400479081231d2d44f6311863ca0e718cc83951358a6e1d442b4512d8f121bfa892c6d3064649ac139510da07e1f62878c0491cb2132c35487fe8023004487850f380224a7285cc01129b53ab60088eaca16f0044b5250a580225592751c0111d45044e0088112a14700449f350a18022545a847c01124d106b600881aca0fb0044941505980225a12818c0112a8106ce00881b29c2f004470b474580221d127f1c0112c313ea600895c08e4300443904f918022486a7b6c0112c79045600881148eb300443ac4f4b80224aaa7a2c0112a3d) (q (ReplayFast.packedGroup 6 0xaf416a8a750ed60d1c13f8a368b2b08747d688051f4d10a610d83ff082256ba186c5950ded06ee23d8fc3131228a41868a370e4a2054504821d1f2e116c00b802115a218cc23c8475100629d45538fc107823d840dd840908511c965148a371076046a186cfc3061a08747cb847908ea200c40a89f714e23f0454383c10e490c3610e8f971f86262422d811b08ea200c40a88051f822b947de830d14ce298c4f74a679c4e08747cb8017004220ec24388db14c628041df83c1119e3d8422181bb081227f2531c48711b6439412e81fd0c660f045574a518c5a5b7a4dbc5f10ca9262610d821d04f6410c8c9483b8cee19bc99c9601014e1bda214cac5043a003c0108a9502fa112c531837302da21d441d8e191e564394214830b04051fd6230819da8b252c208dc0ad1452268c08d819d13ce116422b899f0fea20544df862727c6121c4c488e31242241ca7189b68feb255c07893151f8506760568447043e088410d898d08c2121446e8a51033a3e5477b8e4b1c9210fc22c8457132a267c16982d9203e085c3fa902894a302b4223898d08c212144718907102a26fc319913d1361046e0568a291346111c10e845b08f211ec23a89992ade268424288db14a2205408d4a5188b63eb47258f2306160c3c4679025077e201c8154a2988a611bc40b8e492245046e402811a943b0dccaa549838e625ada056c0ad041a260c0568ab714ce189c2238a51133607dc51488770b06237449584850c7e4fac3189677143929464c18ab701ae2854527c44708c218cc7848485024243a24c1ce151412260c06b8abc9307385455b863314ce2b5c2c193ff14ae1164313863f125a20dc4978859125621dc49490e50442086c0fb81f3025a1064225815d04022a541db81c92a161eb44ed840927a628da056cab71c2a299c4c180ad14ea282456b8a238c4e271631992cd0b0620f2056c983156e299c4e2845f156e260c0568e1514ce2714511959f1429288e08e956f043e088431980fb2b36384c7888f23088210fc511836a938b2a344e289f693072adc08e8e1514ce08740078211003a189c4f389570882116422b80f306d6039c0558f971dc2294406a80cb149629b44c18a57149e118c12c82570b0645ecb7a95fb228a18c495e4ab7815a3854568848711ba21dc03f8a9f2b322c12533ce15023a003c10f82210436007453382ed01ce53f47048ee106922adc22b914788f210fa787c21d043e4dfa55bc11d001e007407380ab081e3b8a176c45905d9299e08e819d1e1e476c73980ab1c2a02b45339147156e2bda8a3c62d089a527c49988770af223745689449155d299ea7e8a6714ba295c2bc90d92af13c3e08e819d1ce653f408e819d1ce602acab78e151da653cc8a380fb14ea3c3c5255147941227cc787d3eb0fc539ce10f821b08b21cc41824e15823a003c10f8221003a114c70a914701d22b54a7e8e09087e122c7714e5f843a086c76e8edf1da63bb4778830f04fe28c270ace151ce62b541a2811d001e0074073845308d6448c33b866f043a086c70f8e09285e1be472f4e7388d60cfc90a4e1588de205c2299123023a3854ab7800f002e06749d7849d09364be46fc82a71ce6589c4f74e2181ae445257ec4472de9294606a8a5095bb21dc4959498956f297455e8a7d0c4e437254dc627235528e6225944e93c3088410d9246939f0eac20840ad902a02b2348c44722d516b6230959e87db1b9490c42b5954e118c53a40ad8c5e194405682b503be3f5a15ac0ad22ea086c10e867723d219bc31786530b0e1bdc74183ed056a291c51c86e520310fb610d821d0cee47a4337862f0ca6161c37b8e83001e132408e80170ca202b42f684e50d221a0401085ad038e075c73e83ed139e37e47168e211c6250c471d92f32625273e10e821f044210fc30f84590aa6155419d836a87db18bc056866f0d0210ac22d87fb0f7e102451b959f147902b633b91e90cde18bc32985870dee2bf408e800f043e005c11080ad139e2a6cb4b8f0f2b4a116419e83ed087e116c55b89db2b3e278255bd5b5156e567c56e55b581063a62ad2c62f0cfa19bc39a80ab0ffa45de22b84109e1f19f433793c306a21cd24e7c21b043a04740078017015a19dc33786f71d06291c51c89cf0dca020c7484e1583d645da57ec11d0339288e5078805091e046a4e2c5831e11046e10e8017003a11e440184750236288c4e28ad1150e2abc4df8a7701f601fc70a8f0f153e0f041e149c58c6627143198afd1e1229d456b92cd21ca24a4a4c8abc94472824514898d0046288a4e2c9c513452bf62bc858315f927164e289a92aef5b04a4c5115a59a03ec88a551f888e121446d88dd21ca21dc0fb85ff0c4e288c5438117137d283e33b848f085619bc10e821f04360d4c5078305027204f49f6847b284a1be47415425946e291c4f78a412a8228f279ec1d7082937fe80d8ffd0ece404a575c21d04363e9c7c7827f2025283e23d8353091e283c2b7858f027e37fc51b89ef1e122902507c47b05f2547c1a98805091e15ac0a192a7001e005c401847527da283c05884152849283e33b866f0df2005c05284e528d23f347e88fc92e3e1d945758a0f2cce2b5a76ac21d04363cac79e8ed51e5151a60e981df0bc93b5679c8ed51e6a51a47985565888e18b40fa55418aee3c22a9ac2090cee) (ReplayFast.packedGroup 6 0xa9c1eb468b89ce0c9c80b827f049e016427984fb1fe6400470080490aae3bd473f888d11321a2c12f4e7fa01a08bc73f4e019c0240747d382d9260e3bd27d3c327202e09fc7a08037049e239c446889904be155c345c55914ed0936b85824c87af139c0ef80b12e2e01bc80084ef1fe50936356900d064e405c126828123463a5a126cfc1009e1ab414d824b1c8a0934970848b278e40749618ef52622409c8068327202e3d041eb8e970a36484c0ef971706b65c8480043d78d1640ac1eb8091108e25143758761100a408a1ebc1c7039210541eb8f6e9f1f1ae43598fab204601e47b5c28f12c5396680084bb1e41131e2638ef4864f3f04193900d1f1e3dac72c920725e13db696e90229cb31a7c9744ab989e22ae2361d22920550c9e1938f93261a4032193cf41064e3eac283d1691f81131e72c901c864f3f041938e9704fa1b0c7f985070ac615648119001098e04c477a8693203a3dac91646c39f8200dc3618f6d20013e3ea398fd49edb3f54a39900c8d871b0c7e083271d2e09f426384f1264d05c60a58170898f3f0405f9017098e3dae1548fd48fd34a347f944c7817e405c26385192019131e05f90171f820c9c74b827d0fd21a7c5a58125098e3bd256dd297204d1fa634f84f11fe64ba4806432780d204d415592b6817f3f041938ef5009202fc09887e9203a1d9c56d8e9700d23dac2738f449ed701a47e08131009209fc35c868f0dd625049468f6b1fe52b6e1938ef51f8204c405f87e9203a1d9c024827f005a13eca318943229e239c16891d2864f03cc72383271d2e016427d8125261e2b6a193c27f0d1e3f04034813500863db47f980672412408c1938f8f1f4e24947ea4fa784fe3fcc033868f2412408c7e080a91faa4a648154f8f80863d147e04f6d80863f0409a80691ed714247a2ce63015d3cae2ac8ff29e3f408c756c55720013a4e2ab90229cff493480e4951853a3f02000c53f0e061d94359868d12a2000491188f492a31c0c4a888e89cc70a9c7ea4e4b86864482720c69d0d361fda448c00d00120702349c5430d2608bc448871e895b4f1418dc91f291509b623882c3066209b422c84ad1cd207b418d44ad88b211c41618e2522c612b270cc443283d125e4f384969c2b11948164e13888654ca4c7c62b131d22fe0b688be9bff07acaeb44bf807212fa34bc3590d2d2b963198e7e8e4f204c3934ab7844246fa546c4511cc529c623c94108533149414c4a6785564bea25dc4ef0975298e34c96f694930e44b7d4989886a3d124c3c4632205085e2248216930b0854a94498380b24cba4b3c46329a122962299362892f07ac24b489388f258aa403d43d29051e763a28eac8d63110c35847258886508a390c47520b11b0623b95d48d2f11649ab467388c655522ccc69b2bc5107622c91c4877f1024abf43bd84421c821c7c4751ed90dee3408672864b4b6c406430d88a611bc40b935f13a50b5e230966c84c3205491c421184c23894108426188b2260a108c21f044206ec9da414d843e0884237843e826f19dc3378599061902ee10e8fad04363e541878fc31e460d6c1b08135026204dc74c8ef7200609f402c930f145e406416c8783203d0226056811b145206ec2ca8089100a201c1be8475205602ec0a6901904223a6409f826105ab4fb4a124261854e3f5a108c21b1f2a1b0400b802100b200b4108808d235221047fa889923da3dc480785d50389084627984fb1fea155c801414da0860aa47eb40bb84363e5433b866f04f609fc37c90188113022413d904315d5022608d81bb204a283c0448e9302723bc409f8ffd017604d478f80b904363e3c019859500be0dec16a8e41015a116c21582110442098419287ed20420ef416b841d090a233c46e83bf0f3a0e3c43b8893112a259c3dc862b03ea05740a683b7130a20c21dec0330d2d0c9610d8a4914da28bc1558dfe817719f433787248113409408d81bb141e003c00e83bd083a046c0dd859504363e3c8128a0f017609f413082d51c82116c04440bb84363e3c01681bb0b2a09f4812837b0236283c056867d0cde3c7c09b81311ffa3bc419280bb0e4b150c39a901a864b06ec78f832505aa22c47208a2908b60c5c53a80898112111c46740bb85a602ec34bd1892321022610d8f8f005a06ec2ca827d204a0dec16a88b10236283c22d84270836121446e88e110ee20e40448f1f062e0c940988a8d14963bc416c83bf0ed6223444c92b48113003c00e8089077b03bc778408981e601f4812821b1f1e0dec08d80c9028615bc044437b8d261a5c1de901a84c30b4c1858a2f068e292a044c0b904363e3c016827d00be409433b8211077e2234449889504c2259c42390130ede022492c898709ce2094b21930106ea0dec3dc9020877f08bc118901b071e0ef63f6902084c31ae402f888d112a2264423826124b20efc1de84e709e6408c7b592531fdd10760dd811b204a283c33e866f0e6a046c0dd9025141e28a452b8ad704363e3c2ca8a49027a04e46ff8e9304fa28dc1548fd085ab046c8128a0f04363e3c2ca8a2908b621d445288db12b20b5420e848515ae295c39282d92db218ac56247259c82086c7c780ad0ed60b843b6827f019200cc2b78a371fa20a9c749814300b213ec079932f011910765148487089a295a16ac95911b610742428ad714ae)))) (q (q (ReplayFast.packedGroup 6 0x24480b827f0d1a44e48a78e05097a239c11880bf1282226412f900112fa3bd401e81391e890a56984900c84bf093c2ab85591e42017c07040bf87160b4404890170d72013c7f290db0ebe1c643db80be824b013c7f2803b0122405c13f86b90d1a23d447d9139229e251470284bd11ce08c486d82d10e320e2c3db875f017f4074992902681273f0473180671f82013c7f28091202e024c800813f24ae00ec13f86b911ea23f447d914f11422514473933321b60b44184875f06d1024e7e0804f1fca00ec048901704fe1a344138b4b027204d477a8f2112fa483c25d40919faa40340488fc1024a02fc0498e97009e3f9429283b928e6281493b86ff20021dec5608783132629dc6ac424da546408a092c125017f024c05f412589ce097a049c04f1fca3f5404984f7201a4004a398fc081273f540488fab00b2013c7f2802f201a04947c9827d1f820aa4a399001145a3bd4126902325da3c84098829525d23fcc4b68093061240743c182f906d10a560278fe50d321a6c80e8b110a7e1d8c381829391da253438d424da01a3f540488fab024a3e4c7e0947320020aa40278fe50ee61dec80e86ff162214443f488e8824b3f5480686a105464ba47f98fc11faa4c0c7a082a30d4202447d58059009e3f9414f94731dea4004092929f204646ec2c288f50ec644e480e902b0d2a04be3f69026824346ec7f940e19f56408c53b92f4812302441498fc08123131c0709001024202447ea41218a0e457a048c0e11d2e3e747b78057009e3f9427b812101223d0401c808b108644e434a9027283604bc77a81bd1f262c44126412f809e3f948fe80351f26407439894268243038474b80911e8207247ea8f9d1edd03860278fe501223d0401c8e45259e01b47c9942b061204bc77a85071e4202e414a90010a8204847e0927b20460a6407082d9203a396c27385150cda3fca14cc5410d322134425894f11da1c7c8fe901d09ce396a14aca671f8104be036803d05320a5409792870a4a403214cc52328e10a56790803d00da50ac36695df08e2024480083d7052a3fcc28a941d2512312a14ac06d201a149414a80b101223d0436681e5053214948fa902687af01b41eb81d520190f5e93f8fc08533013c7f284e90d2a23a48ca8fc12456048e93d902281230a64048804f1fca131c80084f700fa1b347228fd51f8245a4790915f024609cc1ea83cf07d240741eb9023205625dc9259298898f131c3c4902a898f4bac80642999d2e0a6480641238246013c7f284f70646408c1eb83e920390f5e29f92ff0ec6235a12fc6c31f81093680e83e91f8102fe74b82ab1f81013e05f804f1d2e146c80640919f264c0c7ea404f809e024480b92172019024605f83d72002024498b8f92812302447d5824d1fe61adc141802d15723c84039825e81230a0405f900d0a0a145c98b8ff3200202447c943d78a2e4032193c29b1f81093603c824c84bf3f04027804d1c8a097c1418fd525ce3e4a12fc25f20463dac7ea425f849a3fcc806805b017e145c800920925fa1a24263424d817e139c72285032002093481186b30eca3f045518f93050600b48328945108e5c8c790832125c60a3c7ea424d9faa3dac7e040bfa2de013a048c6b9005a02fa027cfd51f820c9c80b804f00a71adc7c78ff2809f40347e08327202e3d04722824d1f560a3c12f8e9700a600ac7c9804f0d5a4b9455192e72586092c7f9807300ea3bd417284f31e423dbc892811f03923db2029d00d049a3eac7e0828f04be3a5c19390170d1e0a0c1eb89632046024402985050a2e3fcc800805b241102461939017201a3f04147825f1d2e0a0c7a0809109f62194800914f252e51e481340539f8209347d5828f201a097c74b83d712c6408c19390170506014c77a926f203a1c0c3b0868f1e8200dc1098a3b20ca250c8a78939252e08c43cc902707164d2a1ebc327202e0a0c7a08037201a01cc03c80751e423fcc7b784f3157229fc80088430a2e453c87c8ada84bf010c28d81df25b1014e7e0824d1f560a3c8068f4100a6409c9018e9704be288453f92591ede3c847858a0c84bf3f0419390171e82024427d88652002453c73f40539f8209347d5828f201a0c9c80b8f41252e2234431805301223a5c02183d68123139c14784f31fe644dc91f8949245e3dba029cf41252e22544238213049a3eac7e080531d2e29fc048902b1ede071c24a925a849b0c9c80b8f41042a09347c9827f0d16014c74b805904be012477a8e01204e4a5c4468895108e5c3492c90011e424a347954e0184be012477a8215049a3e4c193901704fe1a2c0298e9700b24034510970d28f24002510c843229e08bc80e89838fda40aa12fc215049a3e4c193901704fe1a2c0298e9700b23d0401b900d1c8e097c77a8a21204e1aa426485050a2e3fcc80092fd1572260cb864a2180b20c9c80b827f1e82403494b888d112a211cb8690010a2e38043f4425f842a09347c98327202e09fc34580531d2e0164347900d1f823d047d39027252e223444a914f1132211c4a1825f14421bac184811d0ebe40ac24a93b1203a1d9c800864b263d3e9e35484ca817f02fc55c8f2080a73d0401b900d1f82010c28d9203054e49dc0ef91f90162281451d90271e423dbc0298ef5252e02e48ce468b849a3e4c8068fc1064e405c3458e970086) (q (ReplayFast.packedGroup 6 0x405c34686b300261bac4a0919500da40044868ef523ee3c849158ff30a264032036c07700a9004e048901700f20152000c0550122405c000901d0026408c0398e9700da01e63b2900100ef1484806407380e63eac13d8091202e39141418fc11faa01dc7c9406d800240740398fab00aa09ec0489017009e3f9403680791f263f047ea900d0a2614840ef8ff32002249c77a91fd2e3623a479091950642495c1ed80651edd01e600081da80e7024480b828104fe3a5c05f8f928027024480b8fc100263eac140827f1d2e50e47c940139f8209ec04890171c8a3f5403b927b1f260a0c74b40019f8209ec02a804f1fca024480b868d00023eac140827f1d2e3e4c7ea900d00820a840ef85130a4224948138ff320023c843b3853f09765c6c47a8ef522720bcc8f184bf074e3d02000c055009e3f94048901700263e4c1418e97201a49ec289852120463fcc000900080273f5413d804f1fca024480b868d1c8a004c4b190230ec21c0c97380471dea00d42a28292802709ec0278fe51c8a004c004807300f23c847f98fd525ca038417982e51dea4494126803481c34b94123824b0736199c334831f04e60b3c93540778d4e0bd49e38249001600241d1839b04ee0c7c33882cf24d609c2033c04f1fca024480b868d01265c4457d93131f2601148ad8f4080ab3f540758ff300aa0a540278fe50122405c34680e100ce3a5c14c902700ee44e412f901d006a3bd40de86eb128a211c4a08899053e3374017914f05e23e4c8c682311f820b441c5813d051e166c7d588a514250bc60278fe501c2019c74b8299204e01dc89c825f203a00d477a81bd053e0c9c66e41bd8122405c13d82831faa06f47c9429f80aa0bec7e0425f84be0a6602a804f1fca01dc89c8695201a3f548158f410c9607742fe42958122405c3598e9280ab40ac0338e97009e3f940489017005e01dc89c8e052002150477a918b203a0a5407091b90d1a015481186b30dd6251442397231e4204bc7c997111f8104be8a7804f1fca024480b868d04621edc09742958122405c13d829880ab013c7f280671d2e00bc03b91390122405c800918b203a03840758ff323721a3472285630eea1fb4790915f204e01545d486950f6e051c7ea8f411b0e014c3f983a7128e4bbc74140e18122405c0278fe500ce3a5c0178077227238148dc914f0d1a1d7c37380e1200215043b2918b1f823bd4811901d20560be438387ed0e6a409c35387b704623e4a070c091202e03ac7f98e45205603847d589490aae15448118761203a1fc414a40e1a01a019c74b8059049e024480b804f1fca00bc81586e701d63fcc32585fd038e15642ab808f235e0382075c091202e013c7f280671d2e00bc34686b71f8203ac7d58281201a0a7c86d875f079e0bc480043cf805e4cb2178d02b0c964c9c2cd429f8d6e016c4a08945232a211c26b93130b7a4942075cfd500ce3a5c02d8091202e013c7f2802f00ee44e4702868d051e03ac81182f1200248242a0918b053d0bc60759023051e024480b86b700ce3a5c03b914f05e21e1c1e78ef507aa5c9443093191e423dbc75392df0612072413a83671e820054004849509165c221eac091202e013c7f282d105ea3e4c141918c879f1e1c147813d05f2166cb92836f2c8a489c1fc88a485e3024480b804f1fca01dc89c901d0ec21c0c01a8ef505e20bee3c7902a85e3024480b80671d2e013c7f28077227246e434684a319ba2b9c14189391f261ebc0de902681d70a3c0338e9700b6024480b804f1fca00bc03b91391c0a46e48a78e450da6257c7b5832304e63c840098009079e0f5492b88fd10920bc4800877f05f6407401a8ef5027a0bdc07542fb809e3f940178091202e1a347228707278e24f47c99027050627c2178c04f1fca00bc04890170a82462cb91829f9dea407414cc28305f63e4a03bc0671d2e024480b804f1fca23d44a98fc100ee09ec14082830dce1b847ea8fab1f260a6472292e325de0c2419182f10746408c9dd873f0e06407203bc0772019024e02c80571f5644dc7b740779086013c7f280671d2e00bc8158093038e023c02c805700b63eac7b780771fe50a66a148ff28523024480b830906464ad47d540538122014c80b40939286210c0278fe50122405c34680930dd61adc3598ff30532408a049c8430122405c36f82911fe60a64811876501250a660278fe500ce3a5c0178091202e158c79097231d590a4647a804f1fca019ca148e9680cf019c7e0409394324002033c0671f560a4493d8fd5102245b41ea94d280cf024c7c9804100ce09ec7ea82991fe601bc05881df20190a660278fe501263e4c04890171f8250e480e82991dea00d447491951faa40349099277027e396214ccfd51f822814806406781263e4c03381dba03a02fea1c8fc080cf024c7c98091202e1ae40278fe50d1a019c3758943227200d477a80bf1fe62544a8381391f8102fe0278fe50122405c35c868d251e019e0498f930082024480b804f1fca1d9c7e09001053a143c09f8ff3015e019c89c80351dea0bccb22406780ce23d492b40938122405c35c804f1fca09fc0498ff3017e250c86d81db203a1d9c3b08f1e83b7024480b827f1f82024c7f9806f03b6097e4c1902683b7013c7f28835201a3d047ea82a703b502fe0498ff300de3f040278fe50076) (ReplayFast.packedGroup 6 0xe343f987ed076e28d205dc017017627bc2238121102a516c5204121802e3f0a05dcad5146d02c68be90e721a502be312973e8127110c3fa4089886e203a03cc9931dc901de06f9547293d005e00b8a29012601e403b80af26ce0df403b808906a65092044ce492246022410d8f950cfa19dc337800f0d02007439a80ef203e1ff477b86210c5e06f416c86932a1e111cb7e89f2815f005c03c821b1f2a28a404980770cfa19bc007801d08561164a3f873501de407c77b812305b20d1c52e81390a8604bc2c79002802f024c03c80770176005c1ae83570926048c0574017812601e403b80b1102a048400b80f3021a04bc09c8a15157a2974319965b03b643a200bc0770242205403c80930162005c007801d01de0df40a1856f025e04e450a8f09157904e63128139088e076c0a685772dfa1f8c4f9414d8fc629b209cc13915ad048608781208273295c16e8a74816301dc10f8221016102ee03b867d0cde087c110873506ae02c65078353276a07ac40a9424802f024c03c80770cfa19bc09f8a29002e1cd4507835328fe0b5200bc077027204d409f821f0436005c21892a5289a0c147068e092832297200bc07700f2087c1108017141e4ed200bc077026a04fc337800f004202c489188050ad6468400b82a7014605340bc89e0802f28a403b8135027e024c03c80bb002e50920a6c077027204fc00780210556028c0a640b180ee04e4514813f012601e4337821d001e0084110842b08ae02c409180a7054e0aac05184c902ee092c40083ef08523cba125c00f004205360bb89d71da9048e5238a3d0e3228ba058ca2900f201dc09a812106ce0a9c7e74093945201dc091813901260534126409380f2024c0588122849342344c9972c816301dc09a827b0492092a00bc56b24fa19dc007801712d6144c058936509c9093603b8123026a09ec03c824b82420d9a124c077141e087c11093b4829b087c10d84311b11048e03c8122824b2a6457b4123843a086c8988e82817701dc106947f141e0d9a049c27b00f2087410d90431f2a406413f8fac80f3007403b835b001e03bc04980791ded024e03b835b069e024c52580df14f9024e03c812500ee087410d8fad1f2a02ec13f90250ef6406203cc093024a048c03b859106c60d6c1b0834f043a086c3be87850f16053409c8e5f15d63c6c78681bd03b6092403c830f0a863df416c8a5c8493292c3f18a7c83b7117c23089f6837b295c06f8abc829b1e2ca5f8124825f19f433b866f0d022b44a878af72ae62a1a049c077073251fc09281230b220d8410d8093027254d439b877d0ef616547ca827f20310496409807706c20d3c3a5812e824701dc1ad8361069e086c0988125024628bc0978f951dee1ddc16c901e825f28c405d9024824b049403b810d01e60d8c1ad8361069e048c51789ef05ae524c46d90e5040618cc564412580ee0d8c1b08a37024701dc09a8093843a086c0494121843a087c23c962e81d7434c0c2953681cf18ccacd40e188aa40fa05fc5870ad102be71f814c80f3087410d8f8d1f4a3c7413f830f20221dec80d4077815a01dc08d834906be0d544cc89a3132a117c070407780f202b44c8821b00ee116422b899512ba267a03bc077017e448a03bc11b00f202b44c8821d001e005c10d81eb1c9a01dc2c980ae817f039c4f38077817e01e403b40e788b602b405f89a302364ddc4ca80e18fc626a205fc11b00f202b4007821b003a1a5c4ca80e71352037c7714079815a264410f8221023601e4229848b116901e608d91e900f1024e741878b1499024623b93b480f302b44d1811b015a26fc3138447090e237443b81f7019239cc4ca949f135101de05689bf131a268c23080ad1362111c03b899f13c20574b7a4077801e00841c5816d02fa3cba039c2391cf5019e79183151ded015691f8eb480a717ac327404f87ce0f8421f403b82960174412401380ba02e441640019faa024480b804f1fca000427c8e9709ea400480684e703be1b647e040019faa024402a804f002600ec29590011f823f9474b802f0002405c029809300e6250c4a29139108e3814b89897d011a407477a857b00ce457a039c0131d2e024402a804f007614ac7e0809300a640047f2802f0002405c86d875f0eca1d9c811901d205612540398843108244e48a7889923720f54148812f06ce0a6c7c94073812201540278013007614ac7f28e97005e0004046856322bd01b61478495260a105c94d836c8077004c74b8055009e3f940489017007621048ca971900da3fca01dc055007601b6285900c807701542c585891f82013c7f280131d2e00bc0008091202e3fcc02d86b72626495c0e388f511fa23ec89c914f1142251470290db00763c8492c8ef500e60a44036871911ce3e4c179836905363f52036c06d1f8101ce04890171fe61adc000804f1fca004c74b805b24ae23ec4a290db1f82408c3b0806d9c86407201dc0131d2e00040489017009e3f9486d902b227246e4017855b20461d8480e812f0fda3e4c81386951faa4cac7a040139f8200040278fe50122405c3468013203a01b480087670a7e01cc752890d007200ec77a8f411f260bcc14e92bf074e3f52039c091202e1ae435981231f55004ea1c8f930026408c93d8fab024a015480685130241004e0278fe528723e4c00080550122))) (q (ReplayFast.packedGroup 6 0x1eb419387bb0b732c1c550862b0b72245c43f95988c3f0c9c3758a2500ee201440b8ad30a9a1c2422f861e8dd71bac3a8832700ee205c56984470a9a118470788dd10ee2c1c31595992dbe07d455080c902ba1ca437e87570e0e0082394c5a92a251c2692a8a888dd70c9c03b881715a6115c22c8aa114d21bac512965b11ba21dcacc8b068dd70c9c583832700ee205c5698457154210b4402854d0c561c849f18ab113d206aca44944307ee100c4af461f864e2c1c90d940513d101de2a68327101a2024219842b08de11e45698a890c3e0c9c3fd86130f562be43fc83270e2201dc53487330531187e1938b070a9a45fc55888090f5a561c1088aa082ab203c044842b02aa187c38487fc8a9b0c9c3eb8ab10fa6128c2538b070c561bac4008751052a1c8455084572c72048453487f9089a1c4457c80df0a9a242443f81f68e4318ac22583730f6e05b49c885b88dd70c9c583862b0fae2ac44e98ad3088e1174375861515f2434cb6f87e311ba032453488772b3207d4550815d0e3e0b1c395870e8e3f11643e9829502421c1e399824129b91bae19389d315a62c1c3eb8ab10fa61bac14a845d064e434c46e88772b322a8413b87330df91bae22e832721a6237443b95991542115c37587ad0ffe1cac37eca690fc62be2375c62b094612a446e89130b611b863a187268dbf1f5c53845b9894612a40b685b88d8704dc10346b9902e4d42356c8010525138e27185e28a8f15e42a34699894612a431185b28d2f1f5cae3855d0bd11a4e1be89b88cfb19f4908468b88f61f5ca7646858952129c31986568d03190447f892c8cfb51f42eb85df217519de31885c48ce3204c8f3450789521294283421f843e4842337c6310c46171625484a70c7a1714494841f11a519b625184a9094e39b432b45c58952129c8bc84250cad16eeab889b28b6f0c9c51285770a1a28aa2cac1812421164e12883c8862b059c18a458586fa26922a7c8152285151eab889b88a570d5c87045158946129c06b862d0a8d144ea1e94790fed0d3e317834e862b1edc18a4327864e128c40a82b51fcd14461be89c68a1f115c1924507832a52c425085c48a0721dc0ae95648993117c23089f887d30fa44e644c7898a130c00496cc897f27b41ed8b0a897b20549b34437886e255a25dc8d912c110de40a92a927d910a621b843104c10ffe23c826087d30f6c50d43cf8af60f3a1f3c7b714890f6e25184a90c560594b99964287af0dfc1fe93d487ab18bc9de43cf8946129cabc862d2691003e1a0800e864718d4b678885123a0c8a1d1d60d073720048f5438f8fae179a1c6c4a50719050e0528142871b136c7f5436389b642ea1a7c81d0ca10c9e2c393ec864b11d41304323895212940c385c48643113c8da43158b6e18042dd430d87ba0c8c40842fb86fe1bf217cc91f14710bc623193b885ab4b44af890fe80f3092403c42b58c5e0ac6a1e87fd0fee10ac22b86a9239d0a863a5859106b61cc43ca427da7de3612136ceb904fa40e2007c00f04d90a7e007830c853b003c192409b801e026a14cc00f23dd0a5600792da8527003c8d24261801e0982008c00f00210a4600790f28503003c3ce4277801e42da12fc00f1d45044e0078112849b003c850424b801e1e92110c00f211d06b600781ac843f003c83e421d801e1c8210dc00f206106ce00781b28423003c70b41db801e1d120dec00f1fc506ee0078fa882ff003c7c84177801e0e3a08ac00f022905c60078f2682ab003cac74139801e1ca209bc00f1d8504960078ebe8243003c75e411b801e39a205dc00f1c0501c60078070815b003c49140ab801e153a012c00f02fd00860078684802f0094007c00f04f6005c09088132085005e00b800f043a086c8c9401d806e05c2007c01715aa02ec05580ad003a111c24288dd10ee005c108800f0042046c0bb8f2d07fe1f8c092411b802e3f0c71284572246204c0dd40bb815a276c007802102f2005c79681651589007600b800f003a08440778155002e3894108800f0042086c0dd912308ae3f0c77081770fe652841ff8f2c815b02ec0568139026e046c0aac81f024104de00b821d0436028c1598137029104e600b8211001e0074077412f81f63b4a056c0bb025e02b42018409154e2a541b99603158902b600b8ef3015a268a097c12f015602ec00b86770cde087410d813905623bccb4a8f7f1f861de43c487811e1e3ef47da8fbb0d26547a09cc1390812055454f83732c062c120aac0170422055408d8813024105562238017014651444f987e3142904e6201801714022abc05689a10146519a097c12f02710536313896882730df408d412f8cee1a0449090fd0fb20552091c0f3040902ae05d8123002e02ac097845d28d652f2097c01715aa04e45538465025e282209cceef056902ae00b8ad5015604e44d1814d1e1e29d4233837d1411053600b8ad50156268c00780211076100c1fd89db2cd22a5209cc0170156003c01084610272076c4c68f0f1076100c1fd89cb02ee54ac4fe413988be005c007802113ce43f409789d508ae05dca958a6e825f005c9a18f0f0235048e00b8210817702ec0568990817728a451b80bb002e40cc518845f088e084451782bd2926389c46d88dd119e21dc091862b147d048e10d801704223dfc7e18a2f044207dc0fa94a102ba) (q (ReplayFast.packedGroup 6 0x1d123d2c44b03ed1e762bc8e208f23247cabc477581da1dd477b478b88a20d44441478988160da23c2c07701da1dd477f47838eba224c53d477f8d261bb233dc4510cf51df689e8dce8ef31254a8a95168eef3e6499f8fcc822f045c90f94028ec75be43b184de8eeb035c06a8d228ecb18cc41e92cc8ec71a84b0940eb8b0656fa01dc46101d5000e001803a8027000c0094761800626b23a2c00310551cfe00196748e43000cafd470980062612003c003000d1c1e00188328dfb000c41246ed80062352332c0030cc91a6600189368d27000c4184685800620a2340c46108be31aa32bc0d70cad19f637287e480f301e4846467b86b2470a33bd1d9229519be15680b28cdb11d440c939c8cc73f9c32ec64b1fb9195e07d812910aa215c872890326a6045a326c6070b65187ea51962929dd0706aa99107038116eea72910c8b73160c2bc8dec8b6f293c4cd4585adc64dd22a3c5f71f6d145623d81eb08a6274c40b949d065a48cca3e4511aa9e06ea283d3d904e201d494544bf88de265a253c45904c101de03b8b3f086e01dc59f84a717362ee42239457177612fc5b0950d16e6117c24288e3120e2eb4282c5770c8112fe03b8b3f094e2e6ca2b8bbb175a12a63f1871901be527c21195452ca1129e03b8b3f08da12945dc881713a6515c5d68bbb0aee55f2252c46d08a6208c9aa8adf069d0fa622f917a83b721dc495913c81632a2c39896390f76076c14086ed0f2101de03b8459016218cc5dc862f26ee02ac40a83250ffa2eec5cd8b8f0e222eb486988dd11c221dc41c885f174a19345d985f12c862ca2058c3e9173602c440a8bb90947189c21240b187d22e6c223846100ee11645d684a30c5e4ddc19287fd17762e3c38880b1090a2ca4470883910be2e942f8864c89470fa45dc8bad0c5a2e6c212c44708c245e21f4c07708de205c055872f169e2ee45d68ecd177652642bb83cf925e20e41c6d1730e6e44721b1c241076101de5b083cf173601dc3198bb9102a450c5b99573175901de1e78b9b08c22d844da949311b6237487288770406080403b8b73071a2ee41ff845706c50e3600184612926237443b862715fa5b640a580db002501de1e78b9b16c20e34184836b00ee2ee41edc8151f8501de230949300ee238a1c6c813071a2d821e7cb6101562ee4319850d17760c9c5d64077920e01da1b1c36317010e365d680ed1d650d8eacc8bb2864f3aeca4c4077a27a2eca002c81314d5000e0019457064e2bfc193800328ae001403b83630c622c4c1c6837d2ac2271cae28a8e871b000ca2b8327097e00121b1c00300ee189c31e892b10ee55e42884327800a01dc1c68363064e2bca1b1c363000a000c1e7837d13650e361b18077071a15dc576438d80ee00141b1838d0c8224d447290d315550d8e00280770cde0f6c1f483cf0aee190449a88e521a610941b1838d13b11096349800287d3000c4f1892115e50016001800528ae2b6455f8003000a01dc2bb86411256240c28a8584871b503400143639242000a191c2412949000e00183630646287a1b1c003000a282c03b83278c4e19da191c003000a282c1f48323102628ac1938a110bde0e32191c003000a282c1f4807706c619041918a110ae2285a1b1c003000a282c8bf8a03134e24d2002c003000a11bc1b18817143616e49ed89fe86c7001490893d1102e075c807432780ee128c25286e50afa1a0427e4323894a17bc1b14005800601dc1938005064619044f189cd2ae224ac4c589030a290c9e40b80770c4e0c9c25484a5094e195c3368e751cde14142fe4323800601dc00286411256240c489832314362bb428a85ba86470c8c03b4005800600142db8a16800b01dc3188817094a001433e8546800b01dcab894ad1356160c57f400380ee189c0028003083e1a12002c0770c4e109434240038a0e01dc3198627064e128c25286850c7a50b4171892b10ee07dc0fa8e391c5e38cc2e985050b9a17f42de8e471c56129471980050006071ca348dfb023e187c0cc83bb0782388c92a91408c3f129471986630cba21a4433896f108a1f349ae83bb078209ec91f8e228b8b1164261943d0d521fe22a6c6a90985141e03b86330c4e153430f85070b8a2b32283c0770c4e1a1420f86330c7a24ac43b81f502ba244c283867b0b8a2b1a33dc0770c4e128c254866f0b7216c45548a970f5a115c9e0461f80ee18cc3138685102e01dc3138327094a19b473796d31ce9153603b86270d0a0c9c25184a51c7238bc8498e3289931d4414e432382ca1a6203bc32706462b4c40b846f160e18ac03b8b0f094612a42dc8aa100fe27049ed89e902ca16cc4888917123221fc2648a5b156229a41ab867a86470c9c583862b00ee2c3c25184a9088e15345128461064638544f48ab108ea16e4550845706fe0ff430f8875122207d4375c5b102ba1eb49e0461f8c6a12a425290e51232080499a85c28b7312a41f3454d864e2c1c254837d138201fc1f38aa089931f2c25484a5031217220cec44703390ece23a87d1102101de193854d00ee204c40b8b1715a616e4a62916d1022571c2648a89086610ac5588b07088e466c47088a311ba244c43b8327094612a4315921b0e4207d44f48aa102ba16c43d683b3076e10241118a430dce094414245b9864e187c3d686eb0f7a16e2375c61f0532) (ReplayFast.packedGroup 6 0x3a1c2b2802704861a524a3c5bd09b63f1c2738f6300ca134c47e884908b23cbc2f492670c2616a44bd87510eae008442a85170a42147c3ff8fc51d0e159435580390d2b479404740c189b63f1c27385bd0bae000435f84d111ea252c06085d71c520b4496b94c50ab615847e4920b0af2160c3f886598cb23f3a060c5bd09ce136c7e385d700021afc26888f5227217444ab8f1323e20c1cac080c10acd0c1e71484e70a2e14847e28e870d2a047c7e98ee30fde0c1c07449458c6e250e20885fd1f95250672e8b2702c62dfa49cc2c3228d24de23095ea92470b8c230846716d5247e2088fca922f166c48b491d861e3e8248bcddf1fed2436319945285df53fc2f1859b0b560bba47fd2670ada1f3c3e9853710aa09da430c0c910c123ee3ac8ec8891b057424648ed84720db23c9c0010bae3dc209cc3550e96479ca0987cf02720a04378879291d345fc42748e7a01e1d3480148d792be22d246ac5830af23732469d665039523361828301294a10e41fb828f07e122d61bf83f6915f4e0432048a5882a0ed2063c1b5026e2c64063485b8c82216c096457f8afe597244fd2350a5a58b244cc5a90f55157e2af85e8912716a48f54871888651221e7c1a9079d20c639987be8f3f1cc4725479da40a17a23c2c6230c4a32723a6c5ef0b3519de3db837327a623347aa446d86860b0c23c874d14e2571c3e787d329ee04e40398280879f067c00b42ef813614b2073c5ef167102d605a8ecd007502d6075803b26da00ec05a863701d611bc397807701ce20c43c283cf0c8102d601d846d03d603ac229947d01e21b3c05a82c30cee2a3205ac0eb28fa03c4367803b08da07ac22980b521fa527425f88970f4e461cb7740b580ee00ec31b80e70bee0bbc05a83510f3a33ac61c8ded1be6020406b8165025a21c40e740b581d603c4a3e803b08da01dc07380b507be4b0483c479d81d600eca3e82ef04425bbc1dd86370bee0d44075947d246e03c403b863701ce430c863859b0aae41ac27390bb20ae1b9c44f42ef8c6e03ac2fb8077007651f407886cf0e6e11b40f580e708a61f643d087a72dde10fc38882e905de41746f680d71df91e1665e8ce10f3a311a3bbc2510dce1dda340c67526e20ed22dcc235221e0c043f6951a81d7205c01d40e781d616e46fb403b81ce47a401d45fba9ea590a26ec7b70fcd0c3626e95fe82571084b01403b81ce153c01d40bf8a8a140201dc0bf00ee224c03b80bf01ce18bc2fd8af11ac2117c2238815061a121422c88db11ba23843fe90e510ee216441c87110d02327c07d959b064a07f42ff8daf03165ac401d80cb01a630ac095856f0b0242d42f88ddc8d0318bc20e45fb81ce20542fd80bf0d02567c03b45fb81ce18bc20e830d86d61e1205fc30d00ee375c6e4857b01ce17ec68b80d90e3218b4a4f893310f603cc48288390a9614cc3b6885f0e6e02fa2fdc45907fd02fe05f8dc0861b01dc6eb8dc90af6039c3178d53061a323c31682dd0cae345c388845927090c366eb8d5301ce37243178815083a0b7468b40e78bf61e7c186958500ee515c0734883888a45e2431d0030f0e3f0a41dc8772af1039e4318579193e358422380e68f3f1e7c6e4482b86fe0ff46ff9409034611ccb55947a8f3f01dc18680d70af2204ca2b914310550c3618685fb8bf601da304c8a70886117c15e966322a117ee6ea807f1b2e121c46e88772b3237c2186c5fb00ee1e7c1868dd70c4e20eca868d2f10fa117408c94091b710c3603b8023061910eea7a957887c75b0431f430d80ee160c313830d1a2e0354a0193ff10f618244828dc90e32152a186c79f00ee160c22c862700ee543464786330c7e24a4495892f21ca21dc42c8dc92a1a323c3ae82c308f2035ca278a39288e04a409684191afe057407983e32292454c19d843b0c3a4be41799047061a0eba3cfc0770b7201dc3cf8883112735acae28dec91071e7c011807690c71a04784959f193d20ce78a87448f3f01dc419879f1b91218607993fc8f3f190403b80d7275224ba2d0c1610e0e19943d785a10f8a1e7a412c867000d0f8e23c843f040603cc92a875d07c60cea2fdc0770bf6209461b8dd500fe365c696885788924b1a412c85700ee17ecb618583153634ba211c4450b06189406c8719104a5264304854b121223944578422904b11144958935114e2394211c8250846524a42bc0771bae160c2fd8d17107b5d14a01482581b21c6417045fb90ae17ec61b8dd51956118490d8df08bf7215c2fd8077107a5b0a2fdc857191e18cc31380771bae160c60e88250c7e24a449590e510ee45f49e28da31afe441c7128e351c6e0cf42fd85212c46335242bc20d1049099613288558e661cac010484da32e298a425c5f7210920d63d682112aea1f82412c077104a20d461b8dd51ad201fc6558d970d02211607d89dd0bfe097241ac077106620d441ec583107716dc656483580ee5b0c419cdd71aa6288c64748319ad637b43ce8cac905b49e47b1482b9aa64454647482580ee20946ea8d6908be567c6f5482988b20fec1bf92912aba1ef43dd821c82a7054c79748278f6e059caa5482580ee255c07985b92d86372440fc0d727f91fdea6f867904951fd637187150ee11fce39c87130ed91fa61b996028f070b0c3c143e387c61e9caf6412b82561dc49ba8f150dca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24ac49a887711ca55e4a24828da336351a124d40d088e09243208b010af251246d942499242237443b95790c82160c6f485fb185d06e63e985d310aa433c8e4827683530e2c16892110bae04dc7f5823f251a3e24446822a834b17f47fb419f89d63fd20cccf470b5e41a20b7c4590c2616a43fd88310ff9056635086f681230b0c04840e988b21d2c40987272b0a20244078a6b1516403c2e98295086a4724b0b86ab0a3a5412005c00b2ab6204c09c840f1fad030640988e8816f5034427404f82f625047a140458c6e011201bc4d3237613440308fad0d763c8c9599024801700dc00585ef009d006e22f95ea8017002c00d8ddf0c8224d447280b7125621dc06040cd8aba4c22060d59916f6539c59940b797322dfc49b8b3c815b56645bd40459bbe4462020c6330c7e5cfc494929d170d00e62d488548037248401b400b806e013c2f782d10b7a18dc6ef859b1242239c22c801b1fd2002c2628fdb00723d9c03280350fa620043e790cf0ad63ff442a829523821aec7fd80790d0e136438188f512961c8a01acf671fd2116400092550bd23aa430986190b5225ec47a95ff10aa147489c8ffb0ffe3ba401a93011e91002e71a82d1001a002cb3b92552d1e24e2005c5ef001600e60eb8fc8803700dc02786370bde377c49088e70b3638d431382d10baa17342e98f670002495400584c5011e006c07985630a3a157cae388111dd21fc422d8249121a320200dc5ef098a3f6c2e980010baa3d9c71a81c70b7a3c5c020805d01d2006c05b853902fa4c2479a87ef029600e47ff879b0089023e1dd83c122823e7a022c19910ca21a4342896f0cbe1f32020ce7903be5602005d65f011e3f6c0058e7929d602741b6400b9ece3c5c02e800b038e011471e94d503c23a341b682a9008213e47fc408fa60e010c73c407183da53c2026c043009a078a027d00f0092136c01b804f00db06ac1c7404f8092136c01b863708b2013ca6c85e70c26186430d85a90b561f4c401968f100215b4aae8855276a0a543ff80c30d3a02b4177404f88b2136c01b819f009e11e492a875d0fa61f3c1f2807110aa07bc30b875501360f3c3ff8295098201b2027c037034a06a426d804f10060f9440080c500e21874a1f40718f9e1f4c42a81a50352067c22c84db276a55748c282c516320a54b0b809b09821ffc036c69d0a59013e31b8037034a06a40cf84db23d6184c30d85a90712013c03688110bb610d4b2f851d02fa01c4207959280e3597c22c80a90c8601c4b0782fd10aa0a8c14686da80e343ec14d852d25260c12036d1eb0b52186c30984590ab61d5c402829910aa4ed43ff8b190d3a1592027c61b12f60314af288052769012631b8916808309ec7e482a705360aa47468f8726e63fe4447808e807b16f426884d30d7e01943c9403782f616f406083bb2b8e1f5c000830709ce136c01e8037128100f63ab82d11e661afc26888f511f2252c8a7890f0f9a198432d87990f360a6442a8f3f1e761a7435586a90e3a3ce47948f310dce463201bc627019a03048bf830708b2136c27387d70002571c3ab8475281a59dc1dd817b05a200f42f4859d0c2616a414c88550d0e1ffc3d6869d0d561aa446680c90a3a25ec2b785210c8224ac489804900da013c01b804080db16d4794920d1e61010626d85e912f614840008041009d012613d841723c9010626d85e912f614842b7861308b21ffc3d6861b09ce000416885bd2322453c4a38641125a20dc0208048809f3e147af8f831f1647fc740404991ea1f9c35a84d11f650106036885b1cfa01048a791910e9d010642188f5011e134c0e48f64807b189c22c95c70eae11d4a069677037200f4af2851d2cbe01c40f7916305322154b0788ed060900f622c84db08ea571cb3b803d0a3e14949528e7929aa0db417386f322c60a6201ec1b10372060431b917f08b2136cae3875708ea5034b3b803d1632005c0f7853922c64ed4027856724164c7c14c885506e20f442b785210fde137c357823902de0b5c839403d8ba245fc22c84db09ce1f5c00095c705a20a0c1c387ab0fda1fbc0248159008200f20acc0272dba154c9058df91c5a38ec97c868d008e0562024c0490a36145c73c4283804e116426d84e70eae0b4414c88550d0e130412186af0fde056401ec0a1007a52920acc5bd2dba154c9058e311bf238ec70f86bf09ae0a0c4f540cd8c6e0304183845909b6571c3ab87d72cee05ec8f585e70c2616a40ac81b9053221543ff869d0d561aa4b4c852d0a4e159403e856f16320c14064885b0199159626d800b0982090c44f8e3d01420db418043078c6e17f448b40cd92823cda060c5bd128a139c26d84111f8e030418492550eba1f4c3e78fd110aa1aec7e784d10e061d0447b40c1923e05ec2088f2f1282251447480c10b7a136c7e384e71ec6019426988f512963cbc0a5921108b238a416886370c4e0c1c28e969b1dc600c42b288010fa61f3c40191cd2d1e3f4442a955d1f323f3c14a82150e061a1c34280cd0e45159607985bd09b63f1c2738f6300ca134c47c886711ea252c797814b0bd218642d485cf1022583422d856f0a4224342b281968b9f0b442ad87571f9221542bc85830cb10c1e2de84db1f8e139c7b1806509a623f442488f522723cbc78989471002173c1ca856b0a6e148428f8307052a) (ReplayFast.packedGroup 6 0x47e7658f7703923d4a01bc00b06a200da074c35108a20bd417280e90ff210fc121823f0f4500ce005803308da45ca074c2f505ca0a0c0ab4033801600cc01bc46d024d00ce01b85630ab611b4005845106a200cca4d80e90bb601a48d6946d2bce1004203848b03a6047a141c2830ff103a6005835906a200dc2ad8563006603a42f78528806700cc005846d2bcd03a623680448067002c245803706a2257c1ac855b08da11448bf880d0136104c343824100661dcc91b80e900d22494493803f2dd103a652680e8806711b4005835106b203a4209838b1d0601a4493803281d303a480141b988de0a720adc2c72a5d026e23784c880a311448e382fe806f00dc2368127001500de005809b006e11b4228846f22fe20343a8829500a259c49ed8e4923a101469e5846d22fe002c237835908a201441218241079e392408f804480a34f2c236917f001611bc1ac8451060a1a9424d93db1c920114028811f837254b204dc00b06a211b4228846f22fe20343a882952c7237f201bc435006e0b9c1628439013501460e981d100a20f3a04dc46d00160d64228849b1dee0114791811f1d3207640e9815b013500de346838b05ca0b9c163843500160d64236917f053a1a1c019c2d10b7a3bdc7ca80450066139c26d82331fea22348ca80368d2b45fc0ff468fa8161fe2346c43500160d44236845122fe37f2197c32f07e51a06971806d2b9d0e6e26d86130736585a33ac1ff026e148428f905e8cbf215418140c7840e06bc3618539018d19661c188548a5314bc294869f233d190e26d85ce8c37136c2979539073a48c22edd5f9293602ca2eac675221d174eae387d711260a6209bc4db0bce04dca6c45d1846a1a022e7c56b12f6130a2e6c4db24e1147611c851c89af15ac2b388012469056615b8159055d130e40085e8822b180c0d7811488db205c00543a1ac3a3e5c4b68fb283330664841427fa092422413f903684db09b48254283874210fa0f6c1ed111508b611a951b221d08ae9f3960483ff45049ec938704e24f94ae941b98f5210fa0cfc5830af23592074c5830af23392047c6e1052a00843a3880880e70dcc0b1839680cb1d5ca0940499b06374c3f48da6806b067c80c400b806a03a40054035a8ae002e0058035228500f6078947d0f9e0a62005c0350016011427384db1fea403c01e88f5229e08b4a5c4035806a0124005845508d901260328049006a2e7c5cb85770c8224a48728479058601940058455041a4954b3b875d166e1f3c3e98b870c662154232875504060a5413b80f300e65892024c0350016019422a863724aa1d7440987cf0fa6235442a875504ee0a5430a824100e60e5443094a4806b204c032803516d6023c4908b3708ce002c1eb8b87173e189c491942d030203cc0dc8b950afa01220dcc5ef09b653642b281379002393a024c6370b36157c024408f80ca00d45918b9f16d6189c31b800b172e15dc3208283026e24a459b90e50c66248c233917d0406060426d8b8701e61f5c2b240358016135c03285bd11aa00d427385ef1fee136c7f5808f0ab6130a047c4e70b7a3c64030822b09a500d631b84d700ca189c46a800b07ae166c1c480491fb6149c31b859b0016157c079803510021f3c0dc40358c6e166c49080650002023c7f48035030207540ff8e8d09da32222afc55f10024ae22afc0010352023e2ea808f1ecd149e6d08d9f096a367226bc0650c6e002c46a8641125224ac8728877026e132c9668d511a9e3b145fa44cb991a2f1c7628c8a871f1d5c108872905322154b1841a98ad649c489a8757042209dc3948854826f0a0c2738957026e48440d7940d2b923fdc7d085590ab6044408a94c5004e06a413d838e8507166c0d242818e6e52da021c527008614ba124c72b0e661d6414a916c80cb019400582c30c4e115492a87cf0fa621543aa829504820c14064848711ba21dcb5840658016132c124828309ae17bc1c48fe707160b442de91e70e96174c3e787d30bae40947fa82811ee21aec120806509b221347ca44d785060924aad813909ad0a0e40982498996092400582830bde377c32083d7126a157c47291988507002c26586370506011427392051fea00f447a914f045a45fc26b422d87160b4413d82351f2a08b48c6868f1fce146480c42838c6e132c124800b240a04dc141846108be2cc2141c6270506399c17180f303021594400961711fd15962f492670c2616a4108875710aa5b1a141cb3d24362c6a09bc5fd281a255c90881110bae04dc00094c5047e08443ab87510e52215401082830de60db479e93588abf117422f8b688abb47c48c1451d858e008226bc4151fad132e8078813201e002c2de804909ce136c2658feb1002130e80486bb0985132e000804909ce002c2de84db1fd61afc261c4d1045723d48a7822b071f0db47db422b87160b4413d82351f12298c116822b1fba1a1c01384ca8713130c354880685df1cccb6342d7852a2022124c00b08aa0bbc23682490b6e111c00582d7125624d443b88e52af2435c64e816528922f2c1eb8c8085af16dc22382d729ea513a183c60722790bbe177824901d10bbe2db8249088e002c177919b090a31a422e85fb18c20f5c5e042ef849216dc46e88e310ee241cabc82d79602328a124d457041a0922151c6cb0bcd0926223940d0492)) (q (ReplayFast.packedGroup 6 0x23e171942d030203cc3214049983215dc6104043a8ae002c0d2847b0ade2354024947d011e37345cf85711b8a043426d8207007a17342b385d71c8214e402186c2811f45fc078947d11aa11ec2b7857d0aee36f45cb810d040e1d442e685d7212a45dc24b404991aa11ec2b782451b9a2e7c2b88dc5021a023c26d8207291206042eb8dd3009206a4b81844d1a35091646a847b0ade15f42bb8dbd172e043404784db040e52240c085d71b3e371c3f497031af611340d48d12834b30642bb94571841060e26d813f12f60a4c2f44063a2fe18dc031416f896a0c5209bc4b9096e1dfa060c935015f239405e40878e961b84409880928261f3c14a81250181002eb61800a808330648be8d9e8017002c04380330082318c5b58cf30c664ffa020c00b010e00cc02095c72ab61cdc1b580af026e2e5c87a855b1f6904de31986250c7e1d944978b59173e20e409b40af9916324c629871920b9021e00580871a9e2fd46318a73023a354431986250c7e24ac43b892921ca263c72880dd0832243410081830025021e0058087015e119cae387d722fe18dcb57890d05c603cc0c0839b0c860692057d5c70e6e556c8bf8bc71916324c3128641125624bc43b8839065e04dc6298353191a0d444c783fb019216e2043c637010e204c03140878016021c093816f1b9a369c0578c2082df18cc0b782450e6e1904494892f21ca20e48be8d09026e367a057c185015d091631984670c8224a449790e51072080c8be80f31a12367c09f871910be36720b7c63308ce30645f2862529321c64486892f01e620e409b87710e6e04fc3728c16827f162cab441279916324c16e8c52810f002c04385ff0c4a306464588811b3d021e0b786330c7e24a487280871b4e45f4610408782de119c319863f125243941008181125e20e44958877121a03cc31b8087024e45f43a892d11ade0e841cd8565240a3fda093c73701e630340938751027e20041d088e8827f1cdc0c0800107360f04122408782de119c319863f125243941008181125a20dc4978901125621dc48680f306ca45f49688d6f027e499c26684db22823674b0e86e506a613fc0438cc8827f1f4c3e788551b42263c064973b03fe332420a961d09be04fc7e44365981a11b41b28c032b32306a236c1810002499c1e091412c3a3e641a9841486cb1f043e987cf10aa1f9436e86e52a4257cc60b858b0abd05be5e38c930c8224ac43b836502de0d421cdc58b0aae505a0b7c7570ea22f1c108839b07421ca442a973b02de32321d0c8012c720a521b2c92b10ee2f1c1a8892d106e24ac43b845906ca20244088433086a0e6c1a98235221e437c06487ed2bb607ca1cdcc7f03fe1054aa48c4086cb1f043e987cf0fca1f8442a86e50f5a3224b63858b27550d469688c70865f324c88e8c40848b051c7fe92b11f3d08c6312822f8c4630a205bc0df16b100de05b940d004d002e005945706fa50344ab8037004e4aa2005c47b28fe002a060c0c102f3115c3de87f882df03244c741378e321db2093c3530ede1b9c5eb41018dca12d428040c582421fe2047c4db0b16135a038c79d0bc901a62c5960c80c3479c3e7808e8083010401380330e96479ca0987cf00c1018e8f387cf0e96504c9ce842b024a023c3fc89750f7a16244a14061909e0e2c80185890e9640943af8fc310c60d943c6849f203e09ec80c80210e061acc344823d0e7a3e544a9914f045e08c477b802d2c8a581474c404180660dac0138fc2806f0dac7da4027902605bc013803725ae597cb4d80f309b6139c09385bd02f2189c020856f0ab601847d98f2d1ec23ef47db814b0d7624ec29081c91d090186486903522e101060b78027006e4b5c01986272cbe5a6c0bc953d09b6049c2de8fb5008201a406288012566179c28d852500c50106a038e851e5a3d842ed81c90aee2c9201bc02702de136c2738127006603b412280410a4204dc1cd95f52c2a09ec2d58071006e154c1d040418ade136c27385bd07b2189c7d98f111dc23a1403084d3017223dc47e88531092040492c804104f6060420a8674848b00cc197816f09b6049c2e7856b24e2135c2eb8757042200041a893fa804f204c01340639f2e3ecc7dc8f611dc23ec40319280804f255c197816f024e00cc23d95c901da484408a823b004e156ca6285d71f6d009e08a80272422136c2738245073a11b4050803f0917586c37c446da80e11b413d8762848b115c0f584db0086175ca62832d0ac20844a72920b05321fc412284c10d5d08ee01384db09ce105413d80a104760acc23694070a3e3eda236cf971f66488474243518ea2492413b416f902605ba197c411024e3eba0b7cddf0c6e166c7da81278066204c1b54033801600cc236936c81d3571c3eb832e808b0d4459e4037a282122c2f1403380163b34005846d08de203c04d880d0f9e1f4c2b180370d2a049c01986b5008a17bc9ed845109364ebc42a816f01d21fe4a6c923703a63a0a35ac4511d422d345a387e92c722d12354c4691565158e2368037001611bc2b193d08d1b05ec7a1465f8dce1f721d4ce9f07521fe22b1d17f0ac6203a2edcb2d17265bb45a14563882658e404d44df89be5be43649328899307fc97195c70da654ec261448ba2825a821a8d59916650a76b3f92850cbd0a0e36688548067002c236936d0065) (q (ReplayFast.packedGroup 6 0x2f522b0c32717c62f843f48be88aa7002c2b885770ac6309a2a5d49f17dd14060b4815f0025104e4958877293e2c742db8be4874b10144e44281874a002c14084130a9656142bc80330c4a18dc2a980d90ac21c642804561ad86324a2a9d6c318a5152e20983a50066152a209c281074a002c2098b372b0a2d0c299c5772d85104e0199481168615dc320892b10ee581a140c3a50066189400586330a6615e431f892921ca45f42a9855b0826158431286330af218fc497883910b224ac4818637050115862bc96772d8634222a9c3a5006614cc2a5c81701da26ea209c6250c6615e431f9677082514ce1d280330c4a002c2a585770a66158401986250dbe5bb42a945338aee18cc0198625290214cc31e454b8c66189431f892921ca45f41d280330016152cb3b85528ac318cc5b28561173d154e3198b8708c2154a2a5c6330c4a18fc49490e522fa00cc00594810a660c9c01995bd16ad14ceade84128503036438c854b02521db429982808acb11c48da456188c2220a2a9cb5711062e1a27fc6fd10810e962ad84ff0626154c2b08565074a21dc46e85051926434c64343a58a0a0e922b2c92b126a21dc47284872d15158631286330ac218f22b1c75d027d15863198929125624d4872887711ca45f4a7396d6849311e41a095531c4a11e41a082c304924b5486f80e5048223ea2afc6250c79156eac2800a8aa759dc00545258aee1c649ba413f821e04fa209c9291256439443b917d082513fe35c800a86274e6c00541a5821e003a09ac3f90525041e2378603035e4a840f58453102e12fc9e889d3101a0cb43e787d3087e0f94a8c804906d1026e22680df0e3215dc04788ad2759023e312890711b24eda031c5770af22dda027c453249d002e00596ad026a013c019800b19ee2dbc27f819f011d002e031804f006604d40058b2517ce13fc6178583011f5d14853400b826a013c01984ff0016041c04d82bd08fa429ca00808f10f221dc3038711122a24ac32085831bd2059489f96ef0f5a51da04dcd270b06274c40b86110e6e026c680905d0e2205e2083c1a5057a113408395bd13a6205c43a887910ee2e2c39b8bab013622c448a892b08c60c4c0b286870c7a190477c825123621932083c1a514b62eaa027c04f2d5a04d40059571009e319c5fc96ed2b7a351a027c04f00c7188414f800a809f002cab884ff026a18dc0278ca31796205c14f95bd13a6026c3098c810e6e32743f48c752c7205e462a871124921a9422697031df241740c0807d0ade12dcb6e94d8809f002c09a804f09fe18dcb4e818108a6205c14f89d300c6184c01b85fd0bc6155c861404f801604d427f85252dda013c2b7857d2b7a041c6d4404f801618dc027881727311496b7695bd1b6514269688d388a0319049fe892b20ba03cc48187370a9614cc1ca44ff8a1a002a26fc58b2ba1135e78c891d201113463ab953a8827527c6874243823621541818301058e2c641218020874b527c62e40638b16136c2338063285a03cc9384135801618dc40b9399001656f431284d10a1a013c2b785770af2176c083d5bd102e45cc14f85cd013611bc30b8453020e042412a832d097e04c409a835d27a2104c0bc905521460e94b5c4255902e0952027c00b0a1a205c8b9846f08a6135c01980ed20064f4424e855b06d20a9ca8e8067009d135e2c5900289a7205c42a8a9089a3002c40b846f101a532c80744c98aee15e459644b7994615f464a44af89921a5224bc33f0f0502c62c480b0833b11940ce423b8c6208ea030c81300c1026e04d917280e7112c039446d8c321a5a220c45527450c8623483208543204c15043e187c245521d0c4590f3d02d601980b4873714244bf436588e24fe2149c33f11e5091623d89868477188c57041a988c24f72047c44d2555021e4ef94c48087189c31d400b810e002a013c6231105002e00580430352009c047811504760a4c651423b8afa517464a408f804e002c1be8dde806f308c2be8c2e804f021c26d84e70352002c2de803700660dac7e18fb3004e0eec3eb95c71f821d4435f84d111ea23e44a5890f0f9a198432d87990f3608747df869d0d463ee47dd87670e3500de01b82450352010c005856f0c4e023c08ac45f08c2319a047c08f2436327201bd45708f60df4019836b006e255c076940d022a009cae4823b1fad09160d48043048a2f2c5fc832f88be0a4e31984b0848b515c0d4800b185e160c1be8b248353021c1228625001615dc2b88043052606a464d8633095d06a61228625001615dc2bc8043035200cc5a18b65088a47820d4c043001615dc12281a90527117c2308c6e835306a402182450c4a002c2bb856f011e486c6544245a8ae002c2bb857900860df40198b772ae62d920d4c00b0ade010c2b885790aee18940d48087165a2f4c6138bff08be023e319808f22f250b422080f30b9a018a0d4d457001615dc2bc837d165906960198b5c8093204c37084570092048430987f90e5a049414a95128307117c2584063a85a0b8c07981810305012622b81210ff5010e00580490086353c2bb8d568093204c03140438086002c0d2917f009206a46498da70c6645f40c2888510de072c0b28dd2835301242bb8c8b1b3e5abcb7641a58ade06946498dcd08ce15c4312808f1b8906962b7857d0aee322c6de84672d5e) (ReplayFast.packedGroup 6 0x1064a27407580ea002c0dc849906a218942564499837201d4312800b093212b6318863d125224ac43b8913293e14b468a4499991e345c24bc6330aa5122e22781bf09560dfc1fc81352c8d1146a4f8c5886a30df403b41cd821e0732198d63b1499098e38c9352845f11ecb0f921112ae07ac22989d327a20cb43f541cd868e098c19c41b98016056e40b8538826b0d7424c4075826a01d419886250016056c01d8631291624a449588771226178a0adc451037211ec22a86250016056c1a083532b92105411786310c7a24a449684ad118621bc41b8189039a32ec231948d0a0a072a0e6c353039a01f43b1422f9bae33542bb85890c81056e0dc847b03d6002c0ad82c3021608bc104415b801611440dc847b08aa1894ae484970c6218f4496886f06a208d42af81cd039601f40ae861f073a16ac0ad812109164d6a2d5c47b073a531444b867929be2adc1db455f83024e821a8c6250c6218f4496883710de24a44618415095a06241a88cbb08c6549ca468505a69a05743d6874886a307340e5807d02ba0d42256cda70bb6332224bcdd70aee1904496886f021a08240c081cb02ca373a245c659076d1146a2b81b887a7204c54586e128fa03c436781208373002c9cd81b8872b061c7b141b98c4a06e42d58625072a15dc6eb41b9837e18941e981b90312204c7b843d38c4a368cb768c8e85270a4c20284968663002c15f833103d611bc22a8637102e274ca3e86cf02fe5bbc2dd85f705d242121a8d05f073a122a198c077037e0d440c3833086a32cd40c48331902e3dc215fc00b0abd01d609a800b07a601d20dccd43006e31fa03ac625057e14140dc8631058611e41a0863d125621dc22896ed06a207ac0858209066201d493693b4857f00ec2568b7a837314140dc86250c6218f4495887708a20624496883710de0afcae4847b0822073403e93c51b0615dc3e585890fca330436e8353056d06e631286310c7a24ac43b8451125a20dc40981b9151511469e28d6e87a7002c31b82550b9904d6312800b07a60dfc22881351bfe173c01d8b3729164e94495841910ee39445cc45cfa20e0d0471244d38b160e22228c45107a6002c2e784d28bc714b45cc45cf8c4a18c431e892b122621dc494837f08aa11d474a85cf03d65574134852d1ba6334c2edc5770b1109a61bf847507f609a22e7c6250b5718c431e892b122621dc494852d191a00dc6a841ad846a11540a882c508ea0dfc0f5955d048208fc0b881ad298a235c10444d39d2a375c2bb84d284d34a4409087d504d24582269c6410c6e553423a83fb0b123352228ca5f07a7134c312800b07a616ac318863d125621dc2ed86250c6218f449588771252439400780f302164dbc1a843d389a6114419f8e25127244ac1e992548b574e6c03b455f8c6e0d5c2a344d38c4a002c269855f0c6218f449588770b56173c2edd2d116f5173e31b85cd902e05ec4a085f71ead16ae26986250c6218f4494892b2ae2244c43b85ab1afa14b62cf8e51131e059429645ab8c4a18c4a4a455f80ee55c4282cd7f0c2215dc1508dd689a7189428284d3057f18c431e892d10de24ac43b8351006e0afc0b18d3489a71894318863d125a20dc26945058b56157c3198c8f0a1a141465645ab8c4a24ac4968877106e16ac269c475102e05dc406866b0cce1f0426945aba5a235fa2c4c92d106e24bc41c86e7223a568c3f245638d9e16ea2adc2c90ac9154ea4f88771256157a2a5c427072514f6a4f8b588a7318dc58441b5831206d2296c5b3083e14f2260c07701d602d43ba4395991e29846d143138d0a2142116c235045a3d341da422fab9607020dcc7ad2919025e085875b273d01562fa900e8083042404b403788ce4e92005c1b9008208bc0dc854b0082306401b803317ce1114592800b0c6e156c61785832dfa015201bc1b9008208bc020855b006e06e42a58c190016111cb7e8bcb021652246078207ac6a434a020c1b90082081c005945d041a189c0198b3b18aa21f422e96771901081e2a58041006606e40058b971a26189c8538877125608341ca8c8a81434b446bd40878afa36f2020c00b0372152c020810b0142081c24388e3120e042c3ae80870ade1902103c477040e0604689844d2e06371a050c00b014201062ad800b0372152cb3b83130082322c640844708ba5b840d7c563096d01062a581b90c6601043138394808324a449a90e511ca0104b2d81ae872b18cc31e405580aa2f2a01bc1b90016158c01b41b5810207320d7cc5522fa342a063d2d118e9028623b810b040e06d40d7948905860d0408d80c708b245343604055a91e59dc92a875d0232021c1ca81af036a177c2eb85dd0b3614dc29c8017052a028402a833925420dba050c4c101421bcc29641b9801608340dc428188ba486a0dcc2810372152c5e3800b0aa600cc58d8bbf084656145e945538502156c0dc8bd30a962f1c005939b177e1114b3b92550eba04fc5e287c1179211741f64097812e051a209c0a7082d06e6140855b0372132401986330c4a18fc209854bacb2002a0dcc2810ab606e42a983130a95159e09096488ac345b49c483348a971894319863f125621dc2a583271e122f920dcc00b0696154c3198625062618fc495892f102e56f44e98a2710ee20e439b87530a9606e42b0840502f21c443b486e7064e)))) (q (q (ReplayFast.packedGroup 6 0x1c4c1608704817f034406e844705a2047431a819d1b762ab424288db11ba238446f90e510ee228c41c883729760804ab280ff0006210444680bf199a1b9c3f38a49051102fe13d8353014618d406880dd0192111c08e848511b6237447090e510ee240441c94b129760804ab28aad01e6000c0a288410ade162c9ae80bf1b5519ae06f8d188cc334b40ce8d0c8cb7383c241845f18d91966134837f058e3952167c39d059e1be205fc6e5017e217a1c8c59f07cd0c2e223845f090a237443b86572b62111c22f848511b6439431a8201031a52ec07f88dd10ee559446f883711c220e4451839108be121446f883711c2228c46d8a9d198a364c00187070dce22343f392190f5e1ecc52487c7050a1994187830b0a6a1c4c382439182da2c0c67380030dce21043f3839105130a24142808b061e15cc88e46579be256646cb464d9b020aec22b85648c8718b431d8d1919f6111cae196b08c77187c6aa84a91ad9187e16e95731bb1184606f8d1918b634b422395908beb18bc1ea85f5069d150645f937b268d08fe11f8016848b466c46d88b1118609121d1c913117d014e02985eb0c2618541d186548a13237405e441388ae0982117c107045d070625a8f9a803307048f480188383006428681c0851b117c1b989fb017907060e0958500310706616801903822cac03f8c09183e110c5fe845f082611fa0e0d585038104ce4098132838307041508bec83832ff4ab98c1e80330a3400c81c105d62caa0e0c28d003230b461d81c104aa2fb20e0c8170381105e2dc8f4d0ba1065e412819680330a346168019165601fc6048c1f090e104e46e8877147100661be828d185a00645e88c1f04362fb42099639181259ac34644139f860d4c7eb81770829086e23087e280330a3460f8bd108c230ec616862d088e1f8c5f6848511ba238443b88392d62032420987110a86151400c858b00f23ed41a98bdd0dce44747e48ff90e6e105434f88eb0766086a00cc28d187630b45e884610c5a5ac406487e317da3094372801918125cec37f83891fbd0066146801888270a3460f8c3b185a11843168447090a237443b96b111c220e43f18bed10be30942c584130a823ed49ba835317b9104e1468c2d1876307c23087e317da111c24288dd10ee559431696b10192238441c885f184a162c209815d08b2105cb9d8fe117ba4c5c3738fcf060a1dac8088415086a0b1c39b869f02e2204220bc4590fda1ccc20b850905ea0dfc1db44178b1605248db8fb0882730242098353082e3f3c3f682f51fa60e447c044138292104c7d7428d81560a322fac55524150a3614685f518422fbc617854f2ae62ffa2fac54f0bea30645fa82dd17c917d62a785f517ce205425e8b2506d603b4b2645f58a9e12a45ef95c5097a2c722edc62d2d6114e6294960c89131dac2a1911c87b7250479742cf88b21ccc34e87fe851b205405d83db109e116431788150ffa0bd43fd93ed2716493439583ff05a204843dd828d097a0b3c1b643cb8c5a195a167c27b0cc63eb47ca918d112a211c7eb82a9054e406474c805926250a361e586d71011070616e914317f906d606b945f091228e2086d47d059e1f62050c53925a100de0e08037021a002c05081b900ea176c9088891119211ecb0f90a512ae004401d863108ae522c496893510de20dc47290d3172e50040da8d1319a208d441a83b68383028423d81b900ea176cb0f9211001600ec31881eb006e04346cf8b8b088e522ca0089351a1623940e0828c8bc7180441f45db86fa0282284c2f506a62292050c1b90a1100de05080368b9b11742584589833e2dba246c44324321f843b3821682f311d4408932307ed043603a800b0b9a176c31385e30c62522c4e8892b10ee05440868d1314b6371a086c15102f23734496883710de0dfc22b81eb08ea06b44148cd10dce16243f385830f5a2e5c086848d076d05e640986e101e251f43a381258fa205c409281788bc705446e485fb1bc9054622b8151102e274c1fc947d0e1a1f540b8812102f21a9ca8d45db8b9a028603a800b0372189c2ed863129c624ac43b89d10141176e3138dc91b1627749e2816308be21e46b0886f11a5173601b8a5f0a1301d400580c7291624a449590e510ee1424b67964319391426a45892b10ee189c64593a5083239446e3403780ea002c3138037018e538c494892b21ca21dc96885cc818f3724a2e8c9e806f189c03a800b102e176ca71892b10ee031c01b91430a11176e64f8633292e362a2e6cd7b2d9e031a28ec7d10faa14722d5c5831675157e23287cb2029154e45891dc8a73058ca7d4133a8fa0d6c3988a8b07a61e843df869d0d561e5c180813312ad1306a4f8d10859f03c43a1956328fa11ec0f587a10f4e2a2c21f82cf299a1302299c4111ec514b61128edc8a0b11142bb96fc88a311d4414407580ea14140058451095b5b04a45445188a2515c25694f5293d098e2bb8263064d12b62998d2e88a351742288c5910ee55cc495864118d615dcac284ac8a0b01d400585050c4a531a282c53308fa00ec9cd84cb1ad6117c90d8df28997204c29c44ada8ba32b203ac4ad00ea15e44ab80f3103d13064648208895b01d40dc86250af2047424c84ad0c6218ec4958877099512b631280750af2047424c86310c7624ac43b83512749126600584c086a3) (ReplayFast.packedGroup 6 0x37542c584db03561f5c23685392bfe090a082cd81034a11646ec8105021204fc6e84143858e565209fcd8119ae3764373845902da1edc09f8143281605dc8b38f5882ef335c23a888703a20eb40ee81d904ea0c1421c83f7246e3a720a1cf5d03ba432209fd09d212e502c8b3410988ea0d4c459830306021474408410588ea11643958733044205dc10e88110fda0dec8b188b30ee60ba46e88cd70f6e421a077c1431bb23464082866b2686324438c875d01de335c37381091baa04fc6e18dd110be12ec0ba41099b4a04246e840ef8eba043c23c8d19068e183c1f69415066e15bc2c580ef087210bc6e183bf1b024cf46e8410588f2376468c87190eba49540e6967707661f5466b8dd512aa1b9c33581931b02115c1fe837f221a48747a582c902425aa4aab81051e09064e2df88a9122a22fc6e8415986fa32420a1cd190c3e3552080c5391ba9025e9cf890b08ee042c0cd81a1012e046c1f6408b8202022c9cd814306fa32ba0a1c019028636ec0ac86791bee019435c8df482b336ec6b6845f088e18b40ce94492dbe37dc46e80c910ee22ecab2815d1bea1b0c6cd81910a5233b40ff8de3071209440e041439ada117c223814307ae37d4acb8d9a828735b422f862d1bee18d40ac81932dbe3ebc12e80c901e6050c0a086ff2e3e45920c9c635088e18b458a811d04f6028c20196df03523a1c06e80d1032606340b941599ada117c2238353090a237443b83872aca59bc6cd408b82024e6c04541098f96475448c8970817f0d4c20740418d9a01048ab408b86fa0064113815929f2111c0458d490cea34fca248d6914a2237406488771ace55940ae85d50a520e246ad86ff2e3e1962045c019044e056404580be80f7042403d40bf86fa321463d824d1892111c8cd88e10dce237c41b883911ba21dca7c8a512aca03240ae87e50f961a24655408b86fa0064113815929f2111c08e848511ba238443b88390bb6559406480bf02ba136429a808b0d1307fc34485298b1602942f784db0a7214a43e986a28d130e2437f971f0d123f7c7d182510a8a217c6d545398b1602942f784db246a14e2344cce707121bfcb8f8cdb0cb312d47ef408b8192238441c88a308b20b446748b0d1b6e1b9c0458251053a1f04142873704461b044044535998a35d4207877689b3111c24288dd10ee236c87284d88a0758e40bb43eb8be607921c3c44708fe0e1c28188dc861711d41a98e25105105661be844702b231b469f846107fa0f5c6b485350cb232fc26886e729ad056622f8447090a237443b956502ba176c06880dd11c220e40ac837d05a204741c386af2cf20c2a1c3c47508b20ff41bf84d1278238a4aae87d50241056623a844706a6028c201848511ba21dc2ed956501920574459814903c220442c583eb0faa0562113c38b06fa1a2436f840f070e0df434494f9088e120446e88bb0db60df434494f9088e1b7c24088db0512237443b8a512aca566406e80d102ba59cc7cc821519ce089c34646df86fa1a241c5838706fa53e4223919b11b6237487288771176136436dcc85194e1b0e0b686c289b3028c1a9827b023a294405f8e852aca0324459814102923ef4079856f0e7607f48a2805726ba469c26c468987160df43448387088e466c470883911ba21dc22f838b06fa0b4408e8a512b320374068830b19ce571c39b829c8d13100c1a98fae870b17bc26d95390a5e14a434f83848c870e2437f84b520a5022e12886e711c2228c1438285005a20e446d88c30b26556407e808a8b7306542ccc7cb0b26230c4b8424d88b20d4c05184090d121744a5185b926d2166436680e3049a010637b858b0081184637384d10f821f94a55897889a311d48b092f709a22042080c1011a620df410d8cae87db028c1a38140820304041068101003218b42548c5b08c2043c92a87c12dbe316c23084470192050c1f68d1e83cf115c2dd410186fa040462d82dd18d9040600c8101095233ea080c461088e0b745328643090a037406888db11ba238446f90e5051221dc4808839106e559436d8d0503ce347c2b9885f0dca1fd4a7085451a52058408084fd00b61a1434988f50dda1f943e184d883cf190c064858b014a050c0a480f306ce18440fe84090bde06040f346db88c2595a0bac5732acd05ce342943a802f05cc0ba80168da74394a8146c38f6e28720a1c58b02851b064088433086a54fc1db465986a6196235fc70706f2199235dcd190cd6527c16e871910f63554482875d027e370c2b98549096a37422eac3530ba91ae63f48d9b2c721ad440487cf052a215424f46b58ea2084414c82950e51175611a84090ba91a362238d490d1a36d2357c29d19891aae16293968d471f3c38f88552bdd089e43888e111461b9c128822705091a5e2f7858b014a54e234acd0d05ba3522244c53721a10e16b0690cf052a48d2121c7d70356100c9ea83f3070a099c08d8242870f31b46b38d3f2b32444ca73429d8dce1222121c7d708ea11641a98403053a4f54133838704851a36ae1959889bf17bc26f468986a6102483146799c2a37d233acd49033a31b229ad14302ee58e469f83911acd064622c83530812105a045c18b03221a1437e8843111a022c119871510bd13fe1da87ed294d089e0af87251c32089c0c887c50f921dfa160c19109fe4d72144c5350e72)) (q (ReplayFast.packedGroup 6 0x1134a4f82dd10f6355445581cd01de335a102d6810a65074603d81d1138634620e8c01900f608140e889c31922372c6d2862d05ba11940c282d52b4235520e8c07b03a208164e18d8083a3270c6e587190cd6527c16e887b1aaa22ac0e685bf19ad042e22e8445021611fa03dc1d100f6081210dd21b1bcd085e1128c48840b17ec6f341d9a9d2076423f410b86e6058c08588dc83cf111c32d81d991ba21dcb218de6838322fc46081c080af015c0b941d188fa000a049d5990cae024c6da41c398262ff41468c08821722ec43b81f503e20e4c1cb860505b20b4c10b407b8216070c1be94f900f5042e0e1847d000607446988caf088a18ec085820903025c0c6fa41d1838612a41cc8c5a8387070c10d8d30838711f400184610952486c69441a18d5a20320aac62d13b905068ea84a1288104c60529550824b4d1c0b6956a82473854694411b83c2175c0f44041800656140018041003104161128ccc8203204c2c891e7254e49f42b586d502a9018640985910e9601844ba872d0ff1010637088131d2a01040808c6d1a9233ec0f5892112ae484423d947d01e253340c087c10d9e359c08281e71a7d041688b95f1268d04060208e950dc2204c0808457009204240828c5a821307ac4ab847b28fa03c4a668562820b012440984570dc202f446e88df114e20dc06f93f50e221fe43d681210e8e03c4642948d195504064098e950082111c0808c7b048a35d2080c8131d2a0104223810118b63434908947d03021f0488b88c511761b0c69441018c5a037c28482bd10ee229c0fc82db0c1208947308e1106c204c44ab8c4880833a54a7480410fc633ea020ce950082040402495730cc10126409804880833a54020404980ca0122080d5731a090106ab98d0d2b7621c2014c6e11026070c3ea812480070104001837d1941000e0208dcb0032000c9cd8def005236c4223944911be20dc0ce8deb1ac604046c6824d19c607fc37382511f461bfc3f287c10a7104063f48de6805306942238461090a237443b80291b1a0c2c1fe861119c500a6acc8de68007010400c80031a4a00a46d88dcb08c2524c46d88df21ca230c41b811b296237ac2308100805337bc6e5965b11be20dc0e68108800701040918d631b963494222919b11b6237487280411b6234946b182bd1b96111423086d3296237ac0018ce306ce07fc880400381fa03fc43b82bd088a118457a811d003209ec0518003051a21746c683770812379c0828e868007111430586051bf606a40fb81f50052036c0018840824701046b18def1b96349400c965b11b623740918ce306ce1b9c7dc8faf07fa36347b995a8824721dc8728475088a118457a811d003209ec0518403024636341eb8deb1bce18d431582012d6607d2091c8a7057a11142308e871c5645441b88375295203fc07e81730452036c16d411b9bde0426ad98ce2820b05cc31580db03ed04061a38479021e1d7492a8561066e1f4c3e78373059626246c68121047a1024a8d409786820b0c04b40ef92aa16fc32682e081c7043c2c58ff0812b111cacb408b8026080a03dc7e318b50106045801901de4e6c6aa837d192204146d2862d1bb204240208cd704a21b9c080840f1ba201ec04a8dd503fe14e43218dc2812b1f2c091407b9ba2335c9cd8d550f8249940918dd525a6050407280e302360f3c04a807a8283050c3e982770c260a5412087bd08b21aaca60871f2e0e07442718016824706548ea88cb0b2504066d28cd71bb21b9c6aa825103b2199c1398101209a537c37f869f0d2d01066d28459014601042048d8106e6089c1b9814306fa32440d083530602050411c80f3052a08146ea404181460d4c9cd81231b0208d4ba587bd0081048e0a18da508b20dcc091822783420d4c18188b32b71048e6d283730896028c1a9939b1aaa0df464884670f82048c12791cd04f20f140a081e1118a03240ae96f282470dcc1a9837d19220adc15786c904721bdc14a858b1baa048c0a3410981160064077939b1aaa0df464881051b4a3764399810919ae1b9c0ec822704d2090c0ff825c84d3335c6ec86e70dfe14e412ec5b91ba9090e9cd8dd919ae1b9c6aa82511f45089e6aa8cd704a249944758fa283b3369466b8dd90dce355412881d9020207fca228dd50f96426a080ccd71bb21b9c827904d0f96040437f41d9a7ca23ac82641c188965982084c733273604146ec8353014604242048235008104266d28d8106e604240d0c0c903263742020c2b900820aba0c9c44b268a1edc894410986e60d4c05187330e560df464884590282052445980f30b1608146e18dd50dca0a5440488111ba250f43f68435096a1edc0b690b11ea20bf49819090820b069408287110286042413483fd027f05dc26841099bb2069408287111ba2355487e8c9108ce36040848cd70dce04fc9a28879106e137209fc13f1ba1042622c8dd10212064c0648dd503374d149bd88be8327571c3ab8242827f360466b8dd91aaa1edc0b686e7089611d409f88110e6e0a744ac895b116222ec4898397117e109c1b88dd5035605e209fc7b70f821f5c3ef8dd5074625ca082c1a508ea116408283fd06fe04fc71f955d02ee20a4268417786fe11643ea817102420d8a09fc72b044209a426841059b0204140648dd11bb24d1443d8879120a24540ba88bf1b86) (q (ReplayFast.packedGroup 6 0x48c09ec5e10169048e23e863706d6002c2a340e58c62060a070c5830af230ba060c0c10c81015631b8054814f189cae290dd1a0101ee313844711e101c611a8455075e4a440ae87ad047501060f5847b01e251f44ab8041242101a61b98463116d0036006800903890106196942080735b6c763401598b6085c63d400386fa000c12a8014800701a403880390006071c00a83410586116423c8249037e49e403d8e1d082a5324a7282648073000c0e38071007210547eb800300e20104053407b837e20b2020c003038e01c401c841510263ebc034801508b201ec7e78041039a0384179813d076a3f243f7853f21e23f12070cee309fe1514abd4041838e05742ae80411ec653e40c2921b1b6901ee03880690006071c00a872b0fda0bd403d80e5076901065678dcb1aaa36940708dd0807300540348041007203beb1c8353046a11643fe87f928ca521c30b87bb2aba203c40686cf004100e6001801500d201c4020872b007201ec0908065038e06fc091404180e2000c02080a7992253e490d8ca6808301c400a835300d208d422c80410fda52d43dd87bd290e0bfc21e90b901de0e7405340ef84d624c2020c003038e01c400a835300d208d401c973b26b603242ae95cd1b4a53e402040a7802a0d4c03482350006071c15980a72b5900e600a835300d208d40388003038e1164395873300f600e40df855d052a1ca41db885508660e041f0839d2c2a0aca01cc003038e03bc00a872b0006071c01c4123838e03be2fb8f6881cb15747b140e181de376203dc181002a01c400181c7007249e2038c069002a173c2958069002a01c428140798c2e0684044407180f20054001806908ea038421e8829058e00a41bf81c700f60564ae387d702461ad4108861304824d6c038830101ca460a0acc003038e151a03dc475038e1ccc11087f10fda01ec00082cf0bee512a070c01508b203840a0946102b101e600181c7002a0d4c23a806906fe05649da82f705d20b940e6816f005211d41bf84592b8e1f5c09182110c260edc25788b5036246cc1c780790b161bfa0b7c1c70bee401c0b78eea839b079c6e5416f8a8a150c7ee84d31fed05660148475002a185c30e82cf1c765c7c2c5814102860c3413b41418e561ccc1108e530439048eae386b504220bba086c62d2d1101a600a825500d24e6c00a40698006048c0e38411021900e6399829500d217f4a0b85e509c200e2034c4db0bd218642d4829900d1048e0918d5502b2372c6c0800308ce112c0b1862d2bd24b446ea8879122a20dc6e8816f062a137477c8dc309661b7403e858b2965048e09180030282503463681cd194d05060018205028209ca102cd931a7e073622f921a8283000c31689dd0842117cb018d668247000c230821b08c2048c0aa8d928247118490d410d838e05ec12e964f1e5d01ee3f687d711320872030c1e503c202942f9404194a236c2001c041002a0954001404f814a50da020c2a1002b013c020801500c2071c014804902123434696812318b501060278d2500c2005400c807b0082346203dc8210cfd013e00a804f00f504264098029021901ee08481c700c209340a0801500f6043622b80f100921d1c0864109849a050403080150032115c3709563124204220a0c1cd00f636946488061002a01246ea8dd10282076607981018e9604020e6c1cd038e0104650807b040a010403080150092379c70a8dea839b018400a801900f60764ac281cc83b353e422283090fc607620e6cc6d1a9201246b48e151acd070e34c89650f710186030804f0029018603081c3038e34640208d2480c300540278060812741249f2908a80c301ec0308d811aea11743f18d8c80c301ec0e18061012637446d28373038224846ea4093838601840e3801510262484ab180f112ae1cdc07980411bce358c11c8dea80c301ec00a8269039a204c24388dd273a21dc2158061012509ce6f383911bd508166d280411b61070e00a804f00f600540e1945708222fb468281631a1a316c0c28204838701ec0e18d81181235d41408d928387070c03d82699b4a0dcc6e881930cd6372a0e1c07b082238ac00a81c304bb05ec0b18f2e838756140e1424d902600520e8c16303960744050407b9d2a005600a8d3100f63764226846f102e09349ed8df5187655c46579703030a061c6dd95bd1bed093600a807b13863762122c89d0f71090e0b687b726fa22fa11ec44d27ad08e645f81c1122210842a942278a2a255a0e8c5e310d500561be8227002a59540e842298f6e05b4acc91332799089e00a89c303a3071c00141cd990a1fa4653401580f6074400a8d1918b62fb440b846f1a5205940e68d0d08ca061440687c12c21073640b8bed18b60fe4ade85f71a5a122c0c38f74802b073440b801519420b748a18c6c802b073400a8019102e450c226822705ba1a549bc8d66844f36c49bc8de6839b005403d8c911b9601ec6d28465183e527c43a90e50d7652146ea40ef8c5206142329269039603bc303886b10da1f143e490e50512244c0fe85b301fa03fc417813681df18a40c2846524d2072c303886b10da21cc87288c30512244c4bc81fd078e0f242d9940f01fa03fc1bb8259026d00560e8845706fe03bc1fc88172b7a04d4513848b069659ec52c92ad002a0024b5140ef80f6372c38c807b0cd6) (ReplayFast.packedGroup 6 0x39e313863301ce0f8c5cf8b59064e2e5a073c6270ec902be01980af006604b45a18fb70afa039a096c58319263174654862321b902be096813f0c82008c49a80af18b904fe41e8c52825b2cdc0608b2e8223152438a86ec81df03bc0968255022104b603881b0822301c467780711a7601c40088c5f0c6644f44958877293e34e2077c0710022317c0888b6701de33bc05a812d1a6a189ca718929125e439441c94b11a6611a4200807116ce205c33d872f1a82067c65c86e70ede1cdc4e9412d80e22d9c00885b718bd03be038801118be18cca018877125644f469d406380c61622038c1112caa01c204ec44f102e11bc03c832106fe101c5138a592cf61f54133828b255e0ec400b82cd024101c60388011013a03bc31984a31aa604b449493211aa104b687294b10052350a077cc6318d618c4077863d126a239401490d318c103be3118c68813b0124038c011013a04b431981bb28ba01c2053c17725ed01c608884570c6600446a98627291624a449590e5122652c46a1837f07fa11d46a8859f01de353c2bb80711976029c0ba89552aba04fa053cd531aa2167c37580a682eb21dc2a2853b03ee107c46840ef8c6603ba0a8c1950abd04b663184ad18d502760888011013a0542077cd4f064e33ca04ec1112d5a0f5c319863d126a239404e8d5721a6352a04ec6332d5a18f449a88e5090e0272051c409014606441a9822d272a528c07787bb0505027608881c707ae027431996ad0c7a24bc41c89011aa2350c6a784650aee0c9ca1682e319e603cc0c084df1a9a03d637284b509fa1334372885f0ede1c4439b81432c2e499c3e98276813b18ccb56863d126a2394019809d08ca50b4171805d031603d46ab949319f903d649a88e5090e24bc41c88591256240c4538a731aa22dac6798d4f11aa036407a871902ea0b7c0969375005a1d120ddc4a31aad05466318c6f18ce15dc320893511ca434c1eb8c60822304440a841b18022317ca2e8d34813b02746a14111822214340088111006e2f043198bff00162fe45fd949912524394a588a5f17e506b623788170359044600881b10222002c01b8bfb17822fe4230862505c606540148bf28363002c088803717f62ffc5fc81238c6255da053cc631aa2354c3198623227a4984ad3409dacb633c2021cee71fd500461be809d014e00440218d35293634f431394e3125a20dc091878b197243f47668d331a821f2c9c6418f8c4e500c43b892b29c5048e053809d0022010c1138d34808759545b58d4f01ae15e43128123016a18c402189291256246443b81f302ba032c6a187cb27fa03cc104818128663542091ccf30246515c6ab412382462daa008c0a7013a0044ab8811080230274008815197e201d469c411197ea01d46a740d3981601d46c7409d86fa027405380d302a200cc0c78b7b00ee1e2c5a290fd24223b345bc818102222e120c7c15101a6027405380b528ae063c3c590fd12ae03cc31381b10b06205cac641b19aee331c3e581b115c5063e3188d830b06189c31f8929125624bc461891910ee216441c8d7b0fe6035c3fa9447289e04a4096802b0832106c07980f7041250240c08d6f0f96085a0a8c0d3013a029c0a8822716f50546069809d014e515c1138cff1b06048e313858323b624ca069c09d0246034c04e80a7016a18c4019847b03d618dc01b8c030c4e143460585830c7e24bc42c8c0501ae517c0798817041217dca3e884b07ca0bdc78140d3813a034c091c037163d034e04e80a7006e300c5f0940310f614344558c0b047a301204ec47b28fe0544b2a81bb014e0544a2b809c819711541fe8122813b248423d81eb0c4e032c5cf80d3037a0272069c03b0c6218e42bb8b96813b248401d80cb170e1f2cae48b990b3e18c423d8929125a246441b89570b8e03cc12f8181013a102410d8b48813b02741b681c4819711ec0f581bd124200ec31394e3125211ecae4895701e6032c20488d5103e367c0f38cd08197097c079862729c624b441b8929043a160c07989190c62071c31b88af27fa01f406980cb01ae07a42f98dc71b3e2aec273859f0f96079c419818f0b8d087648c8da71ba61f2c0f3943319b2060404e41bd905220aa04ec4410a2206f43d6809d27e243b210dc25108c624a445888c32a85079e3e581b0837705441138151014e515c87e89210c4e0dac01d847b2b92086c5c38b9f12ae48440dd80f303025a4408881e6843718c4a00863d1a12346c68a89290f96160c48c91090302082407993fd040f035c68941e796920814659415186fa0042088c6e70b3100460f3820702a2255c088847b242200cc22781eb11220ef400893d1102e274c10883a9076d085e2e383cd0b4e16943844207845e079a102c58315dd06b622781ad0939079e053945712ae03cc01b8b231832038440f41cd8c6e151a0e2cb872a462d220d8c8c31162259c33982f0835b4efc1b441a18e224172053c37d014d04f62bb8206824706b4957410988f65224ae3868b0fae06dc45a83fb12bd029e05381090c4e048ca6380b482472d4ca2b8b7709522dba084c0a702de515c54d802319f9029e053810908be189c223848511c6241ca7180b516aa55cc5be40a78212117c09e80a68213048c084416f88fa00cc256803a82b3189c4e8412388fa117c2588631124200ea084c45f0212))))) (q (q (q (ReplayFast.packedGroup 6 0x80208bc63303b60034871811682470dfc1b2812323ad046eb2a80c6801b046c0069659018e069c0ef819f1f6d069e7d7819f80920dba08dc0c7001a115c08d820d2cb2067c01d411b86fe0ff408d413f802650b208dc0172c6d019e06b80d518a90036063800d080e069c313813f0c6618f44958877022e031c0068407034e189c09f83fd0c6640bc232942d01e603b403383d9023639e20d3d45d027f031c0d3800d080e08340d98487166e04fcac288d48367083446e88e310ee241c32080490ade0dbc07694072c0d069e006820d018e101c01d83fd033f18c40cf81a70c4e18f449490e5296240ba0d3c6310945067e313863d126a23942438c5328022cda08dc78f06dd044e0ca81a8802f0dfc9d38151002d0036063820d033e56149e8836f08f2115c3ae9255001a044c19a8337247e1b5c21c82cb2c2e159a006c47903c2046c8ac800d29be06cca61419fab0a031c1bf93a708ae054400b82fb0f764f441bf80c7274e054400b820b08e20dbc71285651e9609bc3ea928482a307bc2ad41418c464c842cf9262822f14f45cb40f58f1e1e1c3fc40c781ea031c1c5939b004d031e1c5802701ea0b0c06391070c2e18743ae925502821c3c3ea8276818f0e2c01384791dae00dc07a80b5038a0544318862729c624a449a90e511ca031c0cf94b1022e2c8403d8c14833f434c5e2415181ea0e2c149802681eb03d41c59585004d048e0c0864681eb054410e81ff0c6200dc313800b01ea07141c580270c6e17dc31e8e37125621dc10d819f07f6048a0cfc37f08ae0c7c2b283192cf63c043de81a682a3002c0e641238c6200dc0a88be517de048c5f3415182a2121c22288e323c2241c31181ba82a300dc60c8bd7184252642bb87190b0903d610e81c5006e03d41178151033d08be5e58bc702462f4a0cfc19f022f11842328c0c81eb00dc005811701ea4ecc618421d902e0e2c8a1802684372f2ca4f8bbe842f0dfc2388457243a159419582908413560c49541ff806e002c0c88c3901ea12a45f541f397b2527c5ea41e7889a189c0fa41a788ae069a070c4c901c22c920d9c439070606cc19941d9889e0e920e2c38b041a009a0a8c6010c4a0544607415ba9620654872892929c618042af402780ea16f40ad8026837b113c354402780ea009c2de84ca818f2f1ca588c0c804f00440778075004e00dc0728627178e308423386370b7a522c1718929125a06040de85f7116220dc1bf84751c6e4ed441482bb17ae56740bc4027802201d40778027038a031c1b385bd0c6e17dc1fd8fca837b18c40de41c58b7a06fc31b86310bee3da40c381bd832a060c6064027802201d407786310c4e009c31e892b126a21dc472848718a6296c64641bb806e30d4a4c8c28833f18c431e82e3126a06544728c0d2cb62f8a063c5bd0399009e5e38bbf179a117c0134075818e1434063818b033e02d41ab91f3016a0d5c227819100ea11bc9e8881700f245cc1fc8405075258e48cf938704fe2f6a0cfc0ef018e062c0cf965500ea30e416e8bea833f031cb2a81910317031cb2a800a818f062c01d808701de0044063819f0376189408080f31ccd06ee01d9573054231620d8d57305422faa0cfc18b01de021c0088c8f08ce18cc01d877d125243940ec8202818f062c00880c6832300dc615418b8092021a093c0371871045e01b8bce818b18fca4c85aa815f115c24f80c4814718cc08b8b9e810f03bc0578127010e0cbc31384670c6650b407986270c7a24bc41c892b10ee375c31b8dcf1b9215dc1938d1701ea028c66a86e726ea4474388873703161bfc2f98dc1071212d4855418b8b1644d40b5d63324fa09da07ac0371839039e079818109bd021e093945d024e03bc05780870c4e119c31982e3285a18f40c080f3125621dc0058dcd09be527c6e98dc51a3612d41c48dc507ae028c6d381ff0dfe336412886e920a5021e09380af010e03ba06ec0dd02d607ca043c00b0c4e119ca1680f305c6060426f80870c6618f44968837125e20e448088a3125621dc49480fd00ba039c6e38dbf064e0f5c3728d150ede028c18781ff0dfe3e8a043c577010d039e1eb818109be21dca7080e701460e240ff86ff03220a2407a8ab5199e367437382510316503c09b9052832353846de8d9f19a21b940c58251223a503c14290530e721d82073d4e110ee06040c886e50ee21dbc38887370e72039c25a84fd099a585c72792672d8e12243de829481cf21dc55d8d9f1a26062c22696d901b61c5c07381f4832313046de4127802203bc0938cad191e111c22f848511c6241c320812d8aee327a093c01101de02bc005812708be04b40c88ca31952188c1eb8c8721a65b7c46e88e3019221dc48380a321ae19040ae85710a52326a0c8c12d08be002c3c2844715fa12140ae88dd11c621dc48380a32d62190406485770a5212da096c12d18ba55cc651412d8016115c243878508be236c46e88e31226241c320863d0ade15dc303860b18aa111c25b8c9d057a2bf42f780a52a72233c0ae84b3262e0dc4a8085b0824f004407780af0016281c6498c8d0c4e0f5c63f812705a2322c2bb8641125224ac497892d051221dc4518839106e028c62086e704a2503c14282870fea538434c802d111a08ca073c6bf0b4102be00880ef093200ec019836b015e039c6ef85ef1f6d) (ReplayFast.packedGroup 6 0x18cc07984610406439446d810f013e57ac87289290c66003489e8d02813f118405e95eb01dd007e033811b021e027c00f811b0201007e033801f021e046c04f881302fe319c9ce845b0fc505fe08d95730246327204fc00d189e31d4ab980ee803f019c08d800d02fe043c04f811b00ce00340bf810f0326237443b801e8203048c62b409f989a117c0d740678236003408081a70c4e019c6298b591a2633fc31985790261019e08d8101034e063c076800d00ce18cc0d680d527fe3b4c2bf85792a1235ec054809f19a2091c29641ad81da2e5c06f81b280cf063c0768b3700ce06ca0c7c00d031e314c5ac8d1319fe346c3198add1471063e0c78633035a23549ff41ad972e0c9c5cf418f8c4e063c59b890910fe429a0d3c101034e06b42db811b00ce03b40d9c8131ded06b60d3811b0202111c31385b700ce5ac443b88dd233600340bf8871153606b46268c510c6259dc01d41af95fa05b462b41ad8b6e31742c1862707c5069ea2e810102360034599819782462cf208bc85f0dca151427e85c1099e1cfc3ee41018202045a0cac11b001a05c20c7cc531926322c06f8262822f063c313811b001a045c319863d125621dc0cb81951a29065e0c786270236045c319863d125621dc0068195032d063ea2e818e8343236c46e90e510ee435410181f50a0207da0c7c1010236063c0918ca918ae12a464e419f8c7a24ac43b81951a2a065eacc8cfe832b527c0f38dc702da35ea08bc11718a5064e05e8c67095231ba0c7c00d02ff31f462784a918e905c66388123191904f606487a482630be431f412d89361e2424e411b86fa04b409e81310236526c4ab8d1501e60814a2b8dd282370df4096813d0262046c0c782271a2904f6106812d06fa071c09e8171153633e4ae28d2082e3255c07985bd002207ec3138b5f135e2dc422f80bd057a5b7c57e88db01b6033c0af88b1062e0c4439b94c52b8e1f045c686b104ae065a09ec37d095a046a098c227173104b610680110247566443b892b060e0f9a08dc2270075027606f8373032501ee1b981c080c301242f940298e3215dc2c28638801b0e2c0068075002200a4a45893511ca24ac43b807100c2527c05e811b191501861c5800d00ea18c40088071018e59540c18c528053115c1c580c700c20ff40148627001a01d4a45892b10ee5b2c0ae82fb0f760dfc10585bd00f601c423382e3030250b407984752cf60fc40b88299226a14dc2c589490ad90186014838b001a01c4233807b0c4e01d42de80c70c6e522c171892b126a06040ca887711ca527cb6580bd02ba367c203806080530274014838b018e003403a809d07fa0dfc03884670c4e0b8c0c68181285a03fc07e965508ea0fc43e086310962522c4978839125621dc4948a551a36345468980a3923218c42cf85c30c4e15dc06e82890d0a1c1c47a87f529c2199426a87af096a050204ec38b001a01d403884670c6216f406396550962048a03dc07b005201ec1c5800d00ea16f4008809d291624ac43b9607280604b42868c52813b189c1c5800d00ea18c4038846702620274a4582e3126a065447280bd205d0276286807b8716003403a863100220274a45892b10ee067c1c5800d00ea18c40088071165e31740d68c5308be01ea04ec38b001a01d4318807108ce05fc04e84b10c4e028cb6882dd172d027609e838b001a01c423380c70c4e0b8c0c0809c82ff0e2c006807108ce04f431380750c62031cb6882e3030202742588b58813b0ff4513809d06d104f61c5800d00ea18c40088071027a522c495887702fe067ea00960682ff115c1c5800d00ea16f40088b2f025a3174629858308de205c407817f0e6e06843fc413d8c4e04c40ad86270c62538ca00892b2bb22e2a098c4672da20b8c0ca8b56825b316462886310b99048e684815b1a2d004eb4f81e0801b11e476b8123041a004c3138c5d001a314c09694c718b104b610680c707ae314409e8c54824756143198627084a18cc313863d125a20dc49489191256004c22b80c708f2003468d8d15025a345c70a859f1a120dfc1fe80172782048c689820b0f5a32cc0a086e702ea1f744aa87c1042e0fba096c0131a3618cc313863d125a20dc063812d081256cc659412d8c6e031c0098d131a3615dc098862707ae342423282e30c6618f44958877125a20dc92a87c1025904c608e80d701da3bac3a68ee8825b060429e867d02623442009d585033e08340098627018e069c0d783d72d82538c320812d195906be64384a91901069e106845d10fa1174226944911c612c43f189070c62190459d81af193d067e009820d001a045e6498c8b011715dcba34013ab0a004a006c0c7102e449c0ec800c8027004c226945a802718cc0099401018e022c89386270c6618f44958877293e371a045cb9921c60032009c633280218cc89e81170116189c49588772d960574a4f892d106e24a448c80c7224e11e431984571b9a004c2328dc90b3e067c0c095a10b8d004e49490e50c6608040c08627125621dcb65815d293e24b441b8919018e449c23c8457002638540cfcd9f07fa4f0497b81230f5a1f0432f8cd0802724a487286330402080c313892b10ee5b2c0b096d901b60c2456580128117189c49588772d960584b6c80db293e24a487280c7022e449c319830907ae367c55d84650116)) (q (ReplayFast.packedGroup 6 0x24ac0798877027a051202ec01300ba0954099405d8c66112c313811d08c200c40d480872dbe03cc05c818100ba2bf426f810302d2057c54083128267048c6a840bf88c2519a027c01304aa0df4003858b0716029431380130266048c6348ca5191a17bc26d953908be14bc34f96df15fa174c064815d009e02fc0f4413386fa112c313812318d2323408bc45f12d1036e07980c90406487c3d2408788960532003c0132736001a038c8010bc900c631990ea800f004c12a817f0062001c313807101de119ca2e8ab51b8a35e4043815b29c650b41718d9d125224ac4978dbd01fe03f40c0818d08ea0ff443b883925ee36fc3e080a280e300c4003811d024601c46df803108ce112c319862722f101c622586330c4e29e46a68461034224da018c01304aa00c4003801300e2007c0778c731912117c2f0808680e3001c091837d192d00c600380130c6e04cc64b8123031631ca003c0132736004c12a817f000e0e2c04380db00e2522c49789010c4e004c31b803102b6119c171818128ba01142be86e5022e2a946cf8da10a4e063c27e411788aa11d41bf83fd25ee17cc3ea81770cd2557437b8e70808b052c6d34031a91624d4472892d106e004c1c5801f1466324c0188c7f0f9619f2018c0130716007ca45893511ca28cc64986e50c6e32342f98c8b071212d473590ab08a21bfa003c17f0c4e004c22c804502e218cc31e892f125a240441c883728ba001c0778d831ade027c233857d0dca5cfc3f3942d03021eb40798d7b10be1c443ff87f90c2635f425a84fd099a130cb0b400782fe01140b8945d0c4e18cc31e892d106e24bc41c8901125621dc49481c7023a048c3d292010062057c033857d0dca04fc233942d05c602e407f80070fce1f943d887b50f92371c56182890efd001e05c815f00622a946cf8721000e0a2408b413f94e6350c232813f2e7d0116009845902fe189c0b886330c7a24ac4978913120220e4a2e804501de360c54984670afa1b9417181811af635f442f84b50e2213f4266818f1afe571c8bf84c30b3a184ca8885b0831f189c233942d01fa03fc17186330c7a24bc41c892b10ee24a40c685c10145011631386330c7a24b441b892f10722404495887712520eec0e381230f4a4804018815f1ba635446e38ac30afa119c0688289008a0b8c07f8721000e045e08b910a82e305fc1be8171088e063c0778c7d08be15f4b70418f824632a4634857d2c6a006a0c5c35b00c23eda0bfc2a10025008622c87310dc2204c3fc87950f2e1a743a386f50242008419487a1086a20320a7c18102970ff423a92f70442050c0bb401787fa005a093c00b024d03860708018825b002c0c840dd8c520372029c58700a5046e118801881b716f40c54079886201e2067c1c7037102460f58090813703bc69f40278716009a03ac38b00e901c61c58070806f071c01b409788b25a0a047c4550ba101ee28b851280d3205415a401f812e0042009c01f0a1a004c0348d2b00d2004c03d8b5f0b06046c62b8633001a340c313844b0c7e24ac43b944f1a4101ee0098069001a007c229846f102e4f44750934126a2403c0ef95e1066232d2034c0690246004c03d808f0c4600346838b55138a03bcb2c801e811f004c091801f001a114c23793d1097e205c200840b0696403caf0963b1962077c5264029889600a203dc11b002600340918c4e802701a400f801308a659642378817025901a6286801e8053188c0b68633041218f2009c01f08a6493c00f8013001a00a423793d12b7a205c25f840b26a220343e0807b092e023c6d68cdf00d2357a047c7b70fc225cc43b959880f7125c0778d71198601a612887788053004c00f811b001a11bc9e895bd102e203420593510f8200a403d80690f6e1f84067897280f732046218ca3193a19dc633402998fa31d404d80ee8027007c229924f0026125c00f84530026046c006807b005232b404d80df0e3215dc635808f225e25842928c468053189400f811b0c62036c654809b005231a48978c4481b7046c06d91810335036e31886250aee18e449580cf90ee4d1a03dc62518fa31e404d863101de00a48978c3c80d332a404d8c6880af0894373903d1ee64262009c01f0026015c47784490c4e18cc31e892b10ee07dc06781e702be05a4091801f08a60474006846f27a2205c20593512bc258ec8078fad1f2a077c0eb8215044a3a647b882c11995015e009801f11de046c64e8449003e114c08d800d02da4f4440b840b26a258ec02b8c83188e31ac11282bd1cae01a202bc44900f6090c1128c3e8027007c229811b001a31d431986270c7a24ac43b81e702ba004c2008057029e05840a58d730abe3642009c637279203bc23382e30026060405283ea80af113431386330c7a24ac43b81f701b6033c00f8453023a071c006846f27a2205c20593512bc2403cb1d8fad03be075c10a8e99149a015c7b8410f8af20f8a080c54b05b5007e00f81010c66189c006819e8203007c0ca409f9afe056c6b740678246374a022c6330c4e243431f8467125621dc07795991aa1007e04f80450c66019c07984610406439446d85b7003e0034af58b54813f0114319806701e6096a022c11b003e019c079800d008a31546278b2f01ae28e42bc90d8808b007c08d8627001a121c46e8877214e011200fc067003e) (q (ReplayFast.packedGroup 6 0x355c46a8764804300840e38023071600a431b817b02c63cbc79b8a8508210086011837d00460e2c0148067004200ec05a801302f650342088fd71e5e204c4a08583009d0086a4596c10041019eb618021804600a40438067016a004c01040678052189c1c594e3125621dc03c858328ae019a043c0290716021c3204023808a00a40458443001600ec05380230c4e25a4a719585125620ec08a4023804616dca4587911945029e014800b0076022c221862712d211840cb408b871600a4005803b2d5e538c043c92b10ee01e40918a391b8d002e0058033002501e60568b98805359640144063a2360002014c045019e00a407780110a1a018c01380e10c4e2f0c3b28b1e80c700a4008846f102e03bc020872f016a00cc14f91730ea2188440687370f8201e4a458929125e439441c8063010e31d45998c3d0af24472043d48b125e20e449588771252439423392cd285a0b8c5bf8b7d133a03fc07e818d0145018e01480110a1a018c63e4079902e11bc40691730eae01e42298407015e16ec1748a2680c702d401480ef0a1a52c49668b93170a10040bb4041801a004c5f08c0517862b9458f4029819e0e2c40b846f00f2114c01489d328fa011436793d1097e48444ab804107be0f940198897276a0c74b774029808a189c286802900c602d400940638016049c05f8077138a2fea014c6310896189c40b850d08de038c8b9873700c600a4062892b10ee566459e944f1939018e318862700c6029c09880b8805318c431389c5010e18f4014808b0aee24bc5af88390e5e44745a640e38c62189c286863d125621dc3d295991bd2035c5db4097ae0257741ac8435012d036e15e881a81a7160c2bc8ca281832edc3f48b92817f002c5e740b98722357a053c39116e1021e1c88baa80bb2a2c39887a10d1e1f6202ac449044a0dcc0924045800e031c007c00b006e01540078007018e189c022803729c624a487294b11802048c608400f800e031c0058037001e015660381231861003e00380c7006e003c60281231851003e0438037000e003c31394e3125e20e44958877102e114c09a80550aee01741c681f280bb001c15f800e80ab031c01b80d3009f048c61a400f806e003c00380c7180600860918c1a801f00840228461000e031c319800b006e013c6028c070c4a0154605857729321414486892917c203cc872800f2962300202ad5850041013e0108045000e18cc0058037088601546158113181e06945f3965b11c6241c9908c288043001c06380450c66002c01b802117f6301c09684430c4a06c40278c388043001c0638045006e0084043805d180a302c5f086250a0901762308633006e110c089805d17f2303c6178be72cb60af446d88dd11be238c87288b1106e241c86a94e301820604302848d22a21f041b88178810f001c00584ca80bb110c02e4021808a001c06380370042021c60295411815021e0228461006e001c221848511c6046c4f24055888601740224021800e002c409835b0042015202ec62523c10116003837d006e002c5e786311796031c5e1804517a6526449588772b322f32022c50d000e00dc1be8bc7008a2f04003803700162f3c9cd831b0435011600380370c4e002c5e780c7008a2f0a027c57707d1011622181168063009c0088bc2803f31d4a4c8c7c800f004c003801f0682038a00fc01304aa00c4077801f08ce18cc00386270026013c03a815b29c650b4171892f01e6060441c808706b60d4c258858b226a004c022805d1b3e33242bb911d26ea1cdc388816a810f189c00f804f00ea00c4077846705c606340c0942d01fa03fc079815b0026001c2c580a5028a0a84313807529c624ac43b80c92d6203cc89a892f1072240c49480ef0026011402e8d9f154a36842bb8289014603743e187c70d2604dc088405d88ea0ff4053404f800e162c00f803101de0294009804f06b60d4c02e832f1afe33042f795390d02186c9658475081e09b202ec4670c66189ca71942d05c612c4494892b125e03fc07e818d1526360c43b88391afa35ec2bb828901460374a7087f50f861dfa027c467000e189c027832f1afe50b407382e2809f119c0bf80070b1618cc05284e70c4e071c2de94e3285a0b8c495892f01e603fc07e818d10ee20e40a280c92d6235ec5498d83013e15dc6be859f01ba0174660874508063ada00fc01304aa001c2c5803101de004c00f80a5009e0d6c1a9808700ea0e1463c40878026007c313863129c60394495892f125a31c46498c41122620e441b84550dce322c2bb9375191a167c0ba81412b4e1eb40ae93c118fe1f2c3f2404f800e162c0188013003e0294313817f009e31c4649845500ea18c4a71892b125e21dc41c8c8b0aee32342cf805d18821024a51822d082e1bbc3dd8855015d0176373937520f641e40ba851920cd013e2c580ef0026007c072807518f231f42f790790aee31d2010c597004100c600380a50c4e004c02786330b160174233803106ae052406d81468063004c027800700ba119c043835306b6048c31986270062334c5618dd31b8e1b9c2bb9499121a24a4495892f125a03fc07e828910ee20e441b920129c21c8439f87e68063048c319844b0c4e00c40d4811701e6060426f8df32a823792043c0070b16048c0528013017e0a846e98dc70c66189c2bb9499121a) (ReplayFast.packedGroup 6 0x4fa45cf8461034218bc40a84570ffa1eec1928bb71726385403b81af16ca1f8c5d841af82de20540d2c06510a905f60b7817d034a06145c981a7902a45fa0d2c16f034a02ac5cf41a582e22eda0bec07702fa2e4c70a8bb682fb05f400541a182de002c0cfc62f24b9065e317924082fb143c0b74171888e5c0a080c5ed250503962f6945480af061443883c311b6182c9fb400980120d3401981a500120d3407280570926004202bc1710202015c1a5833f020602e40728115044a40ec235849b020602e411287ed207a1edc01540e5820203920b8c34b067e0d3405f4101869a0d2c19f8495010a02fc1a5833f069a125404280b9092211ac4aa81010022101c1cf83ab016a48740158165127a040c0b480ed01be3b6a080c34b069a125404280b902de1b9c19f810309221fe40b480ed1cca037c7834057869a0d2c19f846b00ae12548de8085017202fc4aa96ef27761a9c82a82cb0e6902fe38881a080af0d3419f80e523c64cdc0b8810100ae03dc00580d51db205b404f4057a67602fc7b9805702364d840774057a67602fc38c811702921edc02b40bf817e038c38c80c482e30cfc07293bb069a0d2c0d0810181ca0cfc9dd819f213d0396227846b279d012e43d8879115622f40804009800605d40188175001202141ac8171034a039404d8229028100fe0b19331032d00260ba8031092a026c0048f2f02da0502004c1a5092a03940be8009007e012cb7c942b23c905f624a81a702e2124c247817502fa07b41738ee301ae02c20d6cf2f1d0e1834ac541a7834a0b442d141a586be02ac1ae8345006605d20d0d3c302d2040c38c816e833f3f3c24a8fba832f0dcc0b18392832b0e44014419380060db2087c18f090501fe125880880d310b4b05400b821e002c63e806900f2360a034c00b18fa064c60580691b3201fc4448b8480ff002c03f8c7c80d3043c0058c7d0326302c87e8d770b7a1f2c00094df08f620549c5921101e217c40ea956d24a61b3c6c380690dee1a0a0c9cd95001631f422385952e05021e0e3911e801701045c280871b06111c230847f11ba21dc0054005800a54c200cc00500310646002827c810b0014042418f800a53e20c6c00529d1062e002913a830700145e8417f800a26f20bbc005172105d60028b7482e3001467d416f800a2ef20b5c005173905a60028bae82bf00146a4415b800a35d20acc0051b6105460028daa829b00146d2414b800a37820a4c0051bcd051e0028ca6828b00146194141800a359a09fc0051ba904f60028df6826f001464c4135800a31ea099c005192104c60028cae825b00145a04129800a307a093c0051b9504960028dc2824700146ec411b800a341208bc0051b1904560028b82822700146044111800a3602087c0051b3504160028c3a820700145b140ff800a343207ec0051a4903e60028d1881ef001469840ef800a34a2073c005198903960028cbe81c7001465b40e1800a3122069c0051999033e0028cd6818f001467340c5800a338a05fc00519d902e60028b50816b001459540b1800a358a056c0051ad9029e0028d54814700146f7409f800a37d204bc0051b75023e0028ba6811700146ad4087800a02ac6cd407f841a3504ae28d8e809b0134262407983d61294b2985f52541018e031900a80eb3a640e48f4280cf10ac964406180de1392027c17b07b5000e0028002808b48443e595248083001425e8002807300e402090bd09ee42aa020c4fb2d7500de0028d192d0e360200ac005002900861c58021005500ce00282ea8063001403f402b800a2ed2014c0051ba1009e0028d9280430084011c00500fe2d0470a8b90804300146ba8e1518f5004e0028012803f18d4acd4013820a3432008c00504a5003e410800d812e101c33d400baaf2363a003c5f71e6d0016002800d001618dc409900f01620182002c00b0042001487b8010800b0014003800e800b0014ac2800a800b00840778005006e0102002c0b50c62002c01080052b0a1884077863d125243940c1802100522dec9668c708017002c00680c70026001c0b7401788120cf404740138016008c006950d001600340638007004602d4a45800d08f2554c06380130052001c01992550eba005c07980c7000e003405a892f10b2007c6458b370af2035c094401f925621dc49490e5296252ec5c383511b3d005e16184550676454c36b90470c3a16ea009c45507fa054400b837f255e4e9c11f400b808a009c0108029001600ec31880131b1e2e14312810e802700a4005803b0c62009c011802100265174015950d18ea1e4400f402b804200a4005803b0c6255dc5be4013806e004c5f08b1f08463012013c0210052009c6388023006e300ca868012804f00a40108d830046011401480210c6600dc0058d7b18065264009892d106e027c92a875d0f8259f49c68cc080470084011804f000e009c008802b0062121c46e88772c8631da027c037004200ac0188013016a18c40ac802280570084077832f0047011401b804f0c4e538c497883910b224ac43b892921ca00a40108011004603bc0208067140e2cdc64580d301ae511ca2f885b0fea538401580f701f23234144887702c21a4c05187c30dd9019e0278631004203bc0148467138a52c41008b7b1646053c5c3404f804200a403a80b50026300a011cb9f1926)))) (q (q (ReplayFast.packedGroup 6 0x3c0068031002a006e2258447022100560068031002a0564093811708ba02540a44015801a00c400a815b2b56044200ac091001a00b40098031004600541a18037029a06cc0af887711ba006a01bc373289e21d443b88c311ba51240538f550f8219c2011c0e701a6031406781b9289d00560168091001a00c408e80130e62008c18083a1002a4b2c98e840f20c2416c2a280b080471cc422c93e700460bb417f8271058a38f42078e9a80471164023881302ad00562078efa8027004c08e80ac802700c400980e701c60314025800901c60af4062844901a6089c23180e1220a513a009c0310026103c0114013806200dc08e80ed1042114c1a680092c763b7400a80131dbd005628393d9025e0052009c2510026056a016c09110264e74215800d023a1d2c13d8025006200fc0768023006e3bc405682a905360a9c1478eed1dba39dc76f86b300b200b427d84f91dd23bac772947901e900fe409939d0856479c09c805c805b00b48fd9064806f047404f4023823a03b404f8ee2801b00940488003016a008c410800d000602d4b2a8003020605a40bb8115247602e402a802a8047000c01280b50122204c0488037000600ac54587ad02ee00fc0119587022900fe22c947d07a6248402e40378006040c0b5817708ba1f8c0b4402581220094001803728ae04b201bc097012200c40398037007e046c0ad845d0fc6045a01fc091006e00fc42b80fe807f024401b845d0216486c0774037838e00c4001814d01f20444224815501aa058c01f81f1006e21d41a480ed01b501ce0e38031000603a4088807302c60d542068081019d03a601880e902b6117408340e9806203a41a1818d2bd6237443b88bb10262a2c3d681b302c62872074c1c7222101ce398845900620534088837301d2029c23180f704460bfc15d88b900e61eb44098a8a81ef0dcc225968d041e00fa074c2ed024e088c08640ad81da3b8404fc0d7023203f204bc50d01210096048850d0006025c04f8091030a071cac28025015a05aa012c6e103f600c429981bf25ae479c9ce874b00ca177c2159617004902b60fd81750046015c08a4023809200ac011803a813f025c0e381770062213a04bc813012303dc04880970062002c3f4809e812307140058091027a0e4404f4091838a02b4005809127aa027c1b89602815b02b409881a9024611840ec8104815b06a407480ad038a002c87e81050246006c46f883710de237445d84730122027c413936b02ce0dc43e0955f039503a687e809101d2054c9a1807881d306dc074948882a7054c08241c5806206b6020807882a7071c09e80910062002c0b181ad02a607140c39211026107160488f6282a700c40a941ad838e04f404881ad026212ac1ca41ada4220604018800b08965c0c04f4081810206b2048c091024606a601980f7800601e2048c47d000601e407b81050062002c048813108c2384c01d95c70eba211405640918122484207bc3fd0016121c46e88772b32027a048c00308fa0604048810503560ff40d1803b001604c42218635035102461e88181000601e4018800b088602440db95c70262118470788db21ca07f43ae81c4812301e423e80310016110c0c0803b1c2604c40b1823710da21bc43b88df03e2006c06a80ad012203da0e2c0fb015905560b180d51e5a49d477040d980620712025c04b01b20442025c04b01b318b48d5404b85a2036401b862d009605b4014404b8892012c0fc411981aa037c0b441098d7a1c2a01ec47b007903c65d1921b1729013e06a8206807b180c877803d03d6531407885d70bba472c2aa973c807b013c01e8117281a05643f48148810f0594013404fa8ae0424a068957009e248400c8119010e06340aa404f8066013a084d457281a013c0428817007a013c1068111031a567a06dc14d014e03e470580da820f486c013404f809e205c083404f807a000c490940d0822013a083c03d28de004201ec9210212000c01e8087006202d40bb845d03b500f6001803d2cb2041a057c20d02e900f61be8109006200f40bb950d02ea118c043892103b602d201ec817007a019405741dba43600aa01ec8170e6600f20ecd21b013d026e04d95990281074608a81cdab3200aa0ddc1bb0c5605220e4c177022a1fa401541c5822207060a687e9005106ee223957903ea045c0b68148816302c4a9181588373444c43841b3aaf20562043c08706fa05aa043c031124250342088029010e04a20d8c76b0a861dba0d7cf7b1da207247ad41a18c26193a0c5c42b2b1105f698b83b70d4a50d20b7cf371d1e07247b440c18c2a193a051c0a3018202ac6e640c18182111c0b780190146062c8bf8db31bd24de43f48ca3035e002a060cded014605f4651847b1bd20e44060417d82de0064223953282df06846f680a302fa002c0b78db31bd2385465181af88f6104a0b7c0a302fa05ba0d0c0a30bda062c941417d87160684051817d27be37320bec00b02fa328c87e81a19b661fa46f4417d8886118423f88dd10ee56646f4416f88ea0306209800a80f303045a1816f08f6104c00581af02de03045a1817d00f22e7a0bec0c1168601dca068b9308ba05f40d08b2c82fb03044908b42814307442ff80a0818306c403b817d02de20548bf80c0836305f40d7c391176d068690d8bb682fb05bc005817d165a) (q (ReplayFast.packedGroup 6 0x129a04ec0ab028d01765cb800900ba012c04e845708b22dec2a08b58813b18a4004805d0096167c0618261064a11ec5c38b3723aa246c9f689130b0e00542d8405d801220548bf805d0c5e2e5c32880090c5e17b42f58019056200540b28fc5139e3cc202ec009102a18bc02e87fb16f611645ac80c5007645fc5c3809d172d0316004862f102a1fec22c8b5900ba2dec0cd80df172d030e3d687b700ba2dea052c587136d021e59e959f193901b6036900481033f740578ff680db3fac0498fdc804300840ef938a8043030c87e80c307fa100401080a5003600240368111026a118423f88dd10ee55e408b406d8186100401080a5010201b40ca803a80db077c0364081804202940ef80c3080201b401d8391028e11d41fe840100360024230801f2bd6236c87294bb01e6050492a875d2b0a0f7419c833b05860dba036c4db00d90086061840107fa006c010940d0102033c070846124be039cacc80c68103030c0ef80808043030c200800300760ff40ef808101ce031c3db80208103021c8028fb70dfe1dec04040c38186011420740c380060024007875f00650236273808c801b13e400640b98aea003205ac581001902c627b800c815f13d400640ad89e6003204fc4f10019025e277800c812b13b4006409389d60032047c4e90019022e27d800c810f1ba400640838dca0032040c81315d100fe291803e80bf017c084407384220172033c197008901760cf804480b3104c0224055808200ea025c0ab00750126041800c8047078c0114039807214c400640478ae60032022c003005500fe156912c806b003401a8fe6806f000c0044027804e14340428817004f00c401381350222118408340278062006c90881812e06009a016c891231d00ae0188008802b12d400640118b96181c2e4400d802a003409288151b7e00440158d78802300540068dbd024a18bc40a819f0f76104c22b847908ea11ec3fe8d4d0022322470a8dc10092371416e81a51a2100ae00a800d0fd20e44008917f1b810036055850d102e003200ac02b102a4d9c016845f088e121446e88770056205401b8459271e1eb405d8011008a11f436287cb007617b400a8018806f00ac40a803f006e1d7c23e94ce808b4e2c015402d806e01140168c64808b00dc5b6804517ee43f46a2959f1ab1011601b8b6d008a319423d8037005618bc40a841d082633d442b8d36808b00dc016403f806e00fc0228b6d08be00ac03c8ba126ee1f8c5ad4045808a004401b802b008e57143368d5c808f0114008802b0cda028a022c45d088e00ac23f88dd10ee55e40518ddb29224ddc68e403f807e4fb4015403f8b1e00aa01bc54f005500b65b685ad1ab100ae01580030322110c23f88dd10ee56640a5402b88be1184045820d026d009686590c70fb64332011c16f0031008607394db018d005e00b811302da051200bc163010d005622f921b08fa03c4abc8dda8027439446d94e68023054440a801126ce0542008c151002202ac6ce4011971210ec6d4400d810a000c0474009801a002400a8013002254740ba846f101a1f040bb80b92bfa09448289517012500260068013089e0054184800880270724008c011002a45fa008c0770026004408a8017004100460068015071614340084017801a00540de400d802a004c096816b001a01dc22384611fae120ca99819d11ba02d40bb887707fa0742006c16b088e004c0968461002a05fc8bf800d0ebe3f5c24188dd10ee450c7e1816900560db415380dd14a25594068964304f60a3c74c81611f5a01640b94015802604b440b8017002a04540b58461088e120c46d90e50046009401d845711be20dc470883911ba21dc4098091005a02d4015862b2dbe07d4064815d006e050c01f80451022084435a96eb064501160ae87c1052a4e343de96eb017100fe0c58067046a064a01bc15d0056204c04884570e221fb43958733052a1ad40b4881110be10cc04783b702fa17bc17a8198805b11840ed402588c25b3ca5894af016a053c0bb402382ea05ac081957302d1005e00a8115102e004c096816b08c2111c24188df106e238441c88dd10ee00ac31596432dbe07d405a80170232040a00bc8130122057400b80b90dce4e343e0916d02d21cdc0d84015902e004c096816b08c2111c24188dd10ee0732004c17500124d3a009c20d002605ac0ba845f0046040c00a844708fe237443b802b088e18acb21959903ea02d408a815d0195008e00a8023004a5034aa64025805600540d18023002605ac4ab80f3041a05d422f82bd017a236c46e88b110ee0c44acc824f2cf6045200ac01302d6111c9088181004a005405a40258046004c0bb892100ee1f2c908818112ae11ec0b5845d03d600b446d88df118620dc9c983c7022a0dc422b843f01865234a3a821e8047004c0128023082a02e40bb816b005a236c49080770f96255c0799559015d00b60b590d302ed008e009816b005a111c2048022805b004c0128411124205ac0bb811521a6236c461804500ed009687e801302d6111c011c0b52422060400ad7030055004e2868013016a005440b947d00560594011964b27a2205c0488405074e489405c880b247a1b9c8208a531da1008e40b80911e9e101405c880b0dce3d6a00ac8170021004e9e88817080e0042007c02500320034048802d0026) (ReplayFast.packedGroup 6 0x57e405080610da20252075c0030d960392071c0311f9100be017807d0189030e047924d01850306962806c813f04248024093808203b2047c093018100be047802e8127024c04f808b1fd903067f480e31ff102be760808b2165029e8019019015e022c7f3839b1d31025e02082ab0165025693e801a81273a4404b8e8a811f03ac04780b11d15008e929916f0045020628d92c480fb1b2c001407180e23ce203dc6c7000501c679980931e61018e76790c7001a42ba01ccff50072024c0568ec080733b4404a90b28013007403d400780fa047c04581ae800b001401880d8800b50f40538009000600143658006801350f407a80090ab20202004c0a70fda03d4020800f287a002407c80c1007204041fa85df00e215a2004d43d0012018c802800d1d1d018e07a85511c6e03f43f6806f0bb2018a07ad43d00d9029ea1e8781014e03d2002c0030d9650f4002403f8956463a002c031021600fc002410b80623f2a084ce8f015a3faa080c10121821f6c85e4107817e0342082c6cb002e000a081c0d51a35040685f90c5015e42b207fc00300ee0a8a003cfdd1fd6023c7fb4005800a001a07ed73d000d037e06f8006814f029c00340a5814a001a07dd38f000d012e025800681f3068400340c18182001a029c053000d03de253800681eb4e0c00340f38cc6001a077c429000d03a61ff800681cf47a400340e1adce001a06cd3ed000d02ee05d800681a34e2c00340cba3be001a055c0ab000d02fe2f68006817b17ac00340918be2001a042c815000d011e40e8006808b161c00340378caa001a019c651000d00c63258006804f1914003401d8c5e001a00dc653000d003e00e804700a1002632e800680071bfc00186f6800f00dc0078033023a0024003801b0382006c0428031102e044200dc045004d002604880090062006c06c810f031e2374acf80bc805300a431780bf102a107205fc08700524ddc6e9804117321164317881507fe371c3fe8d510af61c441e54047808e007403c409d8806008203bc6ff00061c02028c07700a22e5a03bc07701a202745be4077888e032c59d8b8b1c1e067446e807710ee2eac72880bf003103460048bab07221fa403b81a71715032e21b80088193592c92240bf801217b405f9283001100ae01580bf902a0022015c0bf16b200ac03b8b5f01922c740b8917f16ae06143f48b2f00be2d52064c101001102fe015807708de114c0048823093a0d3c1ea849b0a1a17aca3980e100f100ae015805116b102e600186fe805700ac5aa800908ae02e41928b56817300ac5aa819d165e017e23d805880a302ac004402b87222d7a00bc58d001d001e87e837d005605ec00b940d000d003e3af8e95001d007605a80b90145000e073801d000603a47e4402f81de3f6a002ce8f0cc602547f54003855203a47da86f10de6000c379869f055a0aa40028559005e192c068402f819241c2002c6a105523dfc14b82ad0d3e1a6c34e86f10de61a1c13d80050816007401780190b1e1914325805100be41b475780951c7e03c483a405f817e0124742401d8de21bcc001c0030b35001635082a91efe1a7c34e827b01960114001805f000a10440e381d703ba3efc7d88f611e5a16bc00e40cb81960aa40748fb48197017c154864b1f85017e35082a91efe0a5c156869f0d361a74379868704f6032c017d083208a41fc7559069005e02548388f2500be155c84040f1a61617e2077ce8d012a3fa2074c0e90de21bcc05180b9035903ae744809f1fb103a637980b5006e039e34d869d102a4a5206fc0a10c9601b2062c0df018a3a240578e90818b022c7ef80b10189019e3d6806681cb3a647f380951fe9038e0568e8c81c3020c80c40df818a3a3206ed0c70116430a06dd0af218602c476740d3a00602c474c40cf9fce40640579002819741a483c80b11d55029e80786490103020480240a1819e02847ef808f1fd9028605780971fb1026e7e38fc501263f32048c003000b00240158005004f121c46e88772af206ea002c005000600ac0888029032a5664b01813f10ea109c1b8842103561f5cb3b88b102f2029a002c005041a000c0228005004e02440c185fb010d0246a7388db21ca59dc01d96cf0031009e09481330222009cb3b813e804f061cad080a0800b3a54022801b000a48440c0802702525c0c014402786fa0024042940d01d6121c46f886f004e032c089402786fa00249088181046e009a002c091008a001405381330222000c00480fb036a049a002c0450036001424188dd10ee034c04d81132b32051204dc0030012009c96885ff2b36026a069c877026a566404340d1a0de41dc04a8eb0819f3fa47ed80931ff1032e1c8814481933aac04a9068818b3fe40068fda8187030c06240c7a9be1c02062ce891d22024c74540c381863f7c04a8fec818702b40068fd880bf084c35e805f0e06226c450873f2575023635b8a83011902f643b81ba803f007c2fd8d20813b11d402c401f803201045ae80fd013a315405e93f3103233dc317801e817b010407e847d102a153ca67409d803211f4020848711b6230c23d90fd12424844685803b03024e4c02c8d00803f03f4223801f01ca348a043c087013a3232043c041167a051c0438c9d2af221dc46e937718ae4fcc05e8c68810f01040a38ca9193a12a40438c5708b6))) (q (ReplayFast.packedGroup 5 0xaa008c0410012117401a801900a20044043862d13ba017c5bf401180821164004847d002200ec01a801901d202145b8802700ae1ccc3958b7f00e60b5a008c0150082039c22e8079002200243e58035003206243588051269a0f2420d821906f209648cd88db11be0a2441b948d0fca1b8c0e14015918e237c8694011806a00640c487cb0d6201040738009006a00640c487cb08ba01e4223848111b6237c4618919106e4d341e48011291a4e343f2837926661b8c122400981ce0104028807901b20214068800901e6005425c85210a3e142c74c90191fea1b9c02d808c807311ec07b403780ba2e62017c0c3013d001e0178006804f007470d402581ce1bfa011c041009e02dc02840178082014407689f5003d003698d85b500ce002a003c0410cdd0006000800d000e071c7eb86d91f8500060038001003100360208007001a00dc06783b91fad003696280078046006c0128007002e00340759018801b008c003802700361b7400680391c0e03c2006c00d01e500968b7801900ea3dc2003c023004a3a6436e800d011642a400d8006804b0094768915d01a63b02012d003004a45740588fe6804b02c4011801b015e001e00c916f000d008e01180db22ba037476740238086018c86380251d9e02b401190ba804b15340124043809a005c02080610096010c03b90cc80c3005c07f404d820a42ea021c5c11ef100d600d80d08067592c921402f83a60002010c0850131006e048801b01ce01f48ae8021005e00c4072401b806a00cc05f85570062006a019c0350062008404880331d3100d60488021017e023c26380c4801f0104007402183aa008200dcae90062009c2a88557003500ce80c80ad1fe9006e40480890fed00060008021003a0382000c033020e25241fa803501ce0104010800f003600140378981127e000492a8ff71ed257cc7d085590782135c6a54035813a0fca019c0e7006601dc02080210156179c021803a8067006c010804d01bd008604880410036077c073800f01c5006e8a180410036484405580e700da041c01d8033006e00842ab8043012a02940604021820e01b4908801b006600dc01081e5008a4f84afc806f2c2d00ce0738091004e0204030401b81ce01b408380330196006cafb80a710122ba493994df0069029e2ab80a6812b148c36480b90df500d68d18091006901b6083806d012a100c7e5406d812a02ac01d80a901ce4b1407a80c707ea01b207ac0371012155c02140958152025407a855707ea202207ac0a90142029e04080348143039c04c40958152039c04a80810142026603b807b1011025604c80a9127e029a030c02f0dfe) (q (ReplayFast.packedGroup 4 0x8401d800d8256486a004c08500860594004898f10f221bc48a862b001a167c02a8017017a024c7814021809a1a4200ece8d00623a3a00ac0832032020c80280310029005e02481ce802b020c0308ff88027004c008801d002d003e00780151ded00760498047003a020c01580451ded00760509018802f00742308085002d00760118093010a3bda00bc057002d005600a8ee8802702ac00884590026021406c8021004e03ec3958733003a0344017801b28f20064014806d02ca01c200ec0ef010a00742ab855100fd005600c804900623bac74780510275004e0088085004e1ccc395845901f602ec077801d002611f40108015009600d403282d701a2171409080cd0822026a00ac461002a52ba006c0e700190086073802080670104019402d808200b201fc041007d01be073807c80db0104064400981ce040c004406781ce01ea001c0e70005018e020822a801f039c0074061816a0022024c0490011012e020804a80bb0104b02405b81ce01da02bd59f0011014602093e6809f0104059404d81aa0022022c0d70011010e0738dd28077039c695403781ce324a005c0e7001500ae07380a2801302ac0208009006d00560c080008023011406c400981ce0104008807900a200245c680bb00290046073804100f2014400880158952) (ReplayFast.packedGroup 3 0xd1003600640558011001201840248003038e00240058049009e018c00a8097054a0004002800f0602001a000c015001e0004003400b8012014c00a8053001601bc033803c8017004c00480530092020c0e3808702ca0034019800b012e3ce2006c0610005002e0198f2c800f0114026801f0045000e00e8e988003000c366805b004a000474c803f005a01ac04b8007054a11cc1f7805d00d100260098009001600e401b400b8012005c005800d002600e40434017802e486c22d8058802f004c01040098026002400b800b0bf6008602f8086802f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36746 : (runProg 6 (evenMask 217) (s36746,get4 s36746 0) p36746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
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
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h28 h44 h60 h64 h80 h102 h103 h106 h124 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3242 127),(R (R Z7466 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R (R Z747 u13 13) u16 16),Z4206,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1445,Z4979,Z1445,Z1445⟩,⟨(R u45 Z2298 45),(R Z5986 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z158,Z3460,(R (R Z7669 u24 24) u44 44),Z158⟩,⟨Z999,Z4397,Z999,Z999⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z5249 u102 102),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3656,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1144,(R Z4608 u102 102),Z1144,Z1144⟩,⟨(R Z1844 u44 44),(R Z5434 u102 102),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2680 u124 124),(R Z7015 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,⟨(R u93 Z1286 93),Z4832,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2049,Z5603,Z2049,Z2049⟩,⟨Z2877,(R (R (R Z7400 u16 16) u28 28) u80 80),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z3305 126),(R (R Z7483 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4232,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1473 29),Z5008,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,(R (R Z6298 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z183,Z3506,Z7733,Z183⟩,⟨Z1029,Z4451,Z1029,Z1029⟩,⟨(R Z1658 u80 80),(R Z5280 u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2552 113),Z6809,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z357,Z3733,Z357,Z357⟩,⟨Z1180,Z4739,Z1180,Z1180⟩,⟨Z1862,(R (R Z5474 u102 102) u106 106),Z1862,Z1862⟩,⟨(R Z2758 u62 62),(R (R Z7080 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z543,Z4002,Z543,Z543⟩,⟨Z1342,(R Z4859 u102 102),Z1342,Z1342⟩,⟨(R u45 Z2089 45),(R Z5656 u106 106),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2921 113),(R (R (R Z7416 u16 16) u44 44) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,(R Z7556 u64 64),(R u65 Z64 65)⟩,⟨Z927,Z4294,Z927,Z927⟩,⟨Z1500,Z5197,Z1500,Z1500⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z6335 u16 16) u80 80),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3570,(R Z7801 u44 44),(R u65 Z227 65)⟩,⟨(R u29 Z1057 29),(R Z4520 u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1754,Z5341,Z1754,Z1754⟩,⟨(R u49 Z2590 49),(R Z6847 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3793,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1230,Z4779,Z1230,Z1230⟩,⟨Z1937,Z5517,Z1937,Z1937⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R Z7200 u16 16) u80 80),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z562,Z4031,Z562,Z562⟩,⟨Z1380,Z4923,Z1380,Z1380⟩,⟨Z2209,Z5711,Z2209,Z2209⟩,⟨Z2999,(R (R (R Z7432 u16 16) u24 24) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3417,(R (R Z7638 u24 24) u28 28),(R u1 Z101 1)⟩,⟨Z960,(R Z4344 u106 106),Z960,Z960⟩,⟨(R u29 Z1556 29),Z5223,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2499 49),(R (R Z6491 u24 24) u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z270,Z3617,Z270,Z270⟩,⟨(R Z1119 u24 24),(R Z4564 u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z1808 103),(R Z5384 u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u60 Z2637 60),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u14 Z466 14),Z3831,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1246,Z4807,Z1246,Z1246⟩,⟨(R u103 Z2019 103),(R Z5553 u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2841,(R (R (R Z7295 u16 16) u24 24) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z612 u80 80),(R Z4086 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1400,Z4953,Z1400,Z1400⟩,⟨(R Z2236 u111 111),(R Z5769 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R Z7448 u16 16) u80 80),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R (R Z7470 u16 16) u44 44) u80 80),(R u65 Z19 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4210,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1453,Z4986,Z1453,Z1453⟩,⟨(R u45 Z2303 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z162,Z3465,(R (R Z7677 u24 24) u64 64),Z162⟩,⟨(R (R Z1015 u24 24) u28 28),Z4403,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5258,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3679,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1148,(R Z4656 u106 106),Z1148,Z1148⟩,⟨Z1848,Z5443,Z1848,Z1848⟩,⟨(R u113 Z2713 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z522,Z3974,Z522,Z522⟩,⟨Z1304,Z4839,Z1304,Z1304⟩,⟨(R u103 Z2062 103),(R (R Z5618 u102 102) u106 106),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2883,(R (R (R Z7404 u16 16) u44 44) u80 80),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z900,Z4238,Z900,Z900⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5022 u102 102) u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2334 45),(R (R (R Z6306 u16 16) u28 28) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z187,Z3530,(R Z7747 u64 64),Z187⟩,⟨Z1033,Z4471,Z1033,Z1033⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5294 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6820 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3758,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1186,Z4745,Z1186,Z1186⟩,⟨Z1866,(R Z5489 u106 106),Z1866,Z1866⟩,⟨Z2764,(R (R Z7188 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z547,(R Z4014 u102 102),Z547,Z547⟩,⟨Z1348,Z4864,Z1348,Z1348⟩,⟨(R u109 Z2121 109),(R Z5663 u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3359,(R (R Z7577 u24 24) u64 64),(R u65 Z68 65)⟩,⟨Z931,Z4300,Z931,Z931⟩,⟨(R u29 Z1505 29),Z5203,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2475,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z247,Z3577,(R Z7824 u44 44),Z247⟩,⟨(R u93 Z1082 93),(R Z4528 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1762 u106 106),Z5352,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2603 113),Z6857,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3801,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1234,Z4788,Z1234,Z1234⟩,⟨Z1947,Z5527,Z1947,Z1947⟩,⟨(R u103 Z2819 103),(R Z7235 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z567,Z4036,Z567,Z567⟩,⟨(R Z1384 u28 28),Z4927,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2213 u44 44),(R Z5719 u102 102),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u60 Z3008 60),(R (R (R Z7436 u16 16) u28 28) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3428,(R (R Z7645 u24 24) u44 44),(R u65 Z115 65)⟩,⟨Z971,Z4351,Z971,Z971⟩,⟨(R u93 Z1580 93),(R Z5228 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z6538,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3632,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1125,Z4576,Z1125,Z1125⟩,⟨Z1819,Z5403,Z1819,Z1819⟩,⟨(R u60 Z2648 60),(R (R Z6938 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u14 Z476 14),Z3850,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1250,Z4814,Z1250,Z1250⟩,⟨(R (R u103 Z2027 103) u111 111),Z5572,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R Z2861 u64 64),(R (R (R Z7300 u16 16) u44 44) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z617 u80 80),Z4103,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1404,(R Z4959 u106 106),Z1404,Z1404⟩,⟨(R Z2241 u111 111),(R (R Z5798 u102 102) u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7453 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7474 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z830,Z4215,Z830,Z830⟩,⟨(R Z1462 u124 124),(R Z4995 u106 106),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6099 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨Z166,Z3491,(R Z7694 u28 28),Z166⟩,⟨Z1021,Z4408,Z1021,Z1021⟩,⟨Z1643,Z5263,Z1643,Z1643⟩,⟨(R u49 Z2528 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3707,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1169 u24 24),Z4676,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1852,Z5454,Z1852,Z1852⟩,⟨Z2734,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z529,Z3986,Z529,Z529⟩,⟨Z1327,Z4844,Z1327,Z1327⟩,⟨(R u103 Z2066 103),(R Z5632 u106 106),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2887,(R (R Z7408 u16 16) u80 80),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3325,Z7495,(R u1 Z40 1)⟩,⟨Z907,Z4258,Z907,Z907⟩,⟨(R u93 Z1487 93),(R Z5036 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z191,Z3536,Z7756,Z191⟩,⟨Z1037,Z4495,Z1037,Z1037⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5314,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,(R (R Z6828 u24 24) u64 64),Z2575,Z2575⟩⟩,⟨⟨Z382,Z3762,Z382,Z382⟩,⟨Z1195,Z4770,Z1195,Z1195⟩,⟨Z1870,Z5499,Z1870,Z1870⟩,⟨(R u126 Z2775 126),(R (R Z7192 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z554,(R Z4022 u106 106),Z554,Z554⟩,⟨Z1355,(R Z4872 u102 102),Z1355,Z1355⟩,⟨(R Z2157 u44 44),(R Z5675 u102 102),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z2950 60),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨Z87,Z3384,(R (R Z7587 u28 28) u64 64),Z87⟩,⟨Z941,Z4322,Z941,Z941⟩,⟨(R u93 Z1528 93),Z5210,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z6358 u28 28),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R u14 Z256 14),Z3591,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1095,Z4534,Z1095,Z1095⟩,⟨(R Z1786 u39 39),(R Z5364 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2613 113),(R Z6873 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z429 u13 13),Z3818,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1238,Z4794,Z1238,Z1238⟩,⟨(R u103 Z2004 103),(R Z5535 u106 106),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7254,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z594,Z4062,Z594,Z594⟩,⟨Z1389,Z4932,Z1389,Z1389⟩,⟨Z2219,(R Z5733 u106 106),Z2219,Z2219⟩,⟨(R u127 Z3038 127),(R (R (R Z7440 u16 16) u28 28) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3436,(R (R Z7653 u24 24) u44 44),(R u65 Z125 65)⟩,⟨Z983,Z4374,Z983,Z983⟩,⟨(R u93 Z1590 93),Z5236,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),(R Z6630 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3641,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1132,(R Z4597 u102 102),Z1132,Z1132⟩,⟨Z1825,Z5419,Z1825,Z1825⟩,⟨Z2667,(R (R Z6942 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z483,Z3858,Z483,Z483⟩,⟨Z1254,(R Z4819 u106 106),Z1254,Z1254⟩,⟨Z2041,(R Z5589 u102 102),Z2041,Z2041⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4192,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1409,Z4966,Z1409,Z1409⟩,⟨Z2286,(R Z5838 u106 106),Z2286,Z2286⟩,⟨(R u126 Z3198 126),(R (R Z7458 u16 16) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3298 127),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4220 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1468 29),(R Z5003 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),(R (R Z6175 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z175,Z3498,(R Z7720 u28 28),Z175⟩,⟨Z1025,(R Z4434 u102 102),Z1025,Z1025⟩,⟨Z1654,Z5272,Z1654,Z1654⟩,⟨(R u49 Z2532 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3716,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1173 u24 24),Z4696,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1858,Z5459,Z1858,Z1858⟩,⟨Z2750,(R (R (R Z7075 u16 16) u44 44) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z536,Z3994,Z536,Z536⟩,⟨(R Z1333 u28 28),(R Z4852 u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2076,Z5639,Z2076,Z2076⟩,⟨Z2893,(R (R (R Z7412 u16 16) u28 28) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3335,(R (R Z7515 u28 28) u44 44),(R u1 Z44 1)⟩,⟨Z922,Z4274,Z922,Z922⟩,⟨(R u93 Z1493 93),Z5043,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R (R Z6323 u16 16) u44 44) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3563,(R Z7776 u44 44),(R u1 Z195 1)⟩,⟨Z1041,Z4516,Z1041,Z1041⟩,⟨Z1730,Z5327,Z1730,Z1730⟩,⟨(R u49 Z2579 49),(R (R Z6832 u28 28) u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z391,Z3767,Z391,Z391⟩,⟨Z1199,Z4774,Z1199,Z1199⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5512 u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2791,(R (R Z7196 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z558,Z4027,Z558,Z558⟩,⟨Z1359,Z4889,Z1359,Z1359⟩,⟨Z2161,Z5694,Z2161,Z2161⟩,⟨(R Z2971 u62 62),(R (R (R Z7428 u16 16) u24 24) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3395,(R Z7622 u64 64),(R u1 Z91 1)⟩,⟨Z954,Z4328,Z954,Z954⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5216,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u49 Z2491 49),(R Z6406 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z263,Z3613,Z263,Z263⟩,⟨Z1114,Z4539,Z1114,Z1114⟩,⟨(R Z1791 u39 39),Z5369,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2617 113),(R Z6906 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3826,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1242,Z4802,Z1242,Z1242⟩,⟨(R u103 Z2010 103),(R Z5542 u102 102),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u127 Z2831 127),Z7278,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z605,Z4075,Z605,Z605⟩,⟨Z1393,(R Z4943 u102 102),Z1393,Z1393⟩,⟨Z2229,Z5743,Z2229,Z2229⟩,⟨(R Z3049 u124 124),(R (R Z7444 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3454,(R (R Z7660 u24 24) u44 44),(R u65 Z130 65)⟩,⟨Z988,Z4381,Z988,Z988⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5241,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2515 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z306,Z3647,Z306,Z306⟩,⟨Z1137,(R Z4603 u102 102),Z1137,Z1137⟩,⟨Z1834,(R Z5424 u106 106),Z1834,Z1834⟩,⟨(R Z2676 u124 124),Z6946,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z3864,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u29 Z1267 29),Z4826,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2045,Z5598,Z2045,Z2045⟩,⟨Z2871,(R (R Z7382 u44 44) u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4199,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1440,(R Z4970 u102 102),Z1440,Z1440⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z5970 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7462 u16 16) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z3244 127),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z11 1)⟩,⟨(R (R Z748 u13 13) u16 16),Z4207,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1447,Z4980,Z1447,Z1447⟩,⟨(R u45 Z2299 45),(R Z6002 u44 44),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z159,Z3462,(R (R Z7670 u24 24) u44 44),Z159⟩,⟨Z1005,Z4400,Z1005,Z1005⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5252,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2520 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3672,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1145,(R Z4653 u106 106),Z1145,Z1145⟩,⟨Z1845,(R Z5436 u106 106),Z1845,Z1845⟩,⟨(R u49 Z2682 49),(R (R Z7021 u44 44) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z513,Z3915,Z513,Z513⟩,⟨(R u93 Z1287 93),Z4833,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2050,Z5604,Z2050,Z2050⟩,⟨Z2879,(R (R Z7401 u16 16) u80 80),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z3306 126),(R (R Z7484 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z883,Z4234,Z883,Z883⟩,⟨(R u29 Z1474 29),(R Z5012 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),(R (R Z6299 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z184,Z3512,(R Z7734 u44 44),Z184⟩,⟨Z1030,Z4452,Z1030,Z1030⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5281 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6811 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z360,Z3735,Z360,Z360⟩,⟨Z1181,Z4740,Z1181,Z1181⟩,⟨Z1863,(R Z5475 u102 102),Z1863,Z1863⟩,⟨(R Z2759 u62 62),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z544,Z4006,Z544,Z544⟩,⟨Z1344,(R Z4861 u106 106),Z1344,Z1344⟩,⟨(R u45 Z2090 45),Z5657,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2928 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3352,(R (R Z7567 u24 24) u28 28),(R u65 Z65 65)⟩,⟨Z928,Z4295,Z928,Z928⟩,⟨(R u29 Z1501 29),(R Z5199 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6338 u16 16) u80 80),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3572,(R (R Z7802 u44 44) u64 64),(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),(R Z4525 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5343 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2591 49),Z6848,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3794,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1231,Z4780,Z1231,Z1231⟩,⟨Z1940,Z5521,Z1940,Z1940⟩,⟨(R u127 Z2815 127),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z563,Z4032,Z563,Z563⟩,⟨(R Z1381 u28 28),Z4924,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2210 u44 44),Z5712,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3002 60),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3422,(R (R (R Z7642 u24 24) u28 28) u64 64),(R u1 Z102 1)⟩,⟨Z967,Z4346,Z967,Z967⟩,⟨(R u29 Z1564 29),Z5224,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2502 49),(R (R Z6506 u28 28) u44 44),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z276,Z3618,Z276,Z276⟩,⟨(R Z1121 u24 24),Z4568,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z1809 103),(R Z5385 u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 Z2639 60),(R (R (R Z6935 u16 16) u28 28) u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u14 Z471 14),Z3835,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1247,Z4808,Z1247,Z1247⟩,⟨(R u103 Z2022 103),(R Z5554 u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2843,(R (R (R Z7296 u16 16) u28 28) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R Z613 u80 80),(R Z4087 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1401,Z4954,Z1401,Z1401⟩,⟨(R Z2237 u111 111),Z5779,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u60 (R (R Z3076 u28 28) u44 44) 60),(R (R Z7450 u16 16) u80 80),(R u60 (R (R Z3076 u28 28) u44 44) 60),(R u60 (R (R Z3076 u28 28) u44 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R Z3259 u125 125) 127),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u65 Z20 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4211,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1456,Z4987,Z1456,Z1456⟩,⟨(R u45 Z2304 45),(R (R Z6043 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z163,Z3467,(R (R Z7687 u24 24) u64 64),Z163⟩,⟨Z1016,Z4404,Z1016,Z1016⟩,⟨Z1637,(R Z5259 u102 102),Z1637,Z1637⟩,⟨(R u49 Z2524 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z334,Z3689,Z334,Z334⟩,⟨Z1160,(R Z4659 u106 106),Z1160,Z1160⟩,⟨Z1849,(R Z5445 u102 102),Z1849,Z1849⟩,⟨(R u113 Z2714 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z524,Z3975,Z524,Z524⟩,⟨Z1307,(R Z4840 u102 102),Z1307,Z1307⟩,⟨(R u103 Z2063 103),(R Z5619 u102 102),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2884,(R (R Z7405 u16 16) u80 80),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨Z904,Z4239,Z904,Z904⟩,⟨(R u93 Z1484 93),(R Z5023 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z6307 u16 16) u28 28) u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z188,Z3531,(R Z7748 u44 44),Z188⟩,⟨Z1034,(R Z4487 u106 106),Z1034,Z1034⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5298,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z6822 u24 24) u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3759,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1187,Z4746,Z1187,Z1187⟩,⟨Z1867,(R Z5490 u106 106),Z1867,Z1867⟩,⟨(R u126 Z2769 126),(R (R Z7189 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z548,(R Z4015 u102 102),Z548,Z548⟩,⟨Z1349,(R (R Z4869 u102 102) u106 106),Z1349,Z1349⟩,⟨(R u109 Z2122 109),Z5667,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2942 u125 125),(R (R Z7421 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,(R (R Z7581 u28 28) u44 44),(R u65 Z69 65)⟩,⟨Z932,Z4314,Z932,Z932⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5204,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2478,(R (R (R Z6347 u16 16) u64 64) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u14 Z249 14),Z3578,(R (R Z7831 u44 44) u64 64),(R u14 Z249 14)⟩,⟨(R u93 Z1083 93),Z4529,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5356 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2604 113),(R Z6862 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3811,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1235,Z4789,Z1235,Z1235⟩,⟨Z1948,Z5528,Z1948,Z1948⟩,⟨(R u127 (R u103 Z2821 103) 127),(R Z7238 u28 28),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4054,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R Z1385 u28 28),(R Z4928 u102 102),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2214 u44 44),(R Z5720 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u60 Z3009 60),(R (R (R (R Z7437 u16 16) u28 28) u44 44) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3432,(R Z7646 u24 24),(R u65 Z116 65)⟩,⟨Z972,Z4352,Z972,Z972⟩,⟨(R u93 Z1581 93),Z5229,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),(R Z6542 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3633,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1127,(R (R Z4594 u102 102) u106 106),Z1127,Z1127⟩,⟨Z1821,Z5404,Z1821,Z1821⟩,⟨Z2651,(R (R (R Z6939 u16 16) u44 44) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u14 Z477 14),Z3854,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1251,Z4815,Z1251,Z1251⟩,⟨(R (R u103 Z2028 103) u111 111),Z5573,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7303 u16 16) u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4104,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1406,Z4960,Z1406,Z1406⟩,⟨Z2273,(R Z5802 u102 102),Z2273,Z2273⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u126 Z3292 126) 127),(R (R Z7475 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4216,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1463 u124 124),Z4997,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2314 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z167,Z3493,(R Z7699 u28 28),Z167⟩,⟨Z1022,Z4425,Z1022,Z1022⟩,⟨Z1647,Z5264,Z1647,Z1647⟩,⟨(R u49 Z2529 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3708,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1170 u24 24),Z4679,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1853,(R Z5455 u102 102),Z1853,Z1853⟩,⟨Z2737,(R (R (R Z7071 u16 16) u28 28) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z530,Z3988,Z530,Z530⟩,⟨(R Z1328 u28 28),Z4845,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2073,(R Z5633 u106 106),Z2073,Z2073⟩,⟨Z2888,(R (R Z7409 u16 16) u80 80),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3327,(R (R Z7501 u24 24) u28 28),(R u1 Z41 1)⟩,⟨Z908,Z4260,Z908,Z908⟩,⟨(R u93 Z1489 93),(R Z5037 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),(R (R Z6315 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z192,Z3538,(R Z7758 u64 64),Z192⟩,⟨Z1038,Z4496,Z1038,Z1038⟩,⟨Z1712,Z5316,Z1712,Z1712⟩,⟨(R u49 Z2576 49),(R Z6829 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z383,Z3763,Z383,Z383⟩,⟨Z1196,Z4771,Z1196,Z1196⟩,⟨Z1871,Z5509,Z1871,Z1871⟩,⟨(R u126 Z2778 126),(R (R Z7193 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z555,(R Z4023 u106 106),Z555,Z555⟩,⟨Z1356,(R Z4883 u106 106),Z1356,Z1356⟩,⟨(R Z2158 u44 44),(R Z5676 u102 102),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z2960 60),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨Z88,Z3385,Z7591,Z88⟩,⟨Z942,Z4324,Z942,Z942⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5211,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z6374 u44 44),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨(R u14 Z258 14),Z3593,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1101,Z4535,Z1101,Z1101⟩,⟨(R Z1787 u39 39),(R Z5366 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2614 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3820,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1239,Z4799,Z1239,Z1239⟩,⟨(R u103 Z2006 103),Z5536,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u127 Z2828 127),(R Z7271 u64 64),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z599,Z4064,Z599,Z599⟩,⟨Z1390,Z4933,Z1390,Z1390⟩,⟨Z2223,(R Z5734 u106 106),Z2223,Z2223⟩,⟨(R u127 Z3042 127),(R (R (R Z7441 u16 16) u28 28) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3439,(R Z7654 u24 24),(R u65 Z126 65)⟩,⟨Z984,Z4377,Z984,Z984⟩,⟨(R u93 Z1591 93),Z5237,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),(R Z6638 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z300,Z3642,Z300,Z300⟩,⟨Z1133,(R Z4599 u102 102),Z1133,Z1133⟩,⟨Z1828,Z5420,Z1828,Z1828⟩,⟨Z2670,(R (R Z6943 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z488,Z3859,Z488,Z488⟩,⟨(R u29 Z1255 29),Z4820,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2042,(R Z5591 u106 106),Z2042,Z2042⟩,⟨Z2867,Z7323,Z2867,Z2867⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4194,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1410,Z4967,Z1410,Z1410⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5839 u106 106),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u126 Z3199 126),(R (R Z7459 u16 16) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3299 127),(R (R Z7479 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4227 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1469 29),(R Z5005 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),(R Z6190 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z176,Z3500,(R Z7721 u28 28),Z176⟩,⟨Z1026,(R Z4442 u106 106),Z1026,Z1026⟩,⟨(R Z1655 u80 80),Z5273,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2549 113),(R Z6794 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z347,Z3718,Z347,Z347⟩,⟨Z1175,Z4734,Z1175,Z1175⟩,⟨Z1859,Z5460,Z1859,Z1859⟩,⟨(R Z2755 u62 62),(R (R Z7076 u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z539,Z3996,Z539,Z539⟩,⟨Z1335,Z4853,Z1335,Z1335⟩,⟨(R Z2082 u102 102),Z5643,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u49 Z2895 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,(R Z7517 u28 28),(R u1 Z45 1)⟩,⟨Z923,Z4275,Z923,Z923⟩,⟨(R u93 Z1494 93),Z5047,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6326 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R u1 Z200 1),Z3564,(R (R Z7781 u44 44) u64 64),(R u1 Z200 1)⟩,⟨Z1042,(R Z4517 u102 102),Z1042,Z1042⟩,⟨Z1735,Z5329,Z1735,Z1735⟩,⟨(R u49 Z2587 49),(R Z6833 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z392,Z3773,Z392,Z392⟩,⟨Z1200,(R Z4775 u102 102),Z1200,Z1200⟩,⟨Z1930,(R Z5514 u106 106),Z1930,Z1930⟩,⟨Z2794,(R (R Z7197 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨Z559,Z4028,Z559,Z559⟩,⟨Z1360,Z4890,Z1360,Z1360⟩,⟨(R Z2162 u44 44),Z5698,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z2979 126),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3399,(R (R Z7633 u24 24) u28 28),(R u1 Z92 1)⟩,⟨Z957,Z4332,Z957,Z957⟩,⟨Z1553,Z5217,Z1553,Z1553⟩,⟨(R u49 Z2492 49),(R Z6422 u44 44),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3614,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1116 u24 24),Z4540,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z1796 103),Z5377,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2626,Z6912,Z2626,Z2626⟩⟩,⟨⟨Z455,Z3827,Z455,Z455⟩,⟨Z1243,Z4803,Z1243,Z1243⟩,⟨(R u103 Z2013 103),Z5546,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2832 103),(R Z7282 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z606,Z4078,Z606,Z606⟩,⟨Z1394,Z4946,Z1394,Z1394⟩,⟨Z2230,(R (R Z5754 u102 102) u106 106),Z2230,Z2230⟩,⟨(R u60 Z3054 60),(R (R Z7445 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨Z139,Z3455,(R Z7661 u24 24),Z139⟩,⟨Z989,Z4384,Z989,Z989⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5242,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2516 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z308,Z3649,Z308,Z308⟩,⟨Z1140,(R Z4604 u102 102),Z1140,Z1140⟩,⟨Z1837,Z5426,Z1837,Z1837⟩,⟨Z2677,(R (R Z6971 u24 24) u28 28),Z2677,Z2677⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z3866,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u29 Z1273 29),Z4827,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2046,(R Z5599 u102 102),Z2046,Z2046⟩,⟨Z2873,(R Z7387 u64 64),Z2873,Z2873⟩⟩,⟨⟨Z724,Z4200,Z724,Z724⟩,⟨Z1441,Z4973,Z1441,Z1441⟩,⟨(R Z2293 u124 124),(R (R Z5971 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R (R Z7463 u16 16) u80 80),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u127 Z3246 127),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u1 Z16 1)⟩,⟨(R Z750 u13 13),Z4208,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1450,(R Z4982 u102 102),Z1450,Z1450⟩,⟨(R u45 Z2300 45),Z6006,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z160,Z3463,(R (R (R Z7672 u24 24) u44 44) u64 64),Z160⟩,⟨(R (R Z1011 u24 24) u28 28),Z4401,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5253,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3675,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1146,(R Z4654 u106 106),Z1146,Z1146⟩,⟨Z1846,Z5438,Z1846,Z1846⟩,⟨Z2705,Z7022,Z2705,Z2705⟩⟩,⟨⟨Z518,Z3923,Z518,Z518⟩,⟨(R u93 Z1292 93),Z4834,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2053 u39 39),Z5612,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2881,(R (R Z7402 u16 16) u80 80),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨Z894,Z4235,Z894,Z894⟩,⟨(R u29 Z1476 29),Z5016,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z185,Z3527,(R Z7741 u44 44),Z185⟩,⟨Z1031,Z4469,Z1031,Z1031⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5292 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z6818 u24 24) u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z366,Z3737,Z366,Z366⟩,⟨Z1182,(R Z4742 u102 102),Z1182,Z1182⟩,⟨Z1864,(R Z5476 u102 102),Z1864,Z1864⟩,⟨(R Z2760 u62 62),(R (R Z7111 u24 24) u44 44),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z545,Z4007,Z545,Z545⟩,⟨Z1345,Z4862,Z1345,Z1345⟩,⟨(R u45 Z2095 45),Z5658,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2933 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3355,(R (R Z7571 u24 24) u44 44),(R u65 Z66 65)⟩,⟨Z929,Z4296,Z929,Z929⟩,⟨(R u29 Z1502 29),(R Z5201 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2472,(R (R Z6342 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z233 65),Z3574,(R Z7820 u44 44),(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),(R Z4526 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5347,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2600,(R Z6849 u44 44),Z2600,Z2600⟩⟩,⟨⟨Z402,Z3799,Z402,Z402⟩,⟨Z1232,Z4786,Z1232,Z1232⟩,⟨Z1943,Z5522,Z1943,Z1943⟩,⟨(R u103 Z2816 103),(R Z7216 u28 28),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z564,Z4034,Z564,Z564⟩,⟨(R Z1382 u28 28),Z4925,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2211 u44 44),Z5713,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z3003 60),(R (R (R Z7434 u16 16) u28 28) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3424,(R Z7643 u24 24),(R u1 Z103 1)⟩,⟨Z969,Z4349,Z969,Z969⟩,⟨(R u29 Z1565 29),Z5225,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),(R Z6510 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z285,Z3619,Z285,Z285⟩,⟨Z1122,Z4572,Z1122,Z1122⟩,⟨Z1815,(R Z5386 u102 102),Z1815,Z1815⟩,⟨(R u60 Z2645 60),(R (R Z6936 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u14 Z472 14),Z3842,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1248,Z4809,Z1248,Z1248⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z5555 u102 102),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2846,(R (R Z7298 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z614 u80 80),(R Z4088 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1402,Z4955,Z1402,Z1402⟩,⟨(R Z2238 u111 111),(R (R Z5796 u102 102) u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R (R Z7451 u16 16) u80 80),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u65 Z21 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4212,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1460,Z4991,Z1460,Z1460⟩,⟨(R u45 Z2306 45),Z6062,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z164,Z3488,(R Z7688 u28 28),Z164⟩,⟨Z1017,Z4406,Z1017,Z1017⟩,⟨Z1639,(R Z5261 u106 106),Z1639,Z1639⟩,⟨(R u49 Z2525 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3690,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1161,Z4673,Z1161,Z1161⟩,⟨Z1850,Z5449,Z1850,Z1850⟩,⟨(R u113 Z2720 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z525,Z3982,Z525,Z525⟩,⟨Z1315,(R Z4842 u106 106),Z1315,Z1315⟩,⟨(R u103 Z2064 103),(R Z5620 u102 102),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2885,(R (R Z7406 u16 16) u80 80),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3321,(R Z7489 u24 24),(R u1 Z38 1)⟩,⟨Z905,Z4240,Z905,Z905⟩,⟨(R u93 Z1485 93),(R Z5024 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6310 u16 16) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z189,Z3533,(R Z7751 u44 44),Z189⟩,⟨Z1035,Z4493,Z1035,Z1035⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5299,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6823 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3760,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1190,Z4747,Z1190,Z1190⟩,⟨Z1868,Z5494,Z1868,Z1868⟩,⟨(R u126 Z2771 126),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z550,(R Z4016 u102 102),Z550,Z550⟩,⟨Z1353,(R Z4870 u102 102),Z1353,Z1353⟩,⟨(R Z2133 u106 106),(R (R Z5673 u102 102) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2946,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3378,(R Z7582 u28 28),(R u65 Z70 65)⟩,⟨Z933,Z4316,Z933,Z933⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5208,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R Z2482 u111 111),Z6350,(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z251,Z3579,(R (R Z7832 u44 44) u64 64),Z251⟩,⟨(R u93 Z1088 93),Z4531,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1765,Z5358,Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R Z6863 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3813,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1236,(R Z4792 u106 106),Z1236,Z1236⟩,⟨Z1949,Z5532,Z1949,Z1949⟩,⟨(R u127 Z2822 127),(R Z7243 u28 28),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4055,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z1386,(R Z4930 u106 106),Z1386,Z1386⟩,⟨Z2217,(R Z5721 u102 102),Z2217,Z2217⟩,⟨(R Z3025 u63 63),(R (R (R Z7438 u16 16) u28 28) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3433,(R Z7647 u24 24),(R u65 Z117 65)⟩,⟨Z979,Z4354,Z979,Z979⟩,⟨(R u93 Z1582 93),Z5230,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),(R Z6567 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3635,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1128,(R (R Z4595 u102 102) u106 106),Z1128,Z1128⟩,⟨Z1822,Z5408,Z1822,Z1822⟩,⟨Z2660,(R (R Z6940 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u14 Z478 14),Z3855,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1252,Z4816,Z1252,Z1252⟩,⟨(R (R u103 Z2029 103) u111 111),Z5577,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7304 u16 16) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4107,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1407,Z4961,Z1407,Z1407⟩,⟨Z2275,(R Z5803 u102 102),Z2275,Z2275⟩,⟨(R u126 Z3195 126),(R (R Z7455 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R u126 Z3293 126) 127),(R (R Z7476 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4218 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1464 u124 124),Z4998,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2315 109),(R (R Z6111 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z172,Z3495,(R (R (R Z7717 u28 28) u44 44) u64 64),Z172⟩,⟨Z1023,Z4426,Z1023,Z1023⟩,⟨Z1650,(R Z5268 u102 102),Z1650,Z1650⟩,⟨(R u49 Z2530 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3710,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1171 u24 24),Z4693,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1854,(R Z5457 u106 106),Z1854,Z1854⟩,⟨Z2746,(R (R Z7073 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z531,Z3990,Z531,Z531⟩,⟨(R Z1329 u28 28),Z4849,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2074,(R Z5634 u106 106),Z2074,Z2074⟩,⟨Z2890,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3328,(R Z7506 u24 24),(R u1 Z42 1)⟩,⟨Z920,Z4262,Z920,Z920⟩,⟨(R u93 Z1490 93),(R Z5038 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z193,Z3540,(R Z7769 u44 44),Z193⟩,⟨Z1039,Z4513,Z1039,Z1039⟩,⟨Z1723,(R Z5320 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2577 49),(R Z6830 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z385,Z3764,Z385,Z385⟩,⟨Z1197,Z4772,Z1197,Z1197⟩,⟨(R u45 Z1879 45),Z5510,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2783 u102 102),(R (R Z7194 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z556,Z4025,Z556,Z556⟩,⟨Z1357,(R Z4884 u106 106),Z1357,Z1357⟩,⟨(R Z2159 u44 44),(R Z5688 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z2961 60),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3392,(R Z7612 u44 44),(R u1 Z89 1)⟩,⟨Z943,Z4325,Z943,Z943⟩,⟨(R u93 Z1531 93),(R Z5213 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2486 u80 80) u111 111),Z6378,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R u14 Z261 14),Z3594,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1102,Z4536,Z1102,Z1102⟩,⟨(R Z1788 u39 39),Z5367,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2615 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3821,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1240,Z4800,Z1240,Z1240⟩,⟨(R u103 Z2007 103),Z5537,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2829 103),(R Z7272 u44 44),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z600,Z4066,Z600,Z600⟩,⟨Z1391,Z4937,Z1391,Z1391⟩,⟨Z2224,Z5738,Z2224,Z2224⟩,⟨(R u127 Z3043 127),(R (R (R Z7442 u16 16) u28 28) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3451,(R Z7655 u24 24),(R u65 Z128 65)⟩,⟨Z985,Z4378,Z985,Z985⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5238 u102 102),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2513 113),(R (R Z6651 u44 44) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z302,Z3644,Z302,Z302⟩,⟨Z1134,(R Z4601 u102 102),Z1134,Z1134⟩,⟨Z1830,Z5421,Z1830,Z1830⟩,⟨Z2673,(R (R Z6944 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z499,Z3860,Z499,Z499⟩,⟨(R u29 Z1260 29),Z4821,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2043,Z5593,Z2043,Z2043⟩,⟨Z2868,(R (R Z7346 u28 28) u44 44),Z2868,Z2868⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4196,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1411,Z4968,Z1411,Z1411⟩,⟨(R Z2290 u106 106),(R Z5843 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u126 Z3202 126),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 Z3300 127),(R (R Z7481 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4230,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1470 29),Z5006,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z181,Z3503,(R Z7724 u28 28),Z181⟩,⟨Z1027,Z4449,Z1027,Z1027⟩,⟨(R Z1656 u80 80),(R (R Z5278 u102 102) u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2550 113),(R Z6799 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z353,Z3719,Z353,Z353⟩,⟨Z1177,Z4736,Z1177,Z1177⟩,⟨Z1860,(R Z5464 u102 102),Z1860,Z1860⟩,⟨(R Z2756 u62 62),(R (R Z7077 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z541,Z3997,Z541,Z541⟩,⟨Z1336,Z4854,Z1336,Z1336⟩,⟨Z2083,Z5653,Z2083,Z2083⟩,⟨(R u49 Z2902 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,(R Z7519 u28 28),(R u65 Z62 65)⟩,⟨Z924,(R Z4278 u102 102),Z924,Z924⟩,⟨(R u93 Z1496 93),Z5195,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6327 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z207 1),Z3566,(R Z7797 u44 44),(R u1 Z207 1)⟩,⟨(R u29 Z1044 29),(R Z4518 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1736,Z5334,Z1736,Z1736⟩,⟨(R u49 Z2588 49),Z6840,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z395,Z3774,Z395,Z395⟩,⟨Z1228,(R Z4777 u106 106),Z1228,Z1228⟩,⟨Z1931,Z5515,Z1931,Z1931⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z7198 u16 16) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z560,Z4029,Z560,Z560⟩,⟨Z1374,Z4894,Z1374,Z1374⟩,⟨Z2189,(R Z5708 u102 102),Z2189,Z2189⟩,⟨(R u126 Z2990 126),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3401,(R (R (R Z7636 u24 24) u28 28) u44 44),(R u1 Z99 1)⟩,⟨Z958,(R Z4334 u102 102),Z958,Z958⟩,⟨(R u29 Z1554 29),Z5218,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2497 49),Z6426,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3615,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1117 u24 24),(R Z4554 u102 102),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z1797 103),Z5378,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2628,(R (R Z6932 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z459,Z3829,Z459,Z459⟩,⟨Z1244,(R Z4804 u102 102),Z1244,Z1244⟩,⟨(R u103 Z2015 103),Z5547,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7284,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z607,Z4080,Z607,Z607⟩,⟨Z1395,Z4947,Z1395,Z1395⟩,⟨Z2231,(R Z5755 u102 102),Z2231,Z2231⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R (R Z7446 u16 16) u44 44) u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3456,(R (R Z7666 u24 24) u64 64),Z141⟩,⟨Z992,(R Z4386 u102 102),Z992,Z992⟩,⟨Z1606,Z5243,Z1606,Z1606⟩,⟨(R u113 Z2517 113),Z6766,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z314,Z3651,Z314,Z314⟩,⟨Z1142,(R Z4606 u102 102),Z1142,Z1142⟩,⟨(R Z1839 u44 44),Z5427,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2678 u124 124),(R (R Z6975 u24 24) u44 44),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3868,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1278,(R Z4829 u102 102),Z1278,Z1278⟩,⟨Z2047,(R Z5601 u106 106),Z2047,Z2047⟩,⟨Z2875,(R (R Z7398 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4202,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1442,Z4974,Z1442,Z1442⟩,⟨(R (R Z2294 u106 106) u124 124),Z5974,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R (R Z7464 u16 16) u80 80),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3255 127),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u1 Z18 1)⟩,⟨(R Z771 u80 80),Z4209,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1451,Z4985,Z1451,Z1451⟩,⟨(R u45 Z2302 45),(R Z6026 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z161,Z3464,(R Z7675 u24 24),Z161⟩,⟨(R (R Z1014 u24 24) u28 28),Z4402,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5254,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2522,(R (R (R Z6782 u16 16) u28 28) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u103 Z330 103),Z3677,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1147,(R Z4655 u106 106),Z1147,Z1147⟩,⟨Z1847,Z5439,Z1847,Z1847⟩,⟨(R u113 Z2708 113),(R Z7026 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z519,Z3959,Z519,Z519⟩,⟨(R u93 Z1293 93),Z4838,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2061 103),Z5613,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2882,(R (R Z7403 u16 16) u80 80),Z2882,Z2882⟩⟩⟩,⟨⟨⟨Z35,Z3318,(R (R Z7486 u16 16) u80 80),Z35⟩,⟨Z898,Z4236,Z898,Z898⟩,⟨(R u29 Z1477 29),Z5017,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R (R Z6303 u16 16) u24 24) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z186,Z3528,Z7742,Z186⟩,⟨Z1032,Z4470,Z1032,Z1032⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5293 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6819 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3756,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1184,(R Z4744 u106 106),Z1184,Z1184⟩,⟨Z1865,(R Z5477 u102 102),Z1865,Z1865⟩,⟨(R u126 Z2762 126),(R Z7176 u24 24),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z546,Z4008,Z546,Z546⟩,⟨Z1347,Z4863,Z1347,Z1347⟩,⟨(R u45 Z2096 45),Z5659,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2934 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3357,(R Z7572 u24 24),(R u65 Z67 65)⟩,⟨Z930,Z4298,Z930,Z930⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5202,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2473,(R (R Z6343 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z244,Z3575,(R (R Z7822 u44 44) u64 64),Z244⟩,⟨(R u93 Z1077 93),(R Z4527 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1761 u102 102),Z5348,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2602 113),(R Z6856 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3800,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1233,Z4787,Z1233,Z1233⟩,⟨Z1946,(R Z5523 u102 102),Z1946,Z1946⟩,⟨(R u127 Z2818 127),(R (R Z7231 u24 24) u44 44),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z565,Z4035,Z565,Z565⟩,⟨(R Z1383 u28 28),Z4926,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2212 u44 44),(R (R Z5718 u102 102) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z3007 60),(R (R (R Z7435 u16 16) u28 28) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3427,(R Z7644 u24 24),(R u1 Z104 1)⟩,⟨Z970,Z4350,Z970,Z970⟩,⟨(R u29 Z1567 29),(R Z5226 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),(R Z6511 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3620,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1124,Z4573,Z1124,Z1124⟩,⟨Z1818,(R Z5398 u106 106),Z1818,Z1818⟩,⟨(R u60 Z2646 60),(R (R Z6937 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z475,Z3847,Z475,Z475⟩,⟨Z1249,Z4813,Z1249,Z1249⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z5567 u106 106),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2852,(R (R Z7299 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R Z616 u80 80),(R Z4094 u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1403,(R Z4957 u102 102),Z1403,Z1403⟩,⟨(R Z2240 u111 111),(R (R Z5797 u102 102) u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u65 Z22 65)⟩,⟨(R Z776 u111 111),Z4214,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1461 u124 124),(R Z4993 u102 102),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2307 45),Z6070,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z165,Z3489,(R Z7691 u28 28),Z165⟩,⟨Z1020,Z4407,Z1020,Z1020⟩,⟨Z1641,Z5262,Z1641,Z1641⟩,⟨(R u49 Z2526 49),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3691,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1167,Z4675,Z1167,Z1167⟩,⟨Z1851,Z5450,Z1851,Z1851⟩,⟨(R Z2731 u125 125),(R (R Z7069 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z528,Z3984,Z528,Z528⟩,⟨Z1316,Z4843,Z1316,Z1316⟩,⟨(R u103 Z2065 103),(R Z5621 u102 102),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2886,(R (R Z7407 u16 16) u80 80),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3323,(R Z7494 u44 44),(R u1 Z39 1)⟩,⟨Z906,Z4254,Z906,Z906⟩,⟨(R u93 Z1486 93),(R Z5025 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6311 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z190,Z3534,(R (R Z7753 u44 44) u64 64),Z190⟩,⟨Z1036,Z4494,Z1036,Z1036⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5303,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2574,(R Z6824 u24 24),Z2574,Z2574⟩⟩,⟨⟨Z380,Z3761,Z380,Z380⟩,⟨Z1193,Z4769,Z1193,Z1193⟩,⟨Z1869,Z5495,Z1869,Z1869⟩,⟨Z2773,(R (R (R Z7191 u16 16) u28 28) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z551,(R Z4021 u106 106),Z551,Z551⟩,⟨Z1354,(R Z4871 u102 102),Z1354,Z1354⟩,⟨Z2156,(R Z5674 u102 102),Z2156,Z2156⟩,⟨(R u60 Z2949 60),(R (R (R (R Z7423 u16 16) u24 24) u28 28) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3382,(R Z7586 u28 28),(R u65 Z71 65)⟩,⟨Z936,Z4318,Z936,Z936⟩,⟨(R u93 Z1527 93),Z5209,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2483 u80 80) u111 111),Z6351,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R u14 Z255 14),Z3589,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1091,Z4533,Z1091,Z1091⟩,⟨Z1773,Z5363,Z1773,Z1773⟩,⟨(R u113 Z2612 113),(R (R Z6868 u44 44) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3816,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1237,Z4793,Z1237,Z1237⟩,⟨Z1950,(R Z5533 u102 102),Z1950,Z1950⟩,⟨(R u103 Z2823 103),(R (R Z7247 u28 28) u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4058,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z1388,Z4931,Z1388,Z1388⟩,⟨Z2218,(R Z5732 u106 106),Z2218,Z2218⟩,⟨(R u127 Z3037 127),(R (R (R Z7439 u16 16) u28 28) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3434,(R (R Z7651 u24 24) u64 64),(R u65 Z118 65)⟩,⟨Z980,Z4370,Z980,Z980⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5231,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2510 113),(R Z6599 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3639,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1131,(R (R Z4596 u102 102) u106 106),Z1131,Z1131⟩,⟨Z1824,Z5418,Z1824,Z1824⟩,⟨Z2664,(R (R Z6941 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z479,Z3856,Z479,Z479⟩,⟨Z1253,(R Z4817 u102 102),Z1253,Z1253⟩,⟨Z2030,Z5587,Z2030,Z2030⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7305 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4190,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1408,Z4962,Z1408,Z1408⟩,⟨Z2277,(R Z5807 u102 102),Z2277,Z2277⟩,⟨(R u126 Z3196 126),(R (R Z7457 u16 16) u80 80),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 (R u126 Z3294 126) 127),(R (R Z7477 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4219 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1465 u124 124),Z5002,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2317 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z174,Z3496,(R Z7718 u28 28),Z174⟩,⟨Z1024,Z4427,Z1024,Z1024⟩,⟨(R Z1653 u80 80),(R Z5270 u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2531 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3715,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1172 u24 24),Z4695,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1855,Z5458,Z1855,Z1855⟩,⟨Z2747,(R (R Z7074 u16 16) u80 80),Z2747,Z2747⟩⟩,⟨⟨Z534,Z3992,Z534,Z534⟩,⟨(R Z1330 u28 28),(R Z4850 u102 102),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2075,Z5638,Z2075,Z2075⟩,⟨Z2892,(R (R (R Z7411 u16 16) u24 24) u80 80),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3333,(R (R Z7511 u24 24) u64 64),(R u1 Z43 1)⟩,⟨Z921,Z4270,Z921,Z921⟩,⟨(R u93 Z1491 93),Z5042,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,(R (R (R Z6322 u16 16) u44 44) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z194,Z3555,Z7770,Z194⟩,⟨Z1040,Z4514,Z1040,Z1040⟩,⟨Z1729,Z5322,Z1729,Z1729⟩,⟨(R u49 Z2578 49),(R Z6831 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z389,Z3765,Z389,Z389⟩,⟨Z1198,Z4773,Z1198,Z1198⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5511,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2787,(R (R (R Z7195 u16 16) u44 44) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z557,Z4026,Z557,Z557⟩,⟨Z1358,(R Z4885 u106 106),Z1358,Z1358⟩,⟨(R Z2160 u44 44),Z5693,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z2962 60),(R (R (R (R Z7427 u16 16) u24 24) u44 44) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3393,(R (R Z7617 u44 44) u64 64),(R u1 Z90 1)⟩,⟨Z953,Z4326,Z953,Z953⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5215 u106 106),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2490 49),(R Z6399 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3595,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1112,Z4538,Z1112,Z1112⟩,⟨Z1789,Z5368,Z1789,Z1789⟩,⟨(R u113 Z2616 113),Z6903,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1241,Z4801,Z1241,Z1241⟩,⟨(R u103 Z2009 103),Z5538,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R Z7277 u44 44) u64 64),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z601,Z4070,Z601,Z601⟩,⟨Z1392,Z4941,Z1392,Z1392⟩,⟨Z2225,Z5739,Z2225,Z2225⟩,⟨(R u127 Z3044 127),(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3452,(R (R Z7659 u24 24) u64 64),(R u65 Z129 65)⟩,⟨Z986,Z4380,Z986,Z986⟩,⟨(R u93 Z1593 93),(R Z5240 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z303,Z3645,Z303,Z303⟩,⟨Z1135,(R Z4602 u102 102),Z1135,Z1135⟩,⟨Z1831,(R Z5422 u102 102),Z1831,Z1831⟩,⟨(R Z2675 u124 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z506 u78 78),Z3861,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1266 29),Z4822,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2044,Z5594,Z2044,Z2044⟩,⟨Z2870,(R Z7376 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4198,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1412,Z4969,Z1412,Z1412⟩,⟨(R (R Z2291 u106 106) u124 124),Z5853,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u126 (R Z3205 u125 125) 126),(R (R (R Z7461 u16 16) u44 44) u80 80),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u126 Z3304 126),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4231,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1472 29),Z5007,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z6294 u16 16) u80 80),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z182,Z3505,(R (R Z7726 u28 28) u64 64),Z182⟩,⟨Z1028,Z4450,Z1028,Z1028⟩,⟨(R Z1657 u80 80),(R Z5279 u102 102),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2551 113),(R Z6806 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z354,Z3722,Z354,Z354⟩,⟨Z1179,Z4738,Z1179,Z1179⟩,⟨Z1861,Z5468,Z1861,Z1861⟩,⟨Z2757,(R (R Z7078 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z542,Z3998,Z542,Z542⟩,⟨Z1337,Z4855,Z1337,Z1337⟩,⟨(R u45 Z2084 45),(R Z5654 u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2916,(R (R Z7415 u16 16) u80 80),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3341,(R Z7546 u44 44),(R u65 Z63 65)⟩,⟨Z926,(R Z4286 u106 106),Z926,Z926⟩,⟨(R (R u93 Z1499 93) u125 125),Z5196,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6330 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3569,(R Z7800 u44 44),(R u65 Z221 65)⟩,⟨(R u29 Z1050 29),(R Z4519 u102 102),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1737,Z5335,Z1737,Z1737⟩,⟨(R u49 Z2589 49),(R Z6841 u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z398,Z3787,Z398,Z398⟩,⟨Z1229,Z4778,Z1229,Z1229⟩,⟨Z1936,Z5516,Z1936,Z1936⟩,⟨(R Z2810 u39 39),(R (R Z7199 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z561,Z4030,Z561,Z561⟩,⟨Z1375,Z4922,Z1375,Z1375⟩,⟨Z2203,(R Z5710 u106 106),Z2203,Z2203⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7431 u16 16) u24 24) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3403,(R (R Z7637 u24 24) u28 28),(R u1 Z100 1)⟩,⟨Z959,(R Z4336 u102 102),Z959,Z959⟩,⟨(R u29 Z1555 29),Z5222,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2498 49),(R (R Z6466 u24 24) u44 44),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3616,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1118 u24 24),(R Z4556 u102 102),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1799,(R (R Z5383 u102 102) u106 106),Z1799,Z1799⟩,⟨(R u60 Z2633 60),(R (R Z6933 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u14 Z465 14),Z3830,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1245,(R Z4806 u106 106),Z1245,Z1245⟩,⟨(R u103 Z2016 103),(R (R Z5552 u102 102) u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2840,(R (R Z7293 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z611,Z4084,Z611,Z611⟩,⟨Z1396,Z4952,Z1396,Z1396⟩,⟨Z2235,(R Z5757 u102 102),Z2235,Z2235⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z7447 u16 16) u80 80),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z146,Z3458,(R (R Z7668 u24 24) u44 44),Z146⟩,⟨Z993,(R Z4388 u102 102),Z993,Z993⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5247,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2518 113),Z6770,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z317,Z3654,Z317,Z317⟩,⟨Z1143,(R Z4607 u102 102),Z1143,Z1143⟩,⟨(R Z1843 u44 44),Z5432,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2679 u124 124),(R (R Z6981 u24 24) u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z3875,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u93 Z1281 93),(R Z4831 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2048,Z5602,Z2048,Z2048⟩,⟨Z2876,(R (R (R Z7399 u16 16) u24 24) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4203,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1444,Z4975,Z1444,Z1444⟩,⟨(R u45 Z2297 45),Z5978,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7465 u16 16) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36746 ok36746)
